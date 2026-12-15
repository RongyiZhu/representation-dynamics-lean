import Mathlib

/-!
# Exact identities at finite width (Section 2)

The network, its backward pass, the response recursion, and Lemmas 2.1 and 2.2.

Conventions.
* Vectors are functions `Fin n → ℝ`; `v ⬝ᵥ w` is the dot product.
* Blocks are numbered `1, 2, …` as in the post; `W1 l`, `W2 l` are the matrices of block `l`.
  The values `W1 0`, `W2 0` are never used.
* The gate is `0` at a ReLU kink, as in the post.
* Derivatives are taken along arbitrary differentiable paths of weights, entry by entry. This says
  the same as a statement about gradients and needs no choice of norm on the parameter space.
-/

open Matrix Finset

namespace NeuronStat

variable {n d : ℕ}

/-! ## Layer normalization (1) -/

/-- `C x = x - mean(x) 1`. -/
noncomputable def center (x : Fin n → ℝ) : Fin n → ℝ := fun i => x i - (∑ j, x j) / n

/-- `σ(x) = ‖C x‖₂ / √n`. -/
noncomputable def sigma (x : Fin n → ℝ) : ℝ := √((center x ⬝ᵥ center x) / n)

/-- `LN(x) = C x / σ(x)`. -/
noncomputable def LN (x : Fin n → ℝ) : Fin n → ℝ := fun i => center x i / sigma x

/-- `J(x) v = (C v - u (uᵀ v) / n) / σ(x)` with `u = LN(x)`: the matrix (16) applied to `v`. -/
noncomputable def J (x v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (center v i - LN x i * (LN x ⬝ᵥ v) / n) / sigma x

/-! ## The network (2), (3) -/

/-- The fixed input `x⁰ = U ξ`, the trainable matrices and the readout. -/
structure Net (n d : ℕ) where
  x0 : Fin n → ℝ
  W1 : ℕ → Matrix (Fin d) (Fin n) ℝ
  W2 : ℕ → Matrix (Fin n) (Fin d) ℝ
  V : Fin n → ℝ

/-- ReLU, coordinate by coordinate. -/
noncomputable def relu (a : Fin d → ℝ) : Fin d → ℝ := fun i => max (a i) 0

/-- The diagonal mask `E` applied to a vector: keep the coordinates where `a > 0`. -/
noncomputable def gate (a b : Fin d → ℝ) : Fin d → ℝ := fun i => if 0 < a i then b i else 0

namespace Net

/-- The state `x^l`. -/
noncomputable def x (N : Net n d) : ℕ → Fin n → ℝ
  | 0 => N.x0
  | l + 1 => N.x l + N.W2 (l + 1) *ᵥ relu (N.W1 (l + 1) *ᵥ LN (N.x l))

/-- The normalized state `u^l`. -/
noncomputable def u (N : Net n d) (l : ℕ) : Fin n → ℝ := LN (N.x l)

/-- The preactivation `a^l = W^{l,1} u^{l-1}`, for `l ≥ 1`. -/
noncomputable def a (N : Net n d) (l : ℕ) : Fin d → ℝ := N.W1 l *ᵥ N.u (l - 1)

/-- The activation `p^l`. -/
noncomputable def p (N : Net n d) (l : ℕ) : Fin d → ℝ := relu (N.a l)

/-- The prediction of the network with `L` blocks. -/
noncomputable def f (N : Net n d) (L : ℕ) : ℝ := N.V ⬝ᵥ LN (N.x L)

/-! ## The backward pass (17), (18) -/

/-- `k^l = E^l (W^{l,2})ᵀ Y^l` as a function of `Y^l`. -/
noncomputable def kOf (N : Net n d) (l : ℕ) (Y : Fin n → ℝ) : Fin d → ℝ :=
  gate (N.a l) ((N.W2 l)ᵀ *ᵥ Y)

/-- `Y^{L-j}`, by recursion on the number `j` of blocks already passed. -/
noncomputable def Yback (N : Net n d) (L : ℕ) : ℕ → Fin n → ℝ
  | 0 => J (N.x L) (√n • N.V)
  | j + 1 => Yback N L j + J (N.x (L - j - 1)) ((N.W1 (L - j))ᵀ *ᵥ N.kOf (L - j) (Yback N L j))

/-- The scaled output gradient `Y^l = √n ∇_{x^l} f`. -/
noncomputable def Y (N : Net n d) (L l : ℕ) : Fin n → ℝ := N.Yback L (L - l)

/-- `k^l`. -/
noncomputable def k (N : Net n d) (L l : ℕ) : Fin d → ℝ := N.kOf l (N.Y L l)

lemma Y_top (N : Net n d) (L : ℕ) : N.Y L L = J (N.x L) (√n • N.V) := by
  simp [Y, Yback]

/-- (18). -/
lemma Y_step (N : Net n d) {L l : ℕ} (hl : l < L) :
    N.Y L l = N.Y L (l + 1) + J (N.x l) ((N.W1 (l + 1))ᵀ *ᵥ N.k L (l + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = l + 1 + j := ⟨L - (l + 1), by omega⟩
  have e1 : l + 1 + j - l = j + 1 := by omega
  have e2 : l + 1 + j - (l + 1) = j := by omega
  have e4 : l + 1 + j - j = l + 1 := by omega
  simp only [Y, k, e1, e2, Yback, e4, Nat.add_sub_cancel]

/-! ## The parameter gradients (19) and the response (20) -/

/-- `∇_{W^{l,1}} f = k^l (u^{l-1})ᵀ / √n`. -/
noncomputable def grad1 (N : Net n d) (L l : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  (√n)⁻¹ • vecMulVec (N.k L l) (N.u (l - 1))

/-- `∇_{W^{l,2}} f = Y^l (p^l)ᵀ / √n`. -/
noncomputable def grad2 (N : Net n d) (L l : ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  (√n)⁻¹ • vecMulVec (N.Y L l) (N.p l)

/-- The response `z^l`, defined by the recursion (20). -/
noncomputable def z (N : Net n d) (L : ℕ) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => z N L l
      + N.W2 (l + 1) *ᵥ gate (N.a (l + 1)) (N.W1 (l + 1) *ᵥ J (N.x l) (z N L l))
      + ((N.p (l + 1) ⬝ᵥ N.p (l + 1)) / n) • N.Y L (l + 1)
      + N.W2 (l + 1) *ᵥ gate (N.a (l + 1)) ((N.W2 (l + 1))ᵀ *ᵥ N.Y L (l + 1))

end Net

/-! ## Lemma 2.1 -/

lemma center_add (v w : Fin n → ℝ) : center (v + w) = center v + center w := by
  ext i; simp only [center, Pi.add_apply, sum_add_distrib]; ring

lemma center_smul (c : ℝ) (v : Fin n → ℝ) : center (c • v) = c • center v := by
  ext i; simp only [center, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring

lemma sum_center (hn : 0 < n) (v : Fin n → ℝ) : ∑ i, center v i = 0 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [center, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- `C` is symmetric and idempotent: `(C v)ᵀ (C w) = (C v)ᵀ w`. -/
lemma center_dot_center (hn : 0 < n) (v w : Fin n → ℝ) :
    center v ⬝ᵥ center w = center v ⬝ᵥ w := by
  have h := sum_center hn v
  have : center v ⬝ᵥ center w = center v ⬝ᵥ w - (∑ i, center v i) * ((∑ j, w j) / n) := by
    simp only [dotProduct, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [center]; ring
  rw [this, h]; ring

lemma center_dot_comm (hn : 0 < n) (v w : Fin n → ℝ) : center v ⬝ᵥ w = v ⬝ᵥ center w := by
  rw [← center_dot_center hn, dotProduct_comm, center_dot_center hn, dotProduct_comm]

section LN

variable {x : Fin n → ℝ}

lemma sigma_sq (x : Fin n → ℝ) : sigma x ^ 2 = (center x ⬝ᵥ center x) / n :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg n))

lemma width_pos (h : 0 < sigma x) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sigma] at h
  · exact hn

lemma LN_dot (x v : Fin n → ℝ) : LN x ⬝ᵥ v = (center x ⬝ᵥ v) / sigma x := by
  simp only [LN, dotProduct, sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- `‖LN(x)‖₂² = n`. -/
lemma LN_dot_self (h : 0 < sigma x) : LN x ⬝ᵥ LN x = n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos h
  have hs := sigma_sq x
  have : center x ⬝ᵥ center x = n * sigma x ^ 2 := by rw [hs]; field_simp
  rw [LN_dot, dotProduct_comm, LN_dot, this]
  field_simp

/-- `1ᵀ LN(x) = 0`. -/
lemma sum_LN (h : 0 < sigma x) : ∑ i, LN x i = 0 := by
  simp only [LN, ← sum_div, sum_center (width_pos h), zero_div]

lemma center_LN (h : 0 < sigma x) : center (LN x) = LN x := by
  ext i; simp [center, sum_LN h]

/-- `J(x)` is linear. -/
lemma J_add (x v w : Fin n → ℝ) : J x (v + w) = J x v + J x w := by
  ext i; simp only [J, center_add, dotProduct_add, Pi.add_apply]; ring

lemma J_smul (x : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) : J x (c • v) = c • J x v := by
  ext i; simp only [J, center_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- `J(x)` is symmetric. -/
lemma J_symm (h : 0 < sigma x) (v w : Fin n → ℝ) : J x v ⬝ᵥ w = v ⬝ᵥ J x w := by
  have e1 : ∀ v w, J x v ⬝ᵥ w = (center v ⬝ᵥ w - (LN x ⬝ᵥ v) * (LN x ⬝ᵥ w) / n) / sigma x := by
    intro v w
    have hi : ∀ i, J x v i * w i
        = (center v i * w i - (LN x ⬝ᵥ v) / n * (LN x i * w i)) / sigma x := fun i => by
      simp only [J]; ring
    change ∑ i, J x v i * w i = _
    rw [sum_congr rfl fun i _ => hi i, ← sum_div, sum_sub_distrib, ← mul_sum]
    change (center v ⬝ᵥ w - LN x ⬝ᵥ v / n * (LN x ⬝ᵥ w)) / sigma x = _
    ring
  rw [e1, dotProduct_comm v, e1, center_dot_comm (width_pos h), dotProduct_comm v,
    mul_comm (LN x ⬝ᵥ v)]

/-- `J(x) LN(x) = 0`. -/
lemma J_LN (h : 0 < sigma x) : J x (LN x) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos h
  ext i
  simp only [J, center_LN h, LN_dot_self h, Pi.zero_apply]
  field_simp; ring

/-- `J(x) 1 = 0`. -/
lemma J_one (h : 0 < sigma x) : J x 1 = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos h
  ext i
  have : LN x ⬝ᵥ 1 = 0 := by simpa [dotProduct] using sum_LN h
  simp [J, center, this, hn.ne']

/-- `‖J(x)‖_op ≤ 1 / σ(x)`, written with squared Euclidean norms. -/
lemma J_norm_le (h : 0 < sigma x) (v : Fin n → ℝ) :
    J x v ⬝ᵥ J x v ≤ (v ⬝ᵥ v) / sigma x ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos h
  -- `P = σ J` is a projection, so `‖P v‖² = vᵀ P v`
  have hidem : sigma x • J x (J x v) = J x v := by
    have h1 : center (J x v) = J x v := by
      ext i
      have : ∑ j, J x v j = 0 := by
        have := J_symm h v 1
        rw [J_one h, dotProduct_zero] at this
        simpa [dotProduct] using this
      simp [center, this]
    have h2 : LN x ⬝ᵥ J x v = 0 := by rw [← J_symm h, J_LN h, zero_dotProduct]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [J, h1, h2]
    field_simp; ring
  have h3 : sigma x * (J x v ⬝ᵥ J x v) = v ⬝ᵥ J x v := by
    rw [J_symm h v (J x v), ← smul_eq_mul, ← dotProduct_smul, hidem]
  have h4 : 0 ≤ (v - sigma x • J x v) ⬝ᵥ (v - sigma x • J x v) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : (v - sigma x • J x v) ⬝ᵥ (v - sigma x • J x v)
      = v ⬝ᵥ v - 2 * sigma x * (v ⬝ᵥ J x v) + sigma x ^ 2 * (J x v ⬝ᵥ J x v) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (J x v) v]
    ring
  rw [le_div_iff₀ (by positivity)]
  rw [h5, ← h3] at h4
  nlinarith

end LN

/-- **Lemma 2.1**, derivative formula (16), along an arbitrary differentiable path. -/
theorem hasDerivAt_LN {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) t) (h : 0 < sigma (x t)) (i : Fin n) :
    HasDerivAt (fun s => LN (x s) i) (J (x t) x' i) t := by
  have hn := width_pos h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ i, HasDerivAt (fun s => center (x s) i) (center x' i) t := fun i =>
    (hx i).sub ((HasDerivAt.fun_sum fun j _ => hx j).div_const _)
  have hsq : HasDerivAt (fun s => (center (x s) ⬝ᵥ center (x s)) / n)
      (2 * (center (x t) ⬝ᵥ x') / n) t := by
    have h1 : HasDerivAt (fun s => ∑ j, center (x s) j * center (x s) j)
        (∑ j, (center x' j * center (x t) j + center (x t) j * center x' j)) t :=
      HasDerivAt.fun_sum fun j _ => (hc j).mul (hc j)
    refine (h1.div_const (n : ℝ)).congr_deriv ?_
    rw [← center_dot_center hn (x t) x', dotProduct, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hpos : (center (x t) ⬝ᵥ center (x t)) / n ≠ 0 := by
    rw [← sigma_sq]; positivity
  have hs : HasDerivAt (fun s => sigma (x s)) ((LN (x t) ⬝ᵥ x') / n) t := by
    refine (hsq.sqrt hpos).congr_deriv ?_
    rw [LN_dot]
    change _ / (2 * sigma (x t)) = _
    field_simp
  refine ((hc i).div hs h.ne').congr_deriv ?_
  simp only [J, LN]
  field_simp

end NeuronStat
