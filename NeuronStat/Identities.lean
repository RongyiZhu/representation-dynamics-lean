import NeuronStat.Network

/-!
# Lemma 2.2: backward pass, parameter gradients, response, shared direction
-/

open Matrix Finset

namespace NeuronStat

variable {n d : ℕ}

/-- The Frobenius inner product `∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frob {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma frob_smul_vecMulVec {m k : ℕ} (c : ℝ) (a : Fin m → ℝ) (b : Fin k → ℝ)
    (H : Matrix (Fin m) (Fin k) ℝ) : frob (c • vecMulVec a b) H = c * (a ⬝ᵥ H *ᵥ b) := by
  simp only [frob, dotProduct, mulVec, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma gate_dot (a b c : Fin d → ℝ) : gate a b ⬝ᵥ c = b ⬝ᵥ gate a c := by
  simp only [gate, dotProduct]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma gate_gate (a b : Fin d → ℝ) : gate a (gate a b) = gate a b := by
  ext i; simp only [gate]; split_ifs <;> rfl

lemma gate_add (a b c : Fin d → ℝ) : gate a (b + c) = gate a b + gate a c := by
  ext i; simp only [gate, Pi.add_apply]; split_ifs <;> simp

lemma gate_neg (a b : Fin d → ℝ) : gate a (-b) = -gate a b := by
  ext i; simp only [gate, Pi.neg_apply]; split_ifs <;> simp

namespace Net

/-- No LN denominator vanishes and no preactivation sits at the ReLU kink, in blocks `≤ L`. -/
structure Regular (N : Net n d) (L : ℕ) : Prop where
  sigma_pos : ∀ l ≤ L, 0 < sigma (N.x l)
  no_kink : ∀ l, 1 ≤ l → l ≤ L → ∀ i, N.a l i ≠ 0

/-- A path of networks with fixed input and readout, whose weights are differentiable at `t`
with derivatives `dW1`, `dW2`. -/
structure IsPath (N : ℝ → Net n d) (dW1 : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (dW2 : ℕ → Matrix (Fin n) (Fin d) ℝ) (t : ℝ) : Prop where
  x0 : ∀ s, (N s).x0 = (N t).x0
  V : ∀ s, (N s).V = (N t).V
  W1 : ∀ l i j, HasDerivAt (fun s => (N s).W1 l i j) (dW1 l i j) t
  W2 : ∀ l i j, HasDerivAt (fun s => (N s).W2 l i j) (dW2 l i j) t

/-- The differential of `x^l` in the weight direction `(dW1, dW2)`: (50) and (51). -/
noncomputable def dx (N : Net n d) (dW1 : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (dW2 : ℕ → Matrix (Fin n) (Fin d) ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => dx N dW1 dW2 l + dW2 (l + 1) *ᵥ N.p (l + 1)
      + N.W2 (l + 1) *ᵥ gate (N.a (l + 1))
          (dW1 (l + 1) *ᵥ N.u l + N.W1 (l + 1) *ᵥ J (N.x l) (dx N dW1 dW2 l))

end Net

/-! ## Calculus along a path -/

lemma hasDerivAt_mulVec {m k : ℕ} {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {A' : Matrix (Fin m) (Fin k) ℝ}
    {v : ℝ → Fin k → ℝ} {v' : Fin k → ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (v' j) t) (i : Fin m) :
    HasDerivAt (fun s => (A s *ᵥ v s) i) ((A' *ᵥ v t + A t *ᵥ v') i) t := by
  have h : HasDerivAt (fun s => ∑ j, A s i j * v s j) (∑ j, (A' i j * v t j + A t i j * v' j)) t :=
    HasDerivAt.fun_sum fun j _ => (hA i j).mul (hv j)
  refine h.congr_deriv ?_
  simp only [sum_add_distrib, Pi.add_apply, mulVec, dotProduct]

lemma hasDerivAt_relu {a : ℝ → Fin d → ℝ} {a' : Fin d → ℝ} {t : ℝ} {i : Fin d}
    (ha : HasDerivAt (fun s => a s i) (a' i) t) (h : a t i ≠ 0) :
    HasDerivAt (fun s => relu (a s) i) (gate (a t) a' i) t := by
  simp only [relu, gate]
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right h.le.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ha.continuousAt.eventually_lt continuousAt_const h] with s hs
    exact max_eq_right hs.le
  · rw [ite_eq_left h]
    refine ha.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt ha.continuousAt h] with s hs
    exact max_eq_left hs.le

namespace Net

variable {N : ℝ → Net n d} {dW1 : ℕ → Matrix (Fin d) (Fin n) ℝ}
  {dW2 : ℕ → Matrix (Fin n) (Fin d) ℝ} {t : ℝ} {L : ℕ}

/-- The chain rule: `dx` is the derivative of the state along the path. -/
theorem hasDerivAt_x (hN : IsPath N dW1 dW2 t) (hreg : (N t).Regular L) :
    ∀ l ≤ L, ∀ i, HasDerivAt (fun s => (N s).x l i) ((N t).dx dW1 dW2 l i) t := by
  intro l
  induction l with
  | zero =>
    intro _ i
    simp only [x, dx, Pi.zero_apply, hN.x0]
    exact hasDerivAt_const _ _
  | succ l ih =>
    intro hl i
    have hx := ih (by omega)
    have hu : ∀ j, HasDerivAt (fun s => LN ((N s).x l) j) (J ((N t).x l) ((N t).dx dW1 dW2 l) j) t :=
      hasDerivAt_LN hx (hreg.sigma_pos l (by omega))
    have ha := hasDerivAt_mulVec (hN.W1 (l + 1)) hu
    have hp : ∀ j, HasDerivAt (fun s => relu ((N s).W1 (l + 1) *ᵥ LN ((N s).x l)) j) _ t := fun j =>
      hasDerivAt_relu (ha j) (hreg.no_kink (l + 1) (by omega) hl j)
    have h := (hx i).add (hasDerivAt_mulVec (hN.W2 (l + 1)) hp i)
    refine h.congr_deriv ?_
    simp only [dx, Pi.add_apply, add_assoc]
    rfl

/-- One block of the adjoint identity: the matrix acting on `dx` in (51) is the transpose of the
matrix acting on `Y` in (18). -/
lemma dx_dot_Y_succ (N : Net n d) (dW1 : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (dW2 : ℕ → Matrix (Fin n) (Fin d) ℝ) {L l : ℕ} (hl : l < L) (hs : 0 < sigma (N.x l)) :
    N.dx dW1 dW2 (l + 1) ⬝ᵥ N.Y L (l + 1) = N.dx dW1 dW2 l ⬝ᵥ N.Y L l
      + (N.k L (l + 1) ⬝ᵥ dW1 (l + 1) *ᵥ N.u l + N.Y L (l + 1) ⬝ᵥ dW2 (l + 1) *ᵥ N.p (l + 1)) := by
  have hk : ∀ v, (N.W2 (l + 1) *ᵥ gate (N.a (l + 1)) v) ⬝ᵥ N.Y L (l + 1)
      = N.k L (l + 1) ⬝ᵥ v := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← gate_dot]
    rfl
  have hJ : N.dx dW1 dW2 l ⬝ᵥ J (N.x l) ((N.W1 (l + 1))ᵀ *ᵥ N.k L (l + 1))
      = N.k L (l + 1) ⬝ᵥ N.W1 (l + 1) *ᵥ J (N.x l) (N.dx dW1 dW2 l) := by
    rw [← J_symm hs, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [dx, N.Y_step hl, add_dotProduct, add_dotProduct, hk, ← N.Y_step hl, dotProduct_add,
    N.Y_step hl, dotProduct_add, hJ, dotProduct_comm (dW2 (l + 1) *ᵥ N.p (l + 1))]
  ring

/-- `dx^l · Y^l` collects exactly the contributions of blocks `1, …, l`. -/
lemma dx_dot_Y (N : Net n d) (dW1 : ℕ → Matrix (Fin d) (Fin n) ℝ)
    (dW2 : ℕ → Matrix (Fin n) (Fin d) ℝ) {L : ℕ} (hs : ∀ l ≤ L, 0 < sigma (N.x l)) :
    ∀ l ≤ L, N.dx dW1 dW2 l ⬝ᵥ N.Y L l
      = ∑ m ∈ range l, (N.k L (m + 1) ⬝ᵥ dW1 (m + 1) *ᵥ N.u m
          + N.Y L (m + 1) ⬝ᵥ dW2 (m + 1) *ᵥ N.p (m + 1)) := by
  intro l
  induction l with
  | zero => simp [dx]
  | succ l ih =>
    intro hl
    rw [dx_dot_Y_succ N dW1 dW2 (by omega) (hs l (by omega)), ih (by omega), sum_range_succ]

/-- **Lemma 2.2(a)**: `grad1` and `grad2`, the formulas (19), are the gradients of the prediction.
Along every differentiable path of weights, the derivative of `f` is the Frobenius inner product of
these matrices with the velocity of the weights. -/
theorem hasDerivAt_f (hN : IsPath N dW1 dW2 t) (hreg : (N t).Regular L) :
    HasDerivAt (fun s => (N s).f L)
      (∑ m ∈ range L, (frob ((N t).grad1 L (m + 1)) (dW1 (m + 1))
        + frob ((N t).grad2 L (m + 1)) (dW2 (m + 1)))) t := by
  have hsL := hreg.sigma_pos L le_rfl
  have hn : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast width_pos hsL)
  have hu := hasDerivAt_LN (hasDerivAt_x hN hreg L le_rfl) hsL
  have h : HasDerivAt (fun s => ∑ i, (N t).V i * LN ((N s).x L) i)
      (∑ i, (N t).V i * J ((N t).x L) ((N t).dx dW1 dW2 L) i) t :=
    HasDerivAt.fun_sum fun i _ => (hu i).const_mul _
  have hfun : (fun s => (N s).f L) = fun s => ∑ i, (N t).V i * LN ((N s).x L) i := by
    funext s; simp only [f, dotProduct, hN.V s]
  rw [hfun]
  refine h.congr_deriv ?_
  have hadj := (N t).dx_dot_Y dW1 dW2 hreg.sigma_pos L le_rfl
  rw [Y_top, J_smul, dotProduct_smul, smul_eq_mul, ← J_symm hsL, dotProduct_comm] at hadj
  simp only [grad1, grad2, frob_smul_vecMulVec, ← mul_add, ← mul_sum, Nat.add_sub_cancel]
  rw [← hadj]
  change (N t).V ⬝ᵥ _ = _
  field_simp

/-! ## The response (20) -/

/-- The straight path `θ(α) = θ₀ - (α / √n) ∇f₀`. -/
noncomputable def gradPath (N : Net n d) (L : ℕ) (α : ℝ) : Net n d where
  x0 := N.x0
  W1 l := N.W1 l - (α / √n) • N.grad1 L l
  W2 l := N.W2 l - (α / √n) • N.grad2 L l
  V := N.V

lemma gradPath_zero (N : Net n d) (L : ℕ) : N.gradPath L 0 = N := by
  simp [gradPath]

lemma isPath_gradPath (N : Net n d) (L : ℕ) :
    IsPath (N.gradPath L) (fun l => -((√n)⁻¹ • N.grad1 L l)) (fun l => -((√n)⁻¹ • N.grad2 L l)) 0 where
  x0 _ := rfl
  V _ := rfl
  W1 l i j := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const (√n)).mul_const (N.grad1 L l i j)).const_sub
      (N.W1 l i j)
    refine h.congr_deriv ?_
    simp [div_eq_mul_inv]
  W2 l i j := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const (√n)).mul_const (N.grad2 L l i j)).const_sub
      (N.W2 l i j)
    refine h.congr_deriv ?_
    simp [div_eq_mul_inv]

lemma inv_sqrt_grad1_mulVec (N : Net n d) (L l : ℕ) (v : Fin n → ℝ) :
    -((√n)⁻¹ • N.grad1 L l) *ᵥ v = -(((N.u (l - 1) ⬝ᵥ v) / n) • N.k L l) := by
  have : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [grad1, smul_smul, this, neg_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp [div_eq_mul_inv]
  ring

lemma inv_sqrt_grad2_mulVec (N : Net n d) (L l : ℕ) (v : Fin d → ℝ) :
    -((√n)⁻¹ • N.grad2 L l) *ᵥ v = -(((N.p l ⬝ᵥ v) / n) • N.Y L l) := by
  have : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [grad2, smul_smul, this, neg_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp [div_eq_mul_inv]
  ring

/-- Along the gradient path the differential of the state is `-z^l`. -/
lemma dx_gradPath (N : Net n d) {L : ℕ} (hs : ∀ l ≤ L, 0 < sigma (N.x l)) :
    ∀ l ≤ L, N.dx (fun l => -((√n)⁻¹ • N.grad1 L l)) (fun l => -((√n)⁻¹ • N.grad2 L l)) l
      = -N.z L l := by
  intro l
  induction l with
  | zero => intro _; simp [dx, z]
  | succ l ih =>
    intro hl
    have hsl := hs l (by omega)
    have hn : (n : ℝ) ≠ 0 := by
      have := width_pos hsl
      positivity
    have huu : N.u l ⬝ᵥ N.u l / n = 1 := by rw [u, LN_dot_self hsl, div_self hn]
    have hJ : J (N.x l) (-N.z L l) = -J (N.x l) (N.z L l) := by
      rw [← neg_one_smul ℝ, J_smul, neg_one_smul]
    have hk : gate (N.a (l + 1)) (N.k L (l + 1)) = N.k L (l + 1) := gate_gate _ _
    rw [dx, ih (by omega), inv_sqrt_grad1_mulVec, inv_sqrt_grad2_mulVec, Nat.add_sub_cancel, huu,
      one_smul, hJ, mulVec_neg, gate_add, gate_neg, gate_neg, hk, mulVec_add, mulVec_neg,
      mulVec_neg, z]
    change _ = -(_ + _ + _ + N.W2 (l + 1) *ᵥ N.k L (l + 1))
    abel

/-- **Lemma 2.2(b)**: the recursion (20) computes the initial response (7), that is, `z^l` is minus
the derivative of `x^l` along `θ(α) = θ₀ - (α / √n) ∇f₀` at `α = 0`. -/
theorem hasDerivAt_response (N : Net n d) {L : ℕ} (hreg : N.Regular L) {l : ℕ} (hl : l ≤ L)
    (i : Fin n) : HasDerivAt (fun α => (N.gradPath L α).x l i) (-N.z L l i) 0 := by
  have hreg' : (N.gradPath L 0).Regular L := by rwa [gradPath_zero]
  have h := hasDerivAt_x (N.isPath_gradPath L) hreg' l hl i
  rwa [gradPath_zero, N.dx_gradPath hreg.sigma_pos l hl] at h

/-! ## The shared direction (21) -/

/-- `τ̂_l = ‖∇_{θ≤l} f₀‖² / n`. -/
noncomputable def tauHat (N : Net n d) (L l : ℕ) : ℝ :=
  (∑ m ∈ range l, (frob (N.grad1 L (m + 1)) (N.grad1 L (m + 1))
    + frob (N.grad2 L (m + 1)) (N.grad2 L (m + 1)))) / n

/-- **Lemma 2.2(c)**, second line of (21). -/
theorem tauHat_eq (N : Net n d) {L : ℕ} (hs : ∀ l ≤ L, 0 < sigma (N.x l)) {l : ℕ} (hl : l ≤ L) :
    N.tauHat L l = ∑ m ∈ range l, ((N.k L (m + 1) ⬝ᵥ N.k L (m + 1)) / n
      + (N.p (m + 1) ⬝ᵥ N.p (m + 1)) / n * ((N.Y L (m + 1) ⬝ᵥ N.Y L (m + 1)) / n)) := by
  rw [tauHat, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hsm := hs m (by have := mem_range.1 hm; omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos hsm
  have hinv : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
  have key : ∀ {j k : ℕ} (a : Fin j → ℝ) (b : Fin k → ℝ),
      frob ((√n)⁻¹ • vecMulVec a b) ((√n)⁻¹ • vecMulVec a b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) / n := by
    intro j k a b
    rw [frob_smul_vecMulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, hinv]
    have : a ⬝ᵥ MulOpposite.op (b ⬝ᵥ b) • a = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
      simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; field_simp
  rw [grad1, grad2, key, key, Nat.add_sub_cancel, u, LN_dot_self hsm]
  field_simp

/-- **Lemma 2.2(c)**, first line of (21): `⟨z^l, Y^l⟩_n = τ̂_l`. -/
theorem z_dot_Y (N : Net n d) {L : ℕ} (hs : ∀ l ≤ L, 0 < sigma (N.x l)) {l : ℕ} (hl : l ≤ L) :
    (N.z L l ⬝ᵥ N.Y L l) / n = N.tauHat L l := by
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos (hs l hl)
  have h := N.dx_dot_Y (fun l => -((√n)⁻¹ • N.grad1 L l)) (fun l => -((√n)⁻¹ • N.grad2 L l)) hs l hl
  rw [N.dx_gradPath hs l hl, neg_dotProduct] at h
  rw [tauHat_eq N hs hl, ← neg_neg (N.z L l ⬝ᵥ N.Y L l), h, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hsm := hs m (by have := mem_range.1 hm; omega)
  rw [inv_sqrt_grad1_mulVec, inv_sqrt_grad2_mulVec, Nat.add_sub_cancel, u, LN_dot_self hsm,
    div_self hn.ne', one_smul, dotProduct_neg, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  ring

end Net

end NeuronStat
