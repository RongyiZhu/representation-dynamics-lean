import NeuronStat.Linear

/-!
# Finite differences of LayerNorm, ReLU and the gates (Appendix B, deterministic part)

Appendix B compares the network at two nearby parameter values. Here the comparison is made with
exact finite differences and no derivatives, so nothing has to be integrated along a segment and no
special argument is needed when a preactivation crosses the ReLU kink.
-/

open Matrix Finset

namespace NeuronStat

section layernorm

variable {n : ℕ}

lemma center_sub (v w : Fin n → ℝ) : center (v - w) = center v - center w := by
  ext i; simp only [center, Pi.sub_apply, sum_sub_distrib]; ring

lemma J_sub (x v w : Fin n → ℝ) : J x (v - w) = J x v - J x w := by
  rw [sub_eq_add_neg, J_add, ← neg_one_smul ℝ w, J_smul, neg_one_smul, sub_eq_add_neg]

lemma nrm_center_le (v : Fin n → ℝ) : nrm (center v) ≤ nrm v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nrm, dotProduct]
  · have h : nrm (center v) ^ 2 ≤ nrm (center v) * nrm v := by
      rw [nrm_sq, center_dot_center hn]
      exact (le_abs_self _).trans (abs_dot_le _ _)
    rcases (nrm_nonneg (center v)).eq_or_lt with h0 | h0
    · rw [← h0]; exact nrm_nonneg v
    · nlinarith

lemma sigma_eq_nrm (x : Fin n → ℝ) : sigma x = nrm (center x) / √(n : ℝ) := by
  rw [sigma, Real.sqrt_div (dot_self_nonneg _), nrm]

/-- `σ` is a seminorm, so it changes by at most `‖x' - x‖ / √n`. -/
lemma abs_sigma_sub_le (x x' : Fin n → ℝ) : |sigma x' - sigma x| ≤ nrm (x' - x) / √(n : ℝ) := by
  rw [sigma_eq_nrm, sigma_eq_nrm, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  refine div_le_div_of_nonneg_right ((abs_nrm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _)
  rw [← center_sub]
  exact nrm_center_le _

/-- `σ(x) LN(x) = C x`, also when `σ(x) = 0`. -/
lemma sigma_smul_LN (x : Fin n → ℝ) : sigma x • LN x = center x := by
  rcases (sigma_nonneg x).eq_or_lt with h | h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact i.elim0
    · have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have h0 : nrm (center x) = 0 := by
        rw [sigma_eq_nrm, eq_comm, div_eq_zero_iff] at h
        exact h.resolve_right hn'.ne'
      have h1 : center x ⬝ᵥ center x = 0 := by rw [← nrm_sq, h0]; ring
      rw [← h, zero_smul]
      exact (dotProduct_self_eq_zero.1 h1).symm
  · ext i; simp only [Pi.smul_apply, smul_eq_mul, LN]; field_simp

/-- The difference of two normalized states, with only the first denominator. -/
lemma LN_sub_eq {x : Fin n → ℝ} (h : 0 < sigma x) (x' : Fin n → ℝ) :
    LN x' - LN x = (sigma x)⁻¹ • (center (x' - x) - (sigma x' - sigma x) • LN x') := by
  have e : sigma x • (LN x' - LN x) = center (x' - x) - (sigma x' - sigma x) • LN x' := by
    rw [smul_sub, sigma_smul_LN x, center_sub, ← sigma_smul_LN x']; module
  rw [← e, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

lemma sqrt_width_pos {x : Fin n → ℝ} (h : 0 < sigma x) : 0 < √(n : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast width_pos h)

/-- LayerNorm is Lipschitz near a state with `σ(x) > 0`. -/
lemma nrm_LN_sub_le {x : Fin n → ℝ} (h : 0 < sigma x) (x' : Fin n → ℝ) :
    nrm (LN x' - LN x) ≤ 2 / sigma x * nrm (x' - x) := by
  have hn := sqrt_width_pos h
  have h1 : nrm ((sigma x' - sigma x) • LN x') ≤ nrm (x' - x) := by
    rw [nrm_smul]
    calc _ ≤ nrm (x' - x) / √(n : ℝ) * √(n : ℝ) :=
          mul_le_mul (abs_sigma_sub_le x x') (nrm_LN_le x') (nrm_nonneg _)
            (div_nonneg (nrm_nonneg _) hn.le)
      _ = nrm (x' - x) := by field_simp
  have h2 : nrm (center (x' - x) - (sigma x' - sigma x) • LN x') ≤ 2 * nrm (x' - x) := by
    rw [sub_eq_add_neg, ← neg_smul]
    refine (nrm_add_le _ _).trans ?_
    have h3 : nrm (-(sigma x' - sigma x) • LN x') = nrm ((sigma x' - sigma x) • LN x') := by
      rw [nrm_smul, nrm_smul, abs_neg]
    rw [h3]
    linarith [nrm_center_le (x' - x)]
  rw [LN_sub_eq h, nrm_smul, abs_of_pos (inv_pos.2 h)]
  calc (sigma x)⁻¹ * _ ≤ (sigma x)⁻¹ * (2 * nrm (x' - x)) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 h).le
    _ = 2 / sigma x * nrm (x' - x) := by ring

lemma nrm_J_le {x : Fin n → ℝ} (h : 0 < sigma x) (v : Fin n → ℝ) :
    nrm (J x v) ≤ (sigma x)⁻¹ * nrm v := by
  calc nrm (J x v) ≤ √((v ⬝ᵥ v) / sigma x ^ 2) := Real.sqrt_le_sqrt (J_norm_le h v)
    _ = (sigma x)⁻¹ * nrm v := by
      rw [Real.sqrt_div (dot_self_nonneg v), Real.sqrt_sq h.le, nrm]; ring

/-- `σ(x) J(x) v = C v - ⟨u, v⟩ₙ u`. -/
lemma sigma_smul_J {x : Fin n → ℝ} (h : 0 < sigma x) (v : Fin n → ℝ) :
    sigma x • J x v = center v - ((LN x ⬝ᵥ v) / n) • LN x := by
  ext i
  simp only [J, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

/-- **Lemma B.2**, the change of the LN derivative. -/
lemma nrm_J_diff_le {x x' : Fin n → ℝ} (h : 0 < sigma x) (h' : 0 < sigma x') (v : Fin n → ℝ) :
    nrm (J x' v - J x v)
      ≤ ((sigma x * sigma x')⁻¹ + 4 / sigma x ^ 2) * (nrm (x' - x) / √(n : ℝ)) * nrm v := by
  have hn := sqrt_width_pos h
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (n : ℝ) ≠ 0 := by rw [← hnn]; positivity
  -- split off the change of `1/σ` and the change of `u uᵀ`
  have e : J x' v - J x v = (sigma x)⁻¹ • (-(sigma x' - sigma x) • J x' v
      - ((LN x' ⬝ᵥ v) / n) • (LN x' - LN x) - (((LN x' - LN x) ⬝ᵥ v) / n) • LN x) := by
    have e1 : sigma x • (J x' v - J x v) = -(sigma x' - sigma x) • J x' v
        - ((LN x' ⬝ᵥ v) / n) • (LN x' - LN x) - (((LN x' - LN x) ⬝ᵥ v) / n) • LN x := by
      have e2 : sigma x' • J x' v = center v - ((LN x' ⬝ᵥ v) / n) • LN x' := sigma_smul_J h' v
      rw [smul_sub, sigma_smul_J h v, sub_dotProduct]
      have e3 : -(sigma x' - sigma x) • J x' v
          = sigma x • J x' v - (center v - ((LN x' ⬝ᵥ v) / n) • LN x') := by rw [← e2]; module
      rw [e3]; module
    rw [← e1, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  set D := nrm (x' - x) with hD
  have hD0 : 0 ≤ D := nrm_nonneg _
  have hv0 : 0 ≤ nrm v := nrm_nonneg v
  have hu := nrm_LN_sub_le h x'
  have b1 : nrm (-(sigma x' - sigma x) • J x' v) ≤ D / √(n : ℝ) * ((sigma x')⁻¹ * nrm v) := by
    rw [nrm_smul, abs_neg]
    exact mul_le_mul (abs_sigma_sub_le x x') (nrm_J_le h' v) (nrm_nonneg _) (by positivity)
  have b2 : nrm (((LN x' ⬝ᵥ v) / n) • (LN x' - LN x))
      ≤ √(n : ℝ) * nrm v / n * (2 / sigma x * D) := by
    rw [nrm_smul, abs_div, Nat.abs_cast]
    refine mul_le_mul ?_ hu (nrm_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right (nrm_LN_le x') hv0)
  have b3 : nrm ((((LN x' - LN x) ⬝ᵥ v) / n) • LN x)
      ≤ (2 / sigma x * D) * nrm v / n * √(n : ℝ) := by
    rw [nrm_smul, abs_div, Nat.abs_cast]
    refine mul_le_mul ?_ (nrm_LN_le x) (nrm_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hu hv0)
  have tri : ∀ a b c : Fin n → ℝ, nrm (a - b - c) ≤ nrm a + nrm b + nrm c := fun a b c => by
    have hneg : ∀ w : Fin n → ℝ, nrm (-w) = nrm w := fun w => by
      rw [← neg_one_smul ℝ w, nrm_smul]; simp
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine (nrm_add_le _ _).trans ?_
    rw [hneg]
    have := nrm_add_le a (-b)
    rw [hneg] at this
    linarith
  rw [e, nrm_smul, abs_of_pos (inv_pos.2 h)]
  have hfrac : √(n : ℝ) / n = 1 / √(n : ℝ) := by
    rw [div_eq_div_iff hn0 hn.ne', one_mul, hnn]
  calc (sigma x)⁻¹ * _ ≤ (sigma x)⁻¹ * (D / √(n : ℝ) * ((sigma x')⁻¹ * nrm v)
        + √(n : ℝ) * nrm v / n * (2 / sigma x * D) + (2 / sigma x * D) * nrm v / n * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left ((tri _ _ _).trans (add_le_add (add_le_add b1 b2) b3))
        (inv_pos.2 h).le
    _ = (sigma x)⁻¹ * (D / √(n : ℝ) * ((sigma x')⁻¹ * nrm v)
        + (√(n : ℝ) / n) * nrm v * (2 / sigma x * D)
        + (2 / sigma x * D) * nrm v * (√(n : ℝ) / n)) := by ring
    _ = ((sigma x * sigma x')⁻¹ + 4 / sigma x ^ 2) * (D / √(n : ℝ)) * nrm v := by
      rw [hfrac]; field_simp; ring

/-- The second-order remainder of `σ`. -/
lemma abs_sigma_taylor {x : Fin n → ℝ} (h : 0 < sigma x) (x' : Fin n → ℝ) :
    |sigma x' - sigma x - (LN x ⬝ᵥ (x' - x)) / n| ≤ nrm (x' - x) ^ 2 / (2 * n * sigma x) := by
  have hn : 0 < n := width_pos h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ∀ y : Fin n → ℝ, n * sigma y ^ 2 = center y ⬝ᵥ center y := fun y => by
    rw [sigma_sq]; field_simp
  -- `(σ' - σ - ⟨u, δ⟩ₙ) 2σ = ‖C δ‖² / n - (σ' - σ)²`
  have hcross : center x ⬝ᵥ center (x' - x) = sigma x * (LN x ⬝ᵥ (x' - x)) := by
    rw [center_dot_center hn, ← sigma_smul_LN x, smul_dotProduct, smul_eq_mul]
  have e1 : n * sigma x' ^ 2 = n * sigma x ^ 2 + 2 * (sigma x * (LN x ⬝ᵥ (x' - x)))
      + center (x' - x) ⬝ᵥ center (x' - x) := by
    rw [hsq, hsq, ← hcross]
    have : center x' = center x + center (x' - x) := by rw [← center_add]; congr 1; abel
    rw [this]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (center (x' - x)) (center x)]
    ring
  have e2 : (sigma x' - sigma x - (LN x ⬝ᵥ (x' - x)) / n) * (2 * n * sigma x)
      = center (x' - x) ⬝ᵥ center (x' - x) - n * (sigma x' - sigma x) ^ 2 := by
    field_simp
    linear_combination e1
  have h1 : 0 ≤ center (x' - x) ⬝ᵥ center (x' - x) := dot_self_nonneg _
  have h2 : center (x' - x) ⬝ᵥ center (x' - x) ≤ nrm (x' - x) ^ 2 := by
    rw [← nrm_sq]
    exact pow_le_pow_left₀ (nrm_nonneg _) (nrm_center_le _) 2
  have h3 : n * (sigma x' - sigma x) ^ 2 ≤ nrm (x' - x) ^ 2 := by
    have := abs_sigma_sub_le x x'
    rw [← sq_abs (sigma x' - sigma x)]
    calc n * |sigma x' - sigma x| ^ 2 ≤ n * (nrm (x' - x) / √(n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) this 2) hn'.le
      _ = nrm (x' - x) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn'.le]; field_simp
  have h4 : 0 ≤ n * (sigma x' - sigma x) ^ 2 := by positivity
  have hpos : 0 < 2 * n * sigma x := by positivity
  rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, e2, abs_le]
  constructor <;> linarith

/-- The second-order remainder of LayerNorm. -/
lemma nrm_LN_taylor {x : Fin n → ℝ} (h : 0 < sigma x) (x' : Fin n → ℝ) :
    nrm (LN x' - LN x - J x (x' - x)) ≤ 3 / sigma x ^ 2 * (nrm (x' - x) ^ 2 / √(n : ℝ)) := by
  have hn := sqrt_width_pos h
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast width_pos h
  have e : LN x' - LN x - J x (x' - x) = (sigma x)⁻¹ • (-(sigma x' - sigma x) • (LN x' - LN x)
      + (-(sigma x' - sigma x - (LN x ⬝ᵥ (x' - x)) / n)) • LN x) := by
    have e1 : sigma x • (LN x' - LN x - J x (x' - x)) = -(sigma x' - sigma x) • (LN x' - LN x)
        + (-(sigma x' - sigma x - (LN x ⬝ᵥ (x' - x)) / n)) • LN x := by
      have e2 : sigma x • (LN x' - LN x) = center (x' - x) - (sigma x' - sigma x) • LN x' := by
        rw [LN_sub_eq h, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
      rw [smul_sub, e2, sigma_smul_J h]; module
    rw [← e1, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  set D := nrm (x' - x) with hD
  have hD0 : 0 ≤ D := nrm_nonneg _
  rw [e, nrm_smul, abs_of_pos (inv_pos.2 h)]
  have b1 : nrm (-(sigma x' - sigma x) • (LN x' - LN x)) ≤ D / √(n : ℝ) * (2 / sigma x * D) := by
    rw [nrm_smul, abs_neg]
    exact mul_le_mul (abs_sigma_sub_le x x') (nrm_LN_sub_le h x') (nrm_nonneg _) (by positivity)
  have b2 : nrm ((-(sigma x' - sigma x - (LN x ⬝ᵥ (x' - x)) / n)) • LN x)
      ≤ D ^ 2 / (2 * n * sigma x) * √(n : ℝ) := by
    rw [nrm_smul, abs_neg]
    exact mul_le_mul (abs_sigma_taylor h x') (nrm_LN_le x) (nrm_nonneg _) (by positivity)
  calc (sigma x)⁻¹ * _ ≤ (sigma x)⁻¹ * (D / √(n : ℝ) * (2 / sigma x * D)
        + D ^ 2 / (2 * n * sigma x) * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left ((nrm_add_le _ _).trans (add_le_add b1 b2)) (inv_pos.2 h).le
    _ = 5 / 2 / sigma x ^ 2 * (D ^ 2 / √(n : ℝ)) := by
      have : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := hnn.symm
      rw [this, Real.sqrt_mul_self hn.le]
      field_simp; ring
    _ ≤ 3 / sigma x ^ 2 * (D ^ 2 / √(n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end layernorm

/-! ## ReLU and the gates -/

section gates

variable {d : ℕ}

lemma nrm_le_of_abs_le {a b : Fin d → ℝ} (h : ∀ i, |a i| ≤ |b i|) : nrm a ≤ nrm b := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  rw [← abs_mul_abs_self (a i), ← abs_mul_abs_self (b i)]
  exact mul_self_le_mul_self (abs_nonneg _) (h i)

/-- ReLU is 1-Lipschitz. -/
lemma nrm_relu_sub_le (a a' : Fin d → ℝ) : nrm (relu a' - relu a) ≤ nrm (a' - a) := by
  refine nrm_le_of_abs_le fun i => ?_
  simp only [Pi.sub_apply, relu]
  exact abs_max_sub_max_le_abs _ _ _

/-- The number of coordinates with a small preactivation. -/
noncomputable def smallCount (δ : ℝ) (a : Fin d → ℝ) : ℝ := ∑ i, if |a i| ≤ δ then (1 : ℝ) else 0

/-- **Lemma B.3**, the counting bound (52): a gate can switch only where the initial preactivation is
small or where the preactivation has moved a lot. Combined with **Lemma B.4**, (53): the mass of `b`
on the switched coordinates. The switched set may depend on `b`. -/
lemma nrm_gate_sub_sq_le (a a' b : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    nrm (gate a' b - gate a b) ^ 2
      ≤ √(smallCount δ a + nrm (a' - a) ^ 2 / δ ^ 2) * √(∑ i, b i ^ 4) := by
  set S : Finset (Fin d) := univ.filter fun i => ¬ (0 < a' i ↔ 0 < a i) with hS
  have h1 : nrm (gate a' b - gate a b) ^ 2 = ∑ i ∈ S, b i ^ 2 := by
    rw [nrm_sq, hS, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, gate]
    by_cases h : 0 < a' i <;> by_cases h' : 0 < a i <;> simp [h, h', sq]
  have h2 : (S.card : ℝ) ≤ smallCount δ a + nrm (a' - a) ^ 2 / δ ^ 2 := by
    have hpt : ∀ i ∈ S, (1 : ℝ) ≤ (if |a i| ≤ δ then (1 : ℝ) else 0)
        + (a' i - a i) ^ 2 / δ ^ 2 := by
      intro i hi
      rw [hS, mem_filter] at hi
      have hsw : |a i| ≤ |a' i - a i| := by
        by_cases h : 0 < a' i
        · have h' : ¬ 0 < a i := fun h' => hi.2 ⟨fun _ => h', fun _ => h⟩
          rw [abs_of_nonpos (not_lt.1 h'), abs_of_pos (by linarith [not_lt.1 h'])]
          linarith
        · have h' : 0 < a i := by
            by_contra h'
            exact hi.2 ⟨fun h1 => absurd h1 h, fun h1 => absurd h1 h'⟩
          rw [abs_of_pos h', abs_of_neg (by linarith [not_lt.1 h])]
          linarith [not_lt.1 h]
      split_ifs with hs
      · have : 0 ≤ (a' i - a i) ^ 2 / δ ^ 2 := by positivity
        linarith
      · rw [zero_add, le_div_iff₀ (by positivity), one_mul, ← sq_abs (a' i - a i)]
        exact pow_le_pow_left₀ hδ.le ((not_le.1 hs).le.trans hsw) 2
    calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, ((if |a i| ≤ δ then (1 : ℝ) else 0) + (a' i - a i) ^ 2 / δ ^ 2) := sum_le_sum hpt
      _ ≤ ∑ i, ((if |a i| ≤ δ then (1 : ℝ) else 0) + (a' i - a i) ^ 2 / δ ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
          split_ifs <;> positivity
      _ = smallCount δ a + nrm (a' - a) ^ 2 / δ ^ 2 := by
        rw [sum_add_distrib, ← sum_div, nrm_sq, smallCount]
        congr 2
        exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  -- Cauchy–Schwarz on the switched coordinates
  have h3 : (∑ i ∈ S, b i ^ 2) ^ 2 ≤ S.card * ∑ i, b i ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => b i ^ 2)
    have e : ∀ i, (b i ^ 2) ^ 2 = b i ^ 4 := fun i => by ring
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, e] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity
  have h4 : 0 ≤ ∑ i ∈ S, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h5 : 0 ≤ ∑ i, b i ^ 4 := sum_nonneg fun i _ => by positivity
  rw [h1, ← Real.sqrt_mul' _ h5]
  exact Real.le_sqrt_of_sq_le (h3.trans (mul_le_mul_of_nonneg_right h2 h5))

lemma abs_relu_taylor (a x y : ℝ) :
    |max y 0 - max x 0 - (if 0 < a then y - x else 0)|
      ≤ |(if 0 < x then y - x else 0) - (if 0 < a then y - x else 0)|
        + |(if 0 < y then y - x else 0) - (if 0 < a then y - x else 0)| := by
  have hm : ∀ t : ℝ, max t 0 = if 0 < t then t else 0 := fun t => by
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.1 h)
  have h1 := le_abs_self (y - x)
  have h2 := neg_abs_le (y - x)
  have h3 := abs_nonneg (y - x)
  rw [hm, hm]
  split_ifs <;>
    simp only [sub_self, sub_zero, zero_sub, abs_zero, add_zero, zero_add, abs_neg, le_refl,
      not_lt] at * <;>
    (rw [abs_le]; constructor <;> linarith)

/-- The change of ReLU is the initial gate applied to the change of the preactivation, up to the mass
on coordinates whose gate has switched. -/
lemma nrm_relu_taylor (a a' a'' : Fin d → ℝ) :
    nrm (relu a'' - relu a' - gate a (a'' - a'))
      ≤ nrm (gate a' (a'' - a') - gate a (a'' - a'))
        + nrm (gate a'' (a'' - a') - gate a (a'' - a')) := by
  have hle : ∀ i, |(relu a'' - relu a' - gate a (a'' - a')) i|
      ≤ |((fun i => |(gate a' (a'' - a') - gate a (a'' - a')) i|)
          + fun i => |(gate a'' (a'' - a') - gate a (a'' - a')) i|) i| := fun i => by
    refine le_trans ?_ (le_abs_self _)
    simp only [Pi.add_apply, Pi.sub_apply, gate, relu]
    exact abs_relu_taylor _ _ _
  have habs : ∀ v : Fin d → ℝ, nrm (fun i => |v i|) = nrm v := fun v =>
    le_antisymm (nrm_le_of_abs_le fun i => by simp) (nrm_le_of_abs_le fun i => by simp)
  refine (nrm_le_of_abs_le hle).trans ((nrm_add_le _ _).trans ?_)
  rw [habs, habs]

end gates

end NeuronStat
