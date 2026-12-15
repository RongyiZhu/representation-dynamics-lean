import Mathlib

/-!
# Depth asymptotics (Definition 1.2, Proposition 6.1, Theorem 1(iii))

Everything here concerns the deterministic sequences that the width limit leaves behind.
Equation numbers refer to the post (see `README.md`).
-/

open Filter Topology Asymptotics

namespace NeuronStat

/-! ## Definition 1.2 -/

/-- `λ_ρ = (1 + ρ) / 2`. -/
noncomputable def lam (ρ : ℝ) : ℝ := (1 + ρ) / 2

/-- `q_l = q_{l-1} + 1/2`, the limiting second moment of the state (8). -/
noncomputable def q (q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | l + 1 => q q₀ l + 1 / 2

/-- `τ_l = τ_{l-1} + λ_ρ / q_l` with `τ_0 = 0` (8). -/
noncomputable def tau (q₀ ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => tau q₀ ρ l + lam ρ / q q₀ (l + 1)

/-- `M_l = q_l τ_l` (8). -/
noncomputable def M (q₀ ρ : ℝ) (l : ℕ) : ℝ := q q₀ l * tau q₀ ρ l

/-- `T_l = T_{l-1} + (M_l² - M_{l-1}²) / q_l + ω_l`, with
`ω_l = T_{l-1} / (2 q_{l-1}) + (1 + τ_{l-1})² / (2 ρ q_l)` written out (9), (10). -/
noncomputable def T (q₀ ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => T q₀ ρ l + (M q₀ ρ (l + 1) ^ 2 - M q₀ ρ l ^ 2) / q q₀ (l + 1)
      + (T q₀ ρ l / (2 * q q₀ l) + (1 + tau q₀ ρ l) ^ 2 / (2 * ρ * q q₀ (l + 1)))

/-- `K_{l,L} = √T_l / τ_L`. -/
noncomputable def K (q₀ ρ : ℝ) (l L : ℕ) : ℝ := √(T q₀ ρ l) / tau q₀ ρ L

variable {q₀ ρ : ℝ}

/-! ## Elementary facts -/

lemma q_eq (q₀ : ℝ) (l : ℕ) : q q₀ l = q₀ + l / 2 := by
  induction l with
  | zero => simp [q]
  | succ l ih => rw [q, ih]; push_cast; ring

lemma q_pos (hq : 0 < q₀) (l : ℕ) : 0 < q q₀ l := by
  rw [q_eq]; positivity

lemma lam_pos (hρ : 0 < ρ) : 0 < lam ρ := by unfold lam; positivity

/-- Lower half of the integral comparison in Step 1 of the proof of (iii). -/
lemma tau_lower (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) :
    2 * lam ρ * (Real.log (l + 1 + 2 * q₀) - Real.log (1 + 2 * q₀)) ≤ tau q₀ ρ l := by
  have hlam := lam_pos hρ
  induction l with
  | zero => simp [tau]
  | succ l ih =>
    have hp : (0 : ℝ) < l + 1 + 2 * q₀ := by positivity
    have hstep : Real.log (l + 1 + 1 + 2 * q₀) - Real.log (l + 1 + 2 * q₀)
        ≤ 1 / (l + 1 + 2 * q₀) := by
      rw [← Real.log_div (by positivity) hp.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have hq' : lam ρ / q q₀ (l + 1) = 2 * lam ρ * (1 / (l + 1 + 2 * q₀)) := by
      rw [q_eq]; push_cast; field_simp; ring
    rw [tau, hq']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * lam ρ)]

/-- Upper half of the integral comparison. -/
lemma tau_upper (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) :
    tau q₀ ρ l ≤ 2 * lam ρ * (Real.log (l + 2 * q₀) - Real.log (2 * q₀)) := by
  have hlam := lam_pos hρ
  induction l with
  | zero => simp [tau]
  | succ l ih =>
    have hp : (0 : ℝ) < l + 1 + 2 * q₀ := by positivity
    have hp0 : (0 : ℝ) < l + 2 * q₀ := by positivity
    have hstep : 1 / (l + 1 + 2 * q₀)
        ≤ Real.log (l + 1 + 2 * q₀) - Real.log (l + 2 * q₀) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (l + 2 * q₀) / (l + 1 + 2 * q₀) by positivity)
      rw [Real.log_div hp0.ne' hp.ne'] at this
      have h2 : (l + 2 * q₀) / (l + 1 + 2 * q₀) - 1 = -(1 / (l + 1 + 2 * q₀)) := by
        field_simp; ring
      linarith
    have hq' : lam ρ / q q₀ (l + 1) = 2 * lam ρ * (1 / (l + 1 + 2 * q₀)) := by
      rw [q_eq]; push_cast; field_simp; ring
    rw [tau, hq']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * lam ρ)]

lemma tau_nonneg (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) : 0 ≤ tau q₀ ρ l := by
  induction l with
  | zero => simp [tau]
  | succ l ih =>
    have := div_pos (lam_pos hρ) (q_pos hq (l + 1))
    rw [tau]; linarith

lemma tau_pos (hq : 0 < q₀) (hρ : 0 < ρ) {l : ℕ} (hl : 0 < l) : 0 < tau q₀ ρ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have := div_pos (lam_pos hρ) (q_pos hq (m + 1))
  have := tau_nonneg hq hρ m
  rw [Nat.succ_eq_add_one, tau]; linarith

lemma T_nonneg (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) : 0 ≤ T q₀ ρ l := by
  induction l with
  | zero => simp [T]
  | succ l ih =>
    have h1 := q_pos hq l
    have h2 := q_pos hq (l + 1)
    have hM : M q₀ ρ l ≤ M q₀ ρ (l + 1) := by
      unfold M
      have ht : tau q₀ ρ l ≤ tau q₀ ρ (l + 1) := by
        rw [tau]; linarith [div_pos (lam_pos hρ) h2]
      have hqq : q q₀ l ≤ q q₀ (l + 1) := by rw [q]; linarith
      exact mul_le_mul hqq ht (tau_nonneg hq hρ l) h2.le
    have hM0 : 0 ≤ M q₀ ρ l := mul_nonneg h1.le (tau_nonneg hq hρ l)
    have : 0 ≤ M q₀ ρ (l + 1) ^ 2 - M q₀ ρ l ^ 2 := by nlinarith
    rw [T]
    positivity

/-- (48): `τ_l = (1 + ρ) log l + O(1)`, with an explicit constant. -/
theorem tau_sub_log_bounded (hq : 0 < q₀) (hρ : 0 < ρ) {l : ℕ} (hl : 1 ≤ l) :
    |tau q₀ ρ l - (1 + ρ) * Real.log l|
      ≤ (1 + ρ) * (Real.log (1 + 2 * q₀) + |Real.log (2 * q₀)|) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlp : (0 : ℝ) < l := by linarith
  have hlam : 2 * lam ρ = 1 + ρ := by unfold lam; ring
  have hlo := tau_lower hq hρ l
  have hup := tau_upper hq hρ l
  rw [hlam] at hlo hup
  have h1 : Real.log l ≤ Real.log (l + 1 + 2 * q₀) := Real.log_le_log hlp (by linarith)
  have h2 : Real.log (l + 2 * q₀) ≤ Real.log l + Real.log (1 + 2 * q₀) := by
    rw [← Real.log_mul hlp.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h3 : 0 ≤ Real.log (1 + 2 * q₀) := Real.log_nonneg (by linarith)
  have h4 := neg_abs_le (Real.log (2 * q₀))
  have h5 := abs_nonneg (Real.log (2 * q₀))
  have hr : 0 < 1 + ρ := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hr.le, mul_nonneg hr.le h5]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hr.le, mul_le_mul_of_nonneg_left h4 hr.le]

lemma tendsto_log_nat : Tendsto (fun l : ℕ => Real.log l) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `τ_l / log l → 1 + ρ`. -/
lemma tau_div_log (hq : 0 < q₀) (hρ : 0 < ρ) :
    Tendsto (fun l : ℕ => tau q₀ ρ l / Real.log l) atTop (𝓝 (1 + ρ)) := by
  set C := (1 + ρ) * (Real.log (1 + 2 * q₀) + |Real.log (2 * q₀)|)
  have h0 : Tendsto (fun l : ℕ => (tau q₀ ρ l - (1 + ρ) * Real.log l) / Real.log l)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_log_nat.const_div_atTop C)
    filter_upwards [eventually_ge_atTop 2] with l hl
    have hlog : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog]
    exact div_le_div_of_nonneg_right (tau_sub_log_bounded hq hρ (by omega)) hlog.le
  have h1 := h0.add_const (1 + ρ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with l hl
  have hlog : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  field_simp
  ring

/-! ## Proposition 6.1 -/

/-- The remainder in (45). -/
noncomputable def Rem (q₀ ρ : ℝ) (l : ℕ) : ℝ :=
  T q₀ ρ l / q q₀ l - tau q₀ ρ l ^ 2 - tau q₀ ρ l ^ 3 / (3 * lam ρ)

/-- The increment of the remainder, the summand of (47). -/
noncomputable def remInc (q₀ ρ : ℝ) (l : ℕ) : ℝ :=
  ((1 + tau q₀ ρ l) ^ 2 / (2 * ρ) - tau q₀ ρ l ^ 2 / 4 - lam ρ * tau q₀ ρ l) / q q₀ (l + 1) ^ 2
    - lam ρ ^ 2 / (3 * q q₀ (l + 1) ^ 3)

/-- The algebra of Steps 1 and 2 in the proof of Proposition 6.1. -/
lemma Rem_succ (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) :
    Rem q₀ ρ (l + 1) = Rem q₀ ρ l + remInc q₀ ρ l := by
  have h1 := q_pos hq l
  have h3 := lam_pos hρ
  have h2 : 0 < q q₀ l + 1 / 2 := by linarith
  unfold Rem remInc
  rw [T]
  unfold M
  rw [tau, q]
  generalize T q₀ ρ l = t
  generalize tau q₀ ρ l = s
  generalize q q₀ l = r at *
  generalize lam ρ = c at *
  field_simp
  ring

/-- (47). -/
lemma Rem_eq_sum (hq : 0 < q₀) (hρ : 0 < ρ) (l : ℕ) :
    Rem q₀ ρ l = ∑ m ∈ Finset.range l, remInc q₀ ρ m := by
  induction l with
  | zero => simp [Rem, T, tau]
  | succ l ih => rw [Rem_succ hq hρ, ih, Finset.sum_range_succ]

lemma tau_isBigO_rpow (hq : 0 < q₀) (hρ : 0 < ρ) :
    (fun l : ℕ => tau q₀ ρ l) =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : (fun l : ℕ => tau q₀ ρ l) =O[atTop] fun l : ℕ => Real.log l := by
    refine isBigO_of_div_tendsto_nhds ?_ (1 + ρ) (tau_div_log hq hρ)
    filter_upwards [eventually_ge_atTop 2] with l hl h
    exact absurd h (Real.log_pos (by exact_mod_cast hl)).ne'
  exact h1.trans ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
    tendsto_natCast_atTop_atTop).isBigO

/-- Step 3: the increments are summable. -/
lemma summable_remInc (hq : 0 < q₀) (hρ : 0 < ρ) : Summable (remInc q₀ ρ) := by
  have hone : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 4 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have : (1 : ℝ) ≤ (l : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hl) (by norm_num)
    rw [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans this)]
    exact this
  have htau := tau_isBigO_rpow hq hρ
  have hsq : ∀ f g : ℕ → ℝ, f =O[atTop] (fun l : ℕ => (l : ℝ) ^ (1 / 4 : ℝ)) →
      g =O[atTop] (fun l : ℕ => (l : ℝ) ^ (1 / 4 : ℝ)) →
      (fun l => f l * g l) =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 2 : ℝ) := by
    intro f g hf hg
    refine (hf.mul hg).congr_right fun l => ?_
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg l) (by norm_num) (by norm_num)]
    norm_num
  have hqinv : (fun l : ℕ => (q q₀ (l + 1))⁻¹) =O[atTop] fun l : ℕ => (l : ℝ) ^ (-1 : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hqp := q_pos hq (l + 1)
    rw [Real.rpow_neg_one, norm_inv, norm_inv, Real.norm_of_nonneg hqp.le,
      Real.norm_of_nonneg hl'.le, q_eq]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    push_cast
    field_simp
    linarith
  have hnum : (fun l : ℕ => (1 + tau q₀ ρ l) ^ 2 / (2 * ρ) - tau q₀ ρ l ^ 2 / 4
      - lam ρ * tau q₀ ρ l - lam ρ ^ 2 / 3 * (q q₀ (l + 1))⁻¹)
      =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 2 : ℝ) := by
    have a1 := (hsq _ _ (hone.add htau) (hone.add htau)).const_mul_left (1 / (2 * ρ))
    have a2 := (hsq _ _ htau htau).const_mul_left (1 / 4)
    have a3 := (hsq _ _ hone htau).const_mul_left (lam ρ)
    have hone' : (fun _ : ℕ => (1 : ℝ)) =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using hsq _ _ hone hone
    have a4 : (fun l : ℕ => lam ρ ^ 2 / 3 * (q q₀ (l + 1))⁻¹)
        =O[atTop] fun l : ℕ => (l : ℝ) ^ (1 / 2 : ℝ) := by
      refine IsBigO.const_mul_left (IsBigO.trans ?_ hone') _
      refine IsBigO.of_bound (q₀⁻¹) (Eventually.of_forall fun l => ?_)
      have hqp := q_pos hq (l + 1)
      rw [norm_inv, Real.norm_of_nonneg hqp.le, norm_one, mul_one]
      refine inv_anti₀ hq ?_
      rw [q_eq]; linarith [show (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / 2 by positivity]
    refine (((a1.sub a2).sub a3).sub a4).congr_left fun l => ?_
    ring
  have hall : remInc q₀ ρ =O[atTop] fun l : ℕ => (l : ℝ) ^ (-(3 / 2) : ℝ) := by
    have h := hnum.mul (hqinv.mul hqinv)
    refine (h.congr_left fun l => ?_).congr' EventuallyEq.rfl ?_
    · have := (q_pos hq (l + 1)).ne'
      unfold remInc
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      rw [← Real.rpow_add hl', ← Real.rpow_add hl']
      norm_num
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num)) hall

/-- **Proposition 6.1**: `T_l / q_l = τ_l² + τ_l³ / (3 λ_ρ) + R_l` with `R_l` convergent. -/
theorem finite_depth_expansion (hq : 0 < q₀) (hρ : 0 < ρ) :
    ∃ R : ℕ → ℝ, (∃ r, Tendsto R atTop (𝓝 r)) ∧
      ∀ l, T q₀ ρ l / q q₀ l = tau q₀ ρ l ^ 2 + tau q₀ ρ l ^ 3 / (3 * lam ρ) + R l := by
  refine ⟨Rem q₀ ρ, ⟨∑' m, remInc q₀ ρ m, ?_⟩, fun l => by unfold Rem; ring⟩
  refine (summable_remInc hq hρ).hasSum.tendsto_sum_nat.congr fun l => ?_
  rw [Rem_eq_sum hq hρ]

/-! ## Theorem 1(iii) -/

/-- (49): `T_l ∼ (1 + ρ)² / 3 · l (log l)³`, as a limit of ratios. -/
theorem T_div_tendsto (hq : 0 < q₀) (hρ : 0 < ρ) :
    Tendsto (fun l : ℕ => T q₀ ρ l / (l * Real.log l ^ 3)) atTop (𝓝 ((1 + ρ) ^ 2 / 3)) := by
  obtain ⟨R, ⟨r, hR⟩, hT⟩ := finite_depth_expansion hq hρ
  have hlam := lam_pos hρ
  have hlog := tendsto_log_nat
  have hinv : Tendsto (fun l : ℕ => (Real.log l)⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have hqdiv : Tendsto (fun l : ℕ => q q₀ l / l) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat q₀).add_const (1 / 2)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    rw [q_eq]; field_simp
  have htau := tau_div_log hq hρ
  have hmain := hqdiv.mul ((((htau.pow 2).mul hinv).add ((htau.pow 3).div_const (3 * lam ρ))).add
    (hR.mul (hinv.pow 3)))
  have hval : 1 / 2 * ((1 + ρ) ^ 2 * 0 + (1 + ρ) ^ 3 / (3 * lam ρ) + r * 0 ^ 3)
      = (1 + ρ) ^ 2 / 3 := by
    unfold lam
    field_simp
    ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with l hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hlg : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  have hqp := q_pos hq l
  have hTl : T q₀ ρ l = q q₀ l *
      (tau q₀ ρ l ^ 2 + tau q₀ ρ l ^ 3 / (3 * lam ρ) + R l) := by
    rw [← hT l]; field_simp
  rw [hTl]
  field_simp

section floor

variable {ε : ℝ}

lemma tendsto_floor (hε : 0 < ε) : Tendsto (fun L : ℕ => ⌊ε * L⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)

lemma floor_div (hε : 0 < ε) :
    Tendsto (fun L : ℕ => (⌊ε * L⌋₊ : ℝ) / L) atTop (𝓝 ε) :=
  (tendsto_nat_floor_mul_div_atTop hε.le).comp tendsto_natCast_atTop_atTop

/-- `log ⌊εL⌋ / log L → 1`. -/
lemma log_floor_div (hε : 0 < ε) :
    Tendsto (fun L : ℕ => Real.log ⌊ε * L⌋₊ / Real.log L) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℕ => Real.log ((⌊ε * L⌋₊ : ℝ) / L)) atTop (𝓝 (Real.log ε)) :=
    (Real.continuousAt_log hε.ne').tendsto.comp (floor_div hε)
  have h2 := (h1.mul tendsto_log_nat.inv_tendsto_atTop).add_const 1
  rw [mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_floor hε).eventually_ge_atTop 1] with L hL hf
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hf' : (0 : ℝ) < ⌊ε * L⌋₊ := by exact_mod_cast hf
  have hlg : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  rw [Real.log_div hf'.ne' hL'.ne', Pi.inv_apply]
  field_simp
  ring

/-- `T_{⌊εL⌋} / (L (log L)³) → ε (1 + ρ)² / 3`. -/
lemma T_floor_div (hq : 0 < q₀) (hρ : 0 < ρ) (hε : 0 < ε) :
    Tendsto (fun L : ℕ => T q₀ ρ ⌊ε * L⌋₊ / (L * Real.log L ^ 3)) atTop
      (𝓝 ((1 + ρ) ^ 2 / 3 * ε)) := by
  have h := (((T_div_tendsto hq hρ).comp (tendsto_floor hε)).mul (floor_div hε)).mul
    ((log_floor_div hε).pow 3)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_floor hε).eventually_ge_atTop 2] with L hL hf
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hf' : (0 : ℝ) < ⌊ε * L⌋₊ := by exact_mod_cast (by omega : 0 < ⌊ε * L⌋₊)
  have hlg : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hlf : 0 < Real.log ⌊ε * L⌋₊ := Real.log_pos (by exact_mod_cast hf)
  simp only [Function.comp_apply]
  field_simp

/-- **Theorem 1(iii)**, first half of (15):
`K_{⌊εL⌋,L} ∼ √(ε L log L / 3)` as `L → ∞`, for fixed `0 < ε`. -/
theorem depth_limit (hq : 0 < q₀) (hρ : 0 < ρ) (hε : 0 < ε) :
    (fun L : ℕ => K q₀ ρ ⌊ε * L⌋₊ L) ~[atTop] fun L : ℕ => √(ε * L * Real.log L / 3) := by
  have hr : (0 : ℝ) < 1 + ρ := by linarith
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [eventually_ge_atTop 2] with L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hlg : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
    positivity
  · have h := (T_floor_div hq hρ hε).div ((tau_div_log hq hρ).pow 2) (by positivity)
    have h2 := (h.div_const (ε / 3)).sqrt
    have hval : √((1 + ρ) ^ 2 / 3 * ε / (1 + ρ) ^ 2 / (ε / 3)) = 1 := by
      rw [show (1 + ρ) ^ 2 / 3 * ε / (1 + ρ) ^ 2 / (ε / 3) = 1 by field_simp, Real.sqrt_one]
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hlg : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
    have htp := tau_pos hq hρ (show 0 < L by omega)
    have hT := T_nonneg hq hρ ⌊ε * L⌋₊
    simp only [Pi.div_apply, K]
    rw [← Real.sqrt_sq htp.le, ← Real.sqrt_div hT, ← Real.sqrt_div (by positivity),
      Real.sqrt_sq htp.le]
    congr 1
    field_simp

/-- **Theorem 1(iii)**, second half of (15): `K_{⌊εL⌋,L} / K_{L,L} → √ε`. -/
theorem depth_ratio (hq : 0 < q₀) (hρ : 0 < ρ) (hε : 0 < ε) :
    Tendsto (fun L : ℕ => K q₀ ρ ⌊ε * L⌋₊ L / K q₀ ρ L L) atTop (𝓝 (√ε)) := by
  have hr : (0 : ℝ) < 1 + ρ := by linarith
  have h := ((T_floor_div hq hρ hε).div (T_div_tendsto hq hρ) (by positivity)).sqrt
  rw [show (1 + ρ) ^ 2 / 3 * ε / ((1 + ρ) ^ 2 / 3) = ε by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlg : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have htp := tau_pos hq hρ (show 0 < L by omega)
  have hT := T_nonneg hq hρ ⌊ε * L⌋₊
  simp only [Pi.div_apply, K]
  rw [div_div_div_cancel_right₀ htp.ne', div_div_div_cancel_right₀ (by positivity),
    Real.sqrt_div hT]

end floor

end NeuronStat
