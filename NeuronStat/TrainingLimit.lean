import NeuronStat.Initial

/-!
# Theorem 1(ii): training

SGD on one example with rate `η = ζ / (n τ_L)`, run for a fixed number `t` of steps from the Gaussian
initialization. `training_limit` states (12), (13), (14) and the law of the initial error with
explicit probabilities under the initialization law.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## From (13) to (14) -/

section rms

variable {α : Type*} {F : Filter α} {n d : α → ℕ} {L : ℕ} {N : ∀ s, Net (n s) (d s)}

/-- **(14)** from (13): the size of the representation change is the size of the initial response
times `|χ₀| γ_t / τ_L`. -/
theorem rms_change {Δ z : ∀ s, Fin (n s) → ℝ} {χ : α → ℝ} {γ τ T : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    (hn : ∀ᶠ s in F, 0 < n s) (hχ : Bd F χ)
    (hΔ : Vn F fun s => nrm (Δ s + (χ s * γ / (√(n s : ℝ) * τ)) • z s))
    (hz : Tendsto (fun s => nrm (z s) / √(n s : ℝ)) F (𝓝 √T)) :
    Vn F fun s => √(n s : ℝ) * √((∑ i, Δ s i ^ 2) / n s) - |χ s| * γ * (√T / τ) := by
  have hz' : Vn F fun s => nrm (z s) / √(n s : ℝ) - √T := by
    have := hz.sub_const √T
    rwa [sub_self] at this
  have hχ' := hχ.abs
  have h := hΔ.add ((hχ'.mul (Bd.const (γ / τ))).mul_vn hz'.abs)
  refine h.mono ?_
  filter_upwards [hn] with s hs
  have hs' : (0 : ℝ) < √(n s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have e1 : √(n s : ℝ) * √((∑ i, Δ s i ^ 2) / n s) = nrm (Δ s) := by
    rw [Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg _), mul_div_cancel₀ _ hs'.ne', nrm]
    congr 1
    exact sum_congr rfl fun i _ => sq _
  have e2 : nrm (-((χ s * γ / (√(n s : ℝ) * τ)) • z s)) = |χ s| * (γ / τ) * (nrm (z s) / √(n s : ℝ)) := by
    rw [← neg_smul, nrm_smul, abs_neg, abs_div, abs_mul, abs_of_nonneg hγ, abs_of_pos (mul_pos hs' hτ)]
    field_simp
  have h1 := abs_nrm_sub_le (Δ s) (-((χ s * γ / (√(n s : ℝ) * τ)) • z s))
  rw [sub_neg_eq_add, e2] at h1
  rw [e1]
  have e3 : nrm (Δ s) - |χ s| * γ * (√T / τ)
      = (nrm (Δ s) - |χ s| * (γ / τ) * (nrm (z s) / √(n s : ℝ)))
        + |χ s| * (γ / τ) * (nrm (z s) / √(n s : ℝ) - √T) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans (add_le_add h1 (le_of_eq ?_))
  rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (div_nonneg hγ hτ.le)]

end rms

/-! ## The initial error -/

section error

variable {d : ℕ → ℕ} {q0 ρ : ℝ}

/-- For large widths the input is not constant. -/
lemma eventually_sigma_x0 (hq : 0 < q0) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) :
    ∀ᶠ n in atTop, 0 < sigma (x0 n) := by
  have h := (h2.sub (h1.pow 2)).sqrt
  rw [zero_pow two_ne_zero, sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (Real.sqrt_pos.2 hq)), eventually_gt_atTop 0] with n hn h0
  rwa [sigma, center_dot_self h0]

/-- `χ₀ ~ N(-y, 1)` exactly, for all large widths. -/
theorem eventually_law_error (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) (L : ℕ) (y : ℝ) :
    ∀ᶠ n in atTop, (initLaw n (d n) L).map (fun W => (mkNet (x0 n) W).f L - y)
      = gaussianReal (-y) 1 := by
  filter_upwards [eventually_sigma_x0 hq h1 h2, (tendsto_d hρ hd).eventually_gt_atTop 0,
    eventually_ge_atTop 2] with n hx hdn hn
  exact law_error hn hdn hx L y

/-- The initial error is bounded in probability. -/
theorem error_bd (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) (L : ℕ) (y : ℝ) :
    Bd (whp (initSeq d L)) fun s => (mkNet (x0 s.1) s.2).f L - y := by
  have hm : ∀ n, Measurable fun W : Weights n (d n) L => (mkNet (x0 n) W).f L - y := fun n =>
    (measurable_dot (measNet_mkNet (x0 n)).V (measurable_LN ((measNet_mkNet (x0 n)).x L))).sub_const y
  have hfin : ∫⁻ t, ENNReal.ofReal |t| ∂gaussianReal (-y) 1 ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := -y) (v := 1) 1).integrable (by norm_num)
    exact h.abs.lintegral_lt_top.ne
  exact (Tight.of_law hm hfin (eventually_law_error hq hρ hd h1 h2 L y)).bd

end error

/-! ## The theorem -/

section main

variable {d : ℕ → ℕ} {q0 ρ : ℝ}

/-- **Theorem 1(ii), training.** One-example SGD with rate `ζ / (n τ_L)`, `0 < ζ < 2`, for a fixed
number `t` of steps. The four parts are (12), (13), (14) and the law of the initial error. The first
three are convergence in probability under the initialization law, written out. -/
theorem training_limit (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (∑ i, x0 n i) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (∑ i, x0 n i ^ 2) / n) atTop (𝓝 q0)) {L : ℕ} (hL : 1 ≤ L)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ2 : ζ < 2) (y : ℝ) (t : ℕ) :
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n => initLaw n (d n) L
        {W | δ ≤ |(((mkNet (x0 n) W).train L (ζ / (n * tau q0 ρ L)) y t).f L - y)
            - (1 - ζ) ^ t * ((mkNet (x0 n) W).f L - y)|}) atTop (𝓝 0))
      ∧ (∀ l ≤ L, ∀ δ : ℝ, 0 < δ → Tendsto (fun n => initLaw n (d n) L
        {W | δ ≤ √(∑ i, (((mkNet (x0 n) W).train L (ζ / (n * tau q0 ρ L)) y t).x l i
              - (mkNet (x0 n) W).x l i
            + ((mkNet (x0 n) W).f L - y) * (1 - (1 - ζ) ^ t) / (√(n : ℝ) * tau q0 ρ L)
              * (mkNet (x0 n) W).z L l i) ^ 2)}) atTop (𝓝 0))
      ∧ (∀ l ≤ L, ∀ δ : ℝ, 0 < δ → Tendsto (fun n => initLaw n (d n) L
        {W | δ ≤ |√(n : ℝ) * √((∑ i, (((mkNet (x0 n) W).train L (ζ / (n * tau q0 ρ L)) y t).x l i
              - (mkNet (x0 n) W).x l i) ^ 2) / n)
            - |(mkNet (x0 n) W).f L - y| * (1 - (1 - ζ) ^ t) * K q0 ρ l L|}) atTop (𝓝 0))
      ∧ ∀ᶠ n in atTop, (initLaw n (d n) L).map (fun W => (mkNet (x0 n) W).f L - y)
          = gaussianReal (-y) 1 := by
  have h1' : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0) :=
    h1.congr fun n => by simp [dotProduct]
  have h2' : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0) :=
    h2.congr fun n => by simp [dotProduct, sq]
  have hτ : 0 < tau q0 ρ L := tau_pos hq hρ hL
  have hχ := error_bd hq hρ hd h1' h2' L y
  have hstart := start_init (L := L) hq hρ hd h1' h2'
  obtain ⟨-, r1, r2⟩ := hstart.train (ζ := ζ) hτ (tauHat_limit hq hρ hd h1' h2' le_rfl) hχ t
  have hγ : 0 ≤ 1 - (1 - ζ) ^ t := by
    have h : |(1 - ζ) ^ t| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith [(abs_le.1 h).2]
  refine ⟨fun δ hδ => ?_, fun l hl δ hδ => ?_, fun l hl δ hδ => ?_,
    eventually_law_error hq hρ hd h1' h2' L y⟩
  · have h := tendsto_whp_iff.1 r1 δ hδ
    simpa only [sub_zero] using h
  · have h := tendsto_whp_iff.1 (r2 l hl) δ hδ
    refine h.congr fun n => ?_
    congr 1
    ext W
    simp only [Set.mem_ofPred_eq, sub_zero]
    rw [abs_of_nonneg (nrm_nonneg _), nrm]
    have e : ∀ v : Fin n → ℝ, v ⬝ᵥ v = ∑ i, v i ^ 2 := fun v => sum_congr rfl fun i _ => (sq _).symm
    rw [e]
    rfl
  · have h := rms_change hγ hτ hstart.pos hχ (r2 l hl) (nrm_z_limit hq hρ hd h1' h2' hl)
    have h' := tendsto_whp_iff.1 h δ hδ
    simpa only [sub_zero, Pi.sub_apply, K] using h'

/-- With probability tending to one, no LayerNorm denominator of the trained network vanishes, so the
iterates never use the convention `x / 0 = 0` (the last statement of Lemma 5.2, along the run). -/
theorem training_sigma_pos (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (∑ i, x0 n i) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (∑ i, x0 n i ^ 2) / n) atTop (𝓝 q0)) {L : ℕ} (hL : 1 ≤ L)
    (ζ y : ℝ) (t : ℕ) :
    Tendsto (fun n => initLaw n (d n) L
      {W | ¬ ∀ s ≤ t, ∀ l ≤ L,
        0 < sigma (((mkNet (x0 n) W).train L (ζ / (n * tau q0 ρ L)) y s).x l)}) atTop (𝓝 0) := by
  have h1' : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0) :=
    h1.congr fun n => by simp [dotProduct]
  have h2' : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0) :=
    h2.congr fun n => by simp [dotProduct, sq]
  have hstart := start_init (L := L) hq hρ hd h1' h2'
  have hχ := error_bd hq hρ hd h1' h2' L y
  have hlim := tauHat_limit (L := L) hq hρ hd h1' h2' le_rfl
  refine (eventually_whp (P := initSeq d L) (p := fun s => ∀ r ≤ t, ∀ l ≤ L,
    0 < sigma (((mkNet (x0 s.1) s.2).train L (ζ / (s.1 * tau q0 ρ L)) y r).x l))).1 ?_
  have h : ∀ r ∈ Finset.range (t + 1), ∀ l ∈ Finset.range (L + 1),
      ∀ᶠ s : Σ n, Weights n (d n) L in whp (initSeq d L),
        0 < sigma (((mkNet (x0 s.1) s.2).train L (ζ / (s.1 * tau q0 ρ L)) y r).x l) :=
    fun r _ l hl => (hstart.train (ζ := ζ) (tau_pos hq hρ hL) hlim hχ r).1.sigma_pos hstart
      (by have := Finset.mem_range.1 hl; omega)
  have h' := (Filter.eventually_all_finset _).2 fun r hr => (Filter.eventually_all_finset _).2 (h r hr)
  filter_upwards [h'] with s hs r hr l hl
  exact hs r (Finset.mem_range.2 (by omega)) l (Finset.mem_range.2 (by omega))

end main

end NeuronStat
