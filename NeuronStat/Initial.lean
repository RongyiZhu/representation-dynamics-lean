import NeuronStat.WidthLimit
import NeuronStat.Steps

/-!
# The network at initialization, as the training analysis needs it

* Almost surely no LayerNorm denominator vanishes (Lemma 3.2(iii)), and the prediction is exactly
  standard normal (Lemma 5.1).
* Vectors that are linear in the readout have bounded fourth moments (Lemma B.4).
* Few initial preactivations are close to zero (Lemma B.3).

Together with the limits of `WidthLimit.lean` this gives `start_init`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## LayerNorm denominators are positive almost surely -/

section positivity

variable {n d L : ℕ}

/-- A nondegenerate Gaussian vector does not make the centered state vanish. -/
lemma ae_sigma_pos (hn : 2 ≤ n) (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ g ∂gaussVec n v, 0 < sigma (x + g) := by
  set i : Fin n := ⟨0, by omega⟩ with hi
  set j : Fin n := ⟨1, by omega⟩ with hj
  have hij : i ≠ j := by simp [hi, hj]
  set e : Fin n → ℝ := Pi.single i 1 - Pi.single j 1 with he
  have hdot : ∀ g : Fin n → ℝ, g ⬝ᵥ e = g i - g j := fun g => by
    rw [he, dotProduct_sub, dotProduct_single_one, dotProduct_single_one]
  have hee : e ⬝ᵥ e = 2 := by
    rw [hdot, he]
    simp [hij, hij.symm]
    norm_num
  have hlaw := measurePreserving_dot e v
  have hvar : v * (e ⬝ᵥ e).toNNReal ≠ 0 := by
    rw [hee]
    exact mul_ne_zero hv (by simp)
  have h0 : ∀ᵐ t ∂gaussianReal 0 (v * (e ⬝ᵥ e).toNNReal), t ≠ x j - x i := by
    have := nullSingletonClass_gaussianReal (μ := 0) hvar
    rw [ae_iff]
    simp
  filter_upwards [hlaw.quasiMeasurePreserving.ae h0] with g hg
  rcases (sigma_nonneg (x + g)).eq_or_lt with h | h
  · refine absurd ?_ hg
    have hc : center (x + g) = 0 := by rw [← sigma_smul_LN, ← h, zero_smul]
    have h1 := congrFun hc i
    have h2 := congrFun hc j
    simp only [center, Pi.add_apply, Pi.zero_apply] at h1 h2
    rw [hdot]
    linarith
  · exact h

lemma ae_sigma_pos_mulVec (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : 0 < sigma x) (p : Fin d → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) : ∀ᵐ B ∂gaussMat n d v, 0 < sigma (x + B *ᵥ p) := by
  by_cases hp : p = 0
  · subst hp
    exact Eventually.of_forall fun B => by rw [mulVec_zero, add_zero]; exact hx
  · have hpp : 0 < p ⬝ᵥ p := lt_of_le_of_ne (dot_self_nonneg p) fun h =>
      hp (dotProduct_self_eq_zero.1 h.symm)
    have hvar : v * (p ⬝ᵥ p).toNNReal ≠ 0 := mul_ne_zero hv (Real.toNNReal_pos.2 hpp).ne'
    exact (measurePreserving_mulVec p v).quasiMeasurePreserving.ae (ae_sigma_pos hn x hvar)

/-- Replacing one ingredient by an independent copy: an almost sure statement may be checked over the
fresh value alone. -/
lemma ae_of_resample {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G] {P : Measure Ω}
    {γ : Measure G} [SFinite P] [SFinite γ] {S : Ω × G → Ω} (hS : MeasurePreserving S (P.prod γ) P)
    {q : Ω → Prop} (hq : MeasurableSet {ω | q ω}) (h : ∀ᵐ ω ∂P, ∀ᵐ g ∂γ, q (S (ω, g))) :
    ∀ᵐ ω ∂P, q ω := by
  have h1 : ∀ᵐ p ∂P.prod γ, q (S p) := (Measure.ae_prod_iff_ae_ae (hS.measurable hq)).2 h
  have h2 := (ae_map_iff hS.measurable.aemeasurable hq).2 h1
  rwa [hS.map_eq] at h2

/-- **Lemma 3.2(iii)**: almost surely every `σ_l` is positive, as soon as the input is not constant
and the widths are at least `2` and `1`. -/
theorem draw_sigma_pos (hn : 2 ≤ n) (hd : 0 < d) {x0 : Fin n → ℝ} (hx : 0 < sigma x0) {l : ℕ}
    (hl : l ≤ L) : ∀ᵐ ω : Draw n d L ∂drawLaw n d L, 0 < sigma (xs x0 ω.a ω.B l) := by
  induction l with
  | zero => exact Eventually.of_forall fun _ => hx
  | succ l ih =>
    have h : l < L := by omega
    have ih := ih (by omega)
    have hv : (d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hd.ne')
    obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨l, h⟩ := ⟨_, rfl⟩
    have hjv : (j : ℕ) + (l + 1) = L := by rw [hj]; exact rev_add h
    have hS : MeasurePreserving
        (fun p : Draw n d L × Matrix (Fin n) (Fin d) ℝ =>
          ((p.1.1, (update p.1.2.1 j p.2, p.1.2.2)) : Draw n d L))
        ((drawLaw n d L).prod (gaussMat n d (d : ℝ≥0)⁻¹)) (drawLaw n d L) :=
      resample_snd (resample_fst (resample_pi (fun _ => gaussMat n d (d : ℝ≥0)⁻¹) j))
    refine ae_of_resample hS (measurableSet_lt measurable_const (measurable_sigma
      (measurable_xs x0 Draw.measurable_a Draw.measurable_B (l + 1)))) ?_
    filter_upwards [ih] with ω hω
    filter_upwards [ae_sigma_pos_mulVec hn hω (relu (Draw.a ω j)) hv] with G hG
    have e1 : xs x0 ω.1.1 (update ω.2.1 j G) l = xs x0 ω.1.1 ω.2.1 l :=
      xs_congr (fun _ _ => rfl) fun i hi => update_of_ne (fun hij => by subst hij; omega) _ _
    change 0 < sigma (xs x0 ω.1.1 (update ω.2.1 j G) (l + 1))
    simp only [xs, h, dite_true, ← hj, e1, update_self]
    exact hG

theorem draw_sigma_pos_all (hn : 2 ≤ n) (hd : 0 < d) {x0 : Fin n → ℝ} (hx : 0 < sigma x0) :
    ∀ᵐ ω : Draw n d L ∂drawLaw n d L, ∀ l ≤ L, 0 < sigma (xs x0 ω.a ω.B l) := by
  rw [ae_all_iff]
  intro l
  by_cases hl : l ≤ L
  · filter_upwards [draw_sigma_pos hn hd hx hl] with ω hω _ using hω
  · exact Eventually.of_forall fun _ h => absurd h hl

/-- **Lemma 3.2(iii)**: at every width `n ≥ 2`, `d ≥ 1` with a nonconstant input, the Gaussian network
almost surely has positive LayerNorm denominators and no preactivation at the kink. -/
theorem ae_regular (hn : 2 ≤ n) (hd : 0 < d) {x0 : Fin n → ℝ} (hx : 0 < sigma x0) (L : ℕ) :
    ∀ᵐ W ∂initLaw n d L, (mkNet x0 W).Regular L := by
  have hW := measurePreserving_weights (d := d) (L := L) (show 0 < n by omega) x0
  rw [← hW.map_eq, ae_map_iff hW.measurable.aemeasurable ((measNet_mkNet x0).regular L)]
  filter_upwards [draw_sigma_pos_all (L := L) hn hd hx, draw_no_kink n d L] with ω hs hks
  refine ⟨fun l hl => by rw [mkNet_x hs hl]; exact hs l hl, fun l hl1 hl2 i => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [mkNet_a hs (by omega) rfl]
  exact hks _ i

/-! ## The law of the prediction -/

/-- On the draws, the prediction is `wᵀ LN(x^L) / √n`, which is exactly standard normal. -/
lemma draw_prediction_law (hn : 2 ≤ n) (hd : 0 < d) {x0 : Fin n → ℝ} (hx : 0 < sigma x0) :
    MeasurePreserving (fun ω : Draw n d L =>
        (√(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • ω.w) ⬝ᵥ LN (xs x0 ω.a ω.B L))
      (drawLaw n d L) (gaussianReal 0 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : Measurable fun ω : Draw n d L => LN (xs x0 ω.a ω.B L) :=
    measurable_LN (measurable_xs x0 Draw.measurable_a Draw.measurable_B L)
  have hm : Measurable fun ω : Draw n d L =>
      (√(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • ω.w) ⬝ᵥ LN (xs x0 ω.a ω.B L) :=
    measurable_dot (measurable_smul_vec measurable_const Draw.measurable_w) hu
  have hS : MeasurePreserving (fun p : Draw n d L × (Fin n → ℝ) =>
      (((p.1.1.1, p.2), p.1.2) : Draw n d L)) ((drawLaw n d L).prod (gaussVec n 1))
      (drawLaw n d L) := resample_fst (resample_snd resample_self)
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, ← hS.measure_preimage (hm hA).nullMeasurableSet,
    Measure.prod_apply (hS.measurable (hm hA))]
  have key : ∀ᵐ ω : Draw n d L ∂drawLaw n d L,
      gaussVec n 1 (Prod.mk ω ⁻¹' ((fun p : Draw n d L × (Fin n → ℝ) =>
        (((p.1.1.1, p.2), p.1.2) : Draw n d L)) ⁻¹' ((fun ω : Draw n d L =>
          (√(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • ω.w) ⬝ᵥ LN (xs x0 ω.a ω.B L)) ⁻¹' A)))
        = gaussianReal 0 1 A := by
    filter_upwards [draw_sigma_pos hn hd hx le_rfl] with ω hω
    set y : Fin n → ℝ := √(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • LN (xs x0 ω.a ω.B L) with hy
    have hyy : y ⬝ᵥ y = 1 := by
      rw [hy, smul_dotProduct, dotProduct_smul, LN_dot_self hω, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      push_cast
      field_simp
    have hlaw := measurePreserving_dot y 1
    rw [hyy, one_mul, Real.toNNReal_one] at hlaw
    rw [← hlaw.measure_preimage hA.nullMeasurableSet]
    congr 1
    ext g
    simp only [Set.mem_preimage, hy, dotProduct_smul]
    change (√(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • g) ⬝ᵥ LN (xs x0 ω.a ω.B L) ∈ A ↔ _
    rw [smul_dotProduct]
  rw [lintegral_congr_ae key, lintegral_const, measure_univ, mul_one]

/-- **Lemma 5.1**, law of the initial error: `χ₀ = f₀ - y ~ N(-y, 1)`, exactly, at every width. -/
theorem law_error (hn : 2 ≤ n) (hd : 0 < d) {x0 : Fin n → ℝ} (hx : 0 < sigma x0) (L : ℕ) (y : ℝ) :
    (initLaw n d L).map (fun W => (mkNet x0 W).f L - y) = gaussianReal (-y) 1 := by
  have hW := measurePreserving_weights (d := d) (L := L) (show 0 < n by omega) x0
  have hf : Measurable fun W : Weights n d L => (mkNet x0 W).f L :=
    measurable_dot (measNet_mkNet x0).V (measurable_LN ((measNet_mkNet x0).x L))
  have h1 : (initLaw n d L).map (fun W => (mkNet x0 W).f L) = gaussianReal 0 1 := by
    rw [← hW.map_eq, Measure.map_map hf hW.measurable, ← (draw_prediction_law (L := L) hn hd hx).map_eq]
    refine Measure.map_congr ?_
    filter_upwards [draw_sigma_pos_all (L := L) hn hd hx] with ω hω
    change (mkNet x0 (ω.weights x0)).V ⬝ᵥ LN ((mkNet x0 (ω.weights x0)).x L) = _
    rw [mkNet_x hω le_rfl]
    rfl
  have h2 : (fun W : Weights n d L => (mkNet x0 W).f L - y)
      = (fun t => t - y) ∘ fun W => (mkNet x0 W).f L := rfl
  have hs : Measurable fun t : ℝ => t - y := by fun_prop
  rw [h2, ← Measure.map_map hs hf, h1, gaussianReal_map_sub_const, zero_sub]

end positivity

/-! ## Tightness -/

section tight

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

lemma exists_div_le {V ε : ℝ≥0∞} (hV : V ≠ ∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ V / ENNReal.ofReal M ≤ ε := by
  by_cases hε' : ε = ∞
  · exact ⟨1, one_pos, by rw [hε']; exact le_top⟩
  have hfin : V / ε ≠ ∞ := ENNReal.div_ne_top hV hε.ne'
  refine ⟨(V / ε).toReal + 1, by positivity, ENNReal.div_le_of_le_mul ?_⟩
  have h1 : V / ε ≤ ENNReal.ofReal ((V / ε).toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [ENNReal.div_le_iff hε.ne' hε'] at h1
  rwa [mul_comm] at h1

/-- Conditional Markov inequality: if the mean of `|X|` over a fresh ingredient is bounded with
probability tending to one, then `X = O_p(1)`. -/
theorem Tight.of_resample [∀ n, IsProbabilityMeasure (P n)]
    {G : ℕ → Type*} [∀ n, MeasurableSpace (G n)] {γ : ∀ n, Measure (G n)}
    [∀ n, IsProbabilityMeasure (γ n)] {S : ∀ n, Ω n × G n → Ω n}
    (hS : ∀ n, MeasurePreserving (S n) ((P n).prod (γ n)) (P n))
    {X : (Σ n, Ω n) → ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩) {V : ℝ≥0∞} (hV : V ≠ ∞)
    (h : ∀ᶠ s in whp P, ∫⁻ g, ENNReal.ofReal |X ⟨s.1, S s.1 (s.2, g)⟩| ∂γ s.1 ≤ V) :
    Tight P X := by
  intro ε hε
  obtain ⟨M, hM, hVM⟩ := exists_div_le hV (ENNReal.half_pos hε.ne')
  refine ⟨M, hM, ?_⟩
  have h' := (ENNReal.tendsto_nhds_zero.1 (eventually_whp.1 h)) (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [h'] with n hn
  set B : Set (Ω n) := {ω | ¬ ∫⁻ g, ENNReal.ofReal |X ⟨n, S n (ω, g)⟩| ∂γ n ≤ V} with hB
  have hE : MeasurableSet {ω | M < |X ⟨n, ω⟩|} := measurableSet_lt measurable_const (hX n).norm
  have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  have key : P n {ω | M < |X ⟨n, ω⟩|} ≤ P n B + V / ENNReal.ofReal M := by
    rw [← (hS n).measure_preimage hE.nullMeasurableSet, Measure.prod_apply ((hS n).measurable hE)]
    calc ∫⁻ ω, γ n (Prod.mk ω ⁻¹' (S n ⁻¹' {ω | M < |X ⟨n, ω⟩|})) ∂P n
        ≤ ∫⁻ ω, ((toMeasurable (P n) B).indicator 1 ω + V / ENNReal.ofReal M) ∂P n := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ toMeasurable (P n) B
          · simp only [Set.indicator_of_mem hω, Pi.one_apply]
            exact prob_le_one.trans le_self_add
          · have hω' : ω ∉ B := fun h => hω (subset_toMeasurable _ _ h)
            simp only [hB, Set.mem_ofPred_eq, not_not] at hω'
            have hm : Measurable fun g => ENNReal.ofReal |X ⟨n, S n (ω, g)⟩| :=
              ((hX n).comp ((hS n).measurable.comp measurable_prodMk_left)).norm.ennreal_ofReal
            have hmk := meas_ge_le_lintegral_div (μ := γ n) hm.aemeasurable hM0
              ENNReal.ofReal_ne_top
            simp only [Set.indicator_of_notMem hω, zero_add]
            refine (measure_mono fun g hg => ?_).trans
              (hmk.trans (ENNReal.div_le_div_right hω' _))
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hg ⊢
            exact ENNReal.ofReal_le_ofReal hg.le
      _ = P n B + V / ENNReal.ofReal M := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
          simp
  calc P n {ω | M < |X ⟨n, ω⟩|} ≤ P n B + V / ENNReal.ofReal M := key
    _ ≤ ε / 2 + ε / 2 := add_le_add hn hVM
    _ = ε := ENNReal.add_halves ε

/-- A quantity with the same law, up to finitely many widths, is bounded in probability. -/
lemma Tight.of_law {X : (Σ n, Ω n) → ℝ} {μ : Measure ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (hμ : ∫⁻ t, ENNReal.ofReal |t| ∂μ ≠ ∞)
    (h : ∀ᶠ n in atTop, (P n).map (fun ω => X ⟨n, ω⟩) = μ) : Tight P X := fun ε hε => by
  obtain ⟨M, hM, hVM⟩ := exists_div_le hμ hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with n hn
  have hE : MeasurableSet {t : ℝ | M < |t|} := measurableSet_lt measurable_const measurable_norm
  have e : P n {ω | M < |X ⟨n, ω⟩|} = μ {t | M < |t|} := by
    rw [← hn, Measure.map_apply (hX n) hE]; rfl
  rw [e]
  refine le_trans ((measure_mono fun t ht => ?_).trans (meas_ge_le_lintegral_div
    measurable_norm.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.2 hM).ne'
    ENNReal.ofReal_ne_top)) hVM
  exact ENNReal.ofReal_le_ofReal (le_of_lt ht)

/-- Tightness does not see events of vanishing probability. -/
lemma Tight.congr' {X Y : (Σ n, Ω n) → ℝ} (h : Tight P Y) (he : ∀ᶠ s in whp P, X s = Y s) :
    Tight P X := fun ε hε => by
  obtain ⟨M, hM, h1⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M, hM, ?_⟩
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 (eventually_whp.1 he)) (ε / 2)
    (ENNReal.half_pos hε.ne')] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
  by_cases hc : X ⟨n, ω⟩ = Y ⟨n, ω⟩
  · left
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rwa [← hc]
  · right; exact hc

end tight

/-! ## Lemma B.4: fourth moments of linear functions of the readout -/

/-- The mean of a normalized sum of nonnegative terms. -/
lemma lintegral_mean_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {m : ℕ}
    {f : Fin m → α → ℝ} (hf : ∀ i, Measurable (f i)) (h0 : ∀ i x, 0 ≤ f i x) {B : ℝ≥0∞}
    (hB : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ ≤ B) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal |(∑ i, f i x) / (n : ℝ)| ∂μ ≤ ENNReal.ofReal ((m : ℝ) / n) * B := by
  have hm : ∀ i, Measurable fun x => ENNReal.ofReal (f i x) := fun i => (hf i).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |(∑ i, f i x) / (n : ℝ)| ∂μ
      = ∫⁻ x, ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i, ENNReal.ofReal (f i x) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i x, ← ENNReal.ofReal_mul (by positivity),
          abs_of_nonneg (div_nonneg (sum_nonneg fun i _ => h0 i x) (Nat.cast_nonneg n)),
          div_eq_inv_mul]
    _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum _ fun i _ => hm i]
    _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _i : Fin m, B := by
        gcongr with i _
        exact hB i
    _ = ENNReal.ofReal ((m : ℝ) / n) * B := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

section fourth

/-- The fourth moment of a standard normal. Only its finiteness is used. -/
noncomputable def m4 : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (t ^ 4) ∂gaussianReal 0 1

lemma m4_ne_top : m4 ≠ ∞ := by
  have h : MemLp (id : ℝ → ℝ) (4 : ℕ) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by norm_num)
  have h2 := (h.integrable_norm_pow (by norm_num)).lintegral_lt_top.ne
  refine ne_of_eq_of_ne (lintegral_congr fun t => ?_) h2
  simp only [id, Real.norm_eq_abs]
  rw [show |t| ^ 4 = t ^ 4 from by rw [← abs_pow]; exact abs_of_nonneg (by positivity)]

/-- If `|φ g| ≤ c ‖g‖` for a linear functional `φ`, then `E φ(g)⁴ ≤ c⁴ E Z⁴`. -/
lemma lintegral_linear_fourth {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : IsLinearMap ℝ φ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ g, |φ g| ≤ c * nrm g) :
    ∫⁻ g, ENNReal.ofReal (φ g ^ 4) ∂gaussVec k 1 ≤ ENNReal.ofReal (c ^ 4) * m4 := by
  set e : Fin k → ℝ := fun i => φ fun j => if i = j then 1 else 0 with he
  have hrep : ∀ g, φ g = g ⬝ᵥ e := fun g => by
    have := LinearMap.pi_apply_eq_sum_univ (hφ.mk' φ) g
    simp only [IsLinearMap.mk'_apply, smul_eq_mul] at this
    exact this
  have hle : nrm e ≤ c := by
    have h1 : nrm e * nrm e ≤ c * nrm e := by
      have h2 := (le_abs_self _).trans (h e)
      rw [hrep, ← nrm_sq, sq] at h2
      exact h2
    rcases (nrm_nonneg e).eq_or_lt with h0 | h0
    · rw [← h0]; exact hc
    · exact le_of_mul_le_mul_right h1 h0
  have h1 := (measurePreserving_dot e 1).lintegral_comp
    (f := fun t : ℝ => ENNReal.ofReal (t ^ 4)) (by fun_prop)
  have h2 : gaussianReal 0 (1 * (e ⬝ᵥ e).toNNReal) = (gaussianReal 0 1).map (nrm e * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      push_cast
      rw [Real.coe_toNNReal _ (dot_self_nonneg e), nrm_sq]
      ring
  simp only [hrep]
  rw [h1, h2, lintegral_map (by fun_prop) (by fun_prop), m4,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun t => ?_
  simp only
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (nrm_nonneg e) hle 4

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} {S : ∀ n, Ω n × (Fin n → ℝ) → Ω n}
  {w : ∀ s : Σ n, Ω n, Fin s.1 → ℝ} {y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ}

lemma abs_apply_le_nrm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ nrm v := by
  rw [← Real.sqrt_sq_eq_abs, nrm]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (mem_univ i)

/-- **Lemma B.4**: the empirical fourth moment of a vector that is linear in the readout, with bounded
operator norm, is bounded in probability. -/
theorem LinBdd.fourth (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S) (hy : LinBdd P S y)
    {κ : ℝ} (hκ : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ κ * n) :
    Tight P fun s => (∑ i, y s i ^ 4) / s.1 := by
  obtain ⟨C, hC0, hC⟩ := hy.bdd
  have hmeas : ∀ n, Measurable fun ω : Ω n => (∑ i, (y ⟨n, ω⟩ : Fin (m n) → ℝ) i ^ 4) / (n : ℝ) :=
    fun n => by
      have h : ∀ i, Measurable fun ω : Ω n => (y ⟨n, ω⟩ : Fin (m n) → ℝ) i ^ 4 := fun i =>
        ((measurable_pi_apply i).comp (hy.meas n)).pow_const 4
      exact (Finset.measurable_sum univ fun i _ => h i).div_const (n : ℝ)
  refine Tight.of_resample (V := ENNReal.ofReal κ * (ENNReal.ofReal (C ^ 4) * m4)) hw.pres hmeas
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top m4_ne_top)) ?_
  filter_upwards [hC, eventually_whp_det (eventually_gt_atTop 0), eventually_whp_det hκ]
    with s hs hn hm
  obtain ⟨n, ω⟩ := s
  simp only at hs hn hm ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ i : Fin (m n), ∫⁻ g, ENNReal.ofReal ((y ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) i ^ 4)
      ∂gaussVec n 1 ≤ ENNReal.ofReal (C ^ 4) * m4 := fun i => by
    refine lintegral_linear_fourth (φ := fun g : Fin n → ℝ => (y ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) i)
      { map_add := fun g g' => by rw [(hy.lin n ω).map_add]; rfl
        map_smul := fun c g => by rw [(hy.lin n ω).map_smul]; rfl } hC0 fun g => ?_
    exact (abs_apply_le_nrm _ i).trans (hs g)
  have hmi : ∀ i : Fin (m n), Measurable fun g : Fin n → ℝ =>
      (y ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) i ^ 4 := fun i =>
    ((measurable_pi_apply i).comp ((hy.meas n).comp ((hw.pres n).measurable.comp
      measurable_prodMk_left))).pow_const 4
  refine (lintegral_mean_le (gaussVec n 1) hmi (fun i g => by positivity) hi n).trans ?_
  gcongr
  rw [div_le_iff₀ hn']
  exact hm

end fourth

/-! ## Lemma B.3: few preactivations are close to zero -/

section gates

/-- The standard normal density is at most one. -/
lemma gaussian_small_ball (δ : ℝ) :
    gaussianReal 0 1 {t | |t| ≤ δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ 1 := fun x => by
    rw [gaussianPDF_def, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    refine (mul_le_mul (inv_le_one_of_one_le₀ ?_) (Real.exp_le_one_iff.2 ?_) (Real.exp_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    · rw [Real.one_le_sqrt]
      have := Real.pi_gt_three
      push_cast
      linarith
    · have h1 : (0 : ℝ) ≤ (x - 0) ^ 2 := sq_nonneg _
      have h2 : (0 : ℝ) ≤ 2 * ((1 : ℝ≥0) : ℝ) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h1) h2
  have hset : {t : ℝ | |t| ≤ δ} = Set.Icc (-δ) δ :=
    Set.ext fun t => abs_le (a := t) (b := δ)
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in {t : ℝ | |t| ≤ δ}, gaussianPDF 0 1 x
      ≤ ∫⁻ _ in {t : ℝ | |t| ≤ δ}, 1 := lintegral_mono fun x => hpdf x
    _ = ENNReal.ofReal (2 * δ) := by
        rw [setLIntegral_const, one_mul, hset, Real.volume_Icc]
        congr 1
        ring

lemma measurable_smallCount {α : Type*} [MeasurableSpace α] {d : ℕ} {a : α → Fin d → ℝ}
    (ha : Measurable a) (δ : ℝ) : Measurable fun ω => smallCount δ (a ω) :=
  Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le ((measurable_pi_apply i).comp ha).norm measurable_const)
    measurable_const measurable_const

/-- At a fixed width, the expected fraction of preactivations below `δ` is at most `2δ d/n`. -/
lemma lintegral_smallCount_le (n d : ℕ) {L : ℕ} (j : Fin L) (δ : ℝ) :
    ∫⁻ ω : Draw n d L, ENNReal.ofReal |smallCount δ (ω.a j) / (n : ℝ)| ∂drawLaw n d L
      ≤ ENNReal.ofReal ((d : ℝ) / n) * ENNReal.ofReal (2 * δ) := by
  have hset : MeasurableSet {t : ℝ | |t| ≤ δ} := measurableSet_le measurable_norm measurable_const
  have hg : Measurable fun t : ℝ => if |t| ≤ δ then (1 : ℝ) else 0 :=
    Measurable.ite hset measurable_const measurable_const
  have hi : ∀ i, MeasurePreserving (fun ω : Draw n d L => ω.a j i) (drawLaw n d L)
      (gaussianReal 0 1) := fun i =>
    ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp
      (measurePreserving_eval (fun _ : Fin L => gaussVec d 1) j)).comp
      (measurePreserving_fst.comp measurePreserving_fst)
  have hone : ∀ i, ∫⁻ ω : Draw n d L, ENNReal.ofReal (if |ω.a j i| ≤ δ then (1 : ℝ) else 0)
      ∂drawLaw n d L ≤ ENNReal.ofReal (2 * δ) := fun i => by
    have h1 := (hi i).lintegral_comp hg.ennreal_ofReal
    refine h1.trans_le ?_
    have h2 : (fun t : ℝ => ENNReal.ofReal (if |t| ≤ δ then (1 : ℝ) else 0))
        = Set.indicator {t | |t| ≤ δ} 1 := by
      funext t
      by_cases ht : |t| ≤ δ <;> simp [Set.indicator, ht]
    rw [h2, lintegral_indicator_one hset]
    exact gaussian_small_ball δ
  exact lintegral_mean_le (drawLaw n d L)
    (f := fun i ω => if |Draw.a ω j i| ≤ δ then (1 : ℝ) else 0)
    (fun i => hg.comp (hi i).measurable) (fun i ω => by split_ifs <;> norm_num) hone n

variable {d : ℕ → ℕ} {L : ℕ} {ρ : ℝ}

/-- **Lemma B.3**, first term of (52), with the threshold `n^{-1/4}`: the fraction of preactivations
below the threshold vanishes. -/
lemma few_small (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) (j : Fin L) :
    Vn (whp (lawSeq d L)) fun s => smallCount (√√(s.1 : ℝ))⁻¹ (s.2.a j) / s.1 := by
  have hδ : Tendsto (fun n : ℕ => (√√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((d n : ℝ) / n)
      * ENNReal.ofReal (2 * (√√(n : ℝ))⁻¹)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (hd.mul (hδ.const_mul 2))
    rw [mul_zero, mul_zero, ENNReal.ofReal_zero] at h1
    refine h1.congr fun n => ?_
    rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hm : ∀ n, Measurable fun ω : Draw n (d n) L =>
      smallCount (√√(n : ℝ))⁻¹ (ω.a j) / (n : ℝ) := fun n =>
    (measurable_smallCount ((measurable_pi_apply j).comp Draw.measurable_a) _).div_const (n : ℝ)
  have hbound : Tendsto (fun n : ℕ => ∫⁻ ω : Draw n (d n) L,
      ENNReal.ofReal |smallCount (√√(n : ℝ))⁻¹ (ω.a j) / (n : ℝ)| ∂lawSeq d L n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => lintegral_smallCount_le n (d n) j _
  exact vn_of_lintegral (P := lawSeq d L)
    (X := fun s => smallCount (√√(s.1 : ℝ))⁻¹ (s.2.a j) / s.1) hm hbound

end gates

/-! ## The assumptions of the training analysis hold at initialization -/

section start

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

/-- The laws (4) along a sequence of widths. -/
noncomputable abbrev initSeq (d : ℕ → ℕ) (L n : ℕ) : Measure (Weights n (d n) L) :=
  initLaw n (d n) L

lemma fresh_initW1 (i : Fin L) : Fresh (m := d) (k := fun n => n) (initSeq d L)
    (fun s => s.2.1 i) (fun n => (n : ℝ≥0)⁻¹) (fun _ p => (update p.1.1 i p.2, p.1.2)) where
  pres n := resample_fst (resample_pi (fun _ => gaussMat (d n) n (n : ℝ≥0)⁻¹) i)
  get n ω G := by simp
  meas n := (measurable_pi_apply i).comp measurable_fst

lemma fresh_initW2 (i : Fin L) : Fresh (m := fun n => n) (k := d) (initSeq d L)
    (fun s => s.2.2.1 i) (fun n => (d n : ℝ≥0)⁻¹)
    (fun _ p => (p.1.1, (update p.1.2.1 i p.2, p.1.2.2))) where
  pres n := resample_snd (resample_fst (resample_pi (fun _ => gaussMat n (d n) (d n : ℝ≥0)⁻¹) i))
  get n ω G := by simp
  meas n := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

lemma mkNet_W1_succ {n d : ℕ} (x0 : Fin n → ℝ) (W : Weights n d L) {l : ℕ} (h : l < L) :
    (mkNet x0 W).W1 (l + 1) = W.1 ⟨l, h⟩ := by simp only [mkNet, h, dite_true]

lemma mkNet_W2_succ {n d : ℕ} (x0 : Fin n → ℝ) (W : Weights n d L) {l : ℕ} (h : l < L) :
    (mkNet x0 W).W2 (l + 1) = W.2.1 ⟨l, h⟩ := by simp only [mkNet, h, dite_true]

variable (hq : 0 < q0) (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
  {x0 : ∀ n, Fin n → ℝ}

include hq hρ hd

/-- Transfer of fourth moments from the draws to the weights. -/
lemma fourth_init (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0))
    {b : ∀ s : Σ n, Weights n (d n) L, Fin (d s.1) → ℝ}
    (hb : MeasV (m := d) b)
    {b' : ∀ s : Σ n, Draw n (d n) L, Fin (d s.1) → ℝ}
    (hlin : LinBdd (lawSeq d L) (setw (d := d)) b')
    (he : ∀ s : Σ n, Draw n (d n) L, (∀ l ≤ L, 0 < sigma (xs (x0 s.1) s.2.a s.2.B l)) →
      b ⟨s.1, s.2.weights (x0 s.1)⟩ = b' s) :
    Bd (whp (initSeq d L)) fun s => (∑ i, b s i ^ 4) / s.1 := by
  obtain ⟨κ, hκ, -⟩ := shape_bounds hρ hd
  have hm : ∀ n, Measurable fun W : Weights n (d n) L =>
      (∑ i, (b ⟨n, W⟩ : Fin (d n) → ℝ) i ^ 4) / (n : ℝ) := fun n => by
    have h : ∀ i, Measurable fun W : Weights n (d n) L => (b ⟨n, W⟩ : Fin (d n) → ℝ) i ^ 4 :=
      fun i => ((measurable_pi_apply i).comp (hb n)).pow_const 4
    exact (Finset.measurable_sum univ fun i _ => h i).div_const (n : ℝ)
  refine Tight.bd (Tight.of_map (eventually_weights d L x0) hm
    (Tight.congr' (LinBdd.fourth fresh_readout hlin hκ) ?_))
  filter_upwards [sigma_pos_whp (L := L) hq hρ hd h1 h2] with s hs
  rw [he s hs]

/-- The width limit of the initial response, in terms of the norm. -/
lemma nrm_z_limit (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Weights n (d n) L =>
        nrm ((mkNet (x0 s.1) s.2).z L l) / √(s.1 : ℝ)) (whp (initSeq d L)) (𝓝 √(T q0 ρ l)) := by
  have h : Tendsto (fun s : Σ n, Weights n (d n) L =>
      ((mkNet (x0 s.1) s.2).z L l ⬝ᵥ (mkNet (x0 s.1) s.2).z L l) / s.1) (whp (initSeq d L))
      (𝓝 (T q0 ρ l)) := by
    refine tendsto_whp_of_map (eventually_weights d L x0)
      (fun n => (measurable_dot ((measNet_mkNet (x0 n)).z L l)
        ((measNet_mkNet (x0 n)).z L l)).div_const (n : ℝ)) ?_
    refine (exact_response hρ hd hq h1 h2 hl).congr' ?_
    filter_upwards [sigma_pos_whp (L := L) hq hρ hd h1 h2] with s hs
    rw [mkNet_z hs hl]
  exact ((Real.continuous_sqrt.tendsto _).comp h).congr fun s =>
    Real.sqrt_div (dot_self_nonneg _) _

omit hq hρ hd in
/-- The readout has bounded norm. -/
lemma readout_init (x0 : ∀ n, Fin n → ℝ) : Bd (whp (initSeq d L)) fun s => nrm (mkNet (x0 s.1) s.2).V := by
  obtain ⟨C, hC0, hC⟩ := rmsBdd_readout (fresh_readout (d := d) (L := L))
  have hm : ∀ n, MeasurableSet {W : Weights n (d n) L | |nrm W.2.2| ≤ C} := fun n => by
    have h : Measurable fun W : Weights n (d n) L => nrm W.2.2 :=
      (measurable_dot (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_snd)).sqrt
    exact measurableSet_le h.norm measurable_const
  refine Bd.of_le (C := C) (eventually_whp_of_map (eventually_weights d L x0)
    (p := fun s => |nrm s.2.2.2| ≤ C) hm ?_)
  filter_upwards [hC, eventually_whp_det (eventually_gt_atTop 0)] with s hs hn
  have hn' : (0 : ℝ) < √(s.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  change |nrm (√(((s.1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • s.2.w)| ≤ C
  rw [abs_of_nonneg (nrm_nonneg _), nrm_smul, abs_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_inv,
    Real.sqrt_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hn', mul_comm]
  exact hs

/-- Few initial preactivations are below the threshold `n^{-1/4}`. -/
lemma gates_init (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) {l : ℕ} (hl : l < L) :
    Vn (whp (initSeq d L)) fun s =>
      smallCount (√√(s.1 : ℝ))⁻¹ ((mkNet (x0 s.1) s.2).a (l + 1)) / s.1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨l, hl⟩ := ⟨_, rfl⟩
  have hm : ∀ n, Measurable fun W : Weights n (d n) L =>
      smallCount (√√(n : ℝ))⁻¹ ((mkNet (x0 n) W).a (l + 1)) / (n : ℝ) := fun n =>
    (measurable_smallCount ((measNet_mkNet (x0 n)).a _) _).div_const (n : ℝ)
  refine tendsto_whp_of_map (eventually_weights d L x0) (X := fun s =>
    smallCount (√√(s.1 : ℝ))⁻¹ ((mkNet (x0 s.1) s.2).a (l + 1)) / s.1) hm ?_
  refine Tendsto.congr' ?_ (few_small (ρ := ρ) hd j)
  filter_upwards [sigma_pos_whp (L := L) hq hρ hd h1 h2] with s hs
  rw [mkNet_a hs hl hj]

/-- **The Gaussian initialization satisfies every assumption of the training analysis.** -/
theorem start_init (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) :
    Start (n := fun s : Σ n, Weights n (d n) L => s.1) (d := fun s => d s.1)
      (whp (initSeq d L)) L fun s => mkNet (x0 s.1) s.2 := by
  have hmap := eventually_weights d L x0
  have hpos := sigma_pos_whp (L := L) hq hρ hd h1 h2
  obtain ⟨κ, b1, b2, b3, b4⟩ := shape_bounds hρ hd
  have hw : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrev : ∀ {l : ℕ} (hl : l < L), ∃ j : Fin L, j = Fin.rev ⟨l, hl⟩ := fun hl => ⟨_, rfl⟩
  refine ⟨tendsto_whp_det hw, eventually_whp_det (eventually_gt_atTop 0), fun l hl => ?_,
    fun l hl => ?_, fun l hl => ?_, ?_, fun l hl => ?_, ?_, fun l hl => ?_, fun l hl => ?_⟩
  · -- LayerNorm denominators
    refine ⟨√(q q0 l), Real.sqrt_pos.2 (q_pos hq l), tendsto_whp_of_map hmap
      (fun n => measurable_sigma ((measNet_mkNet (x0 n)).x l)) ?_⟩
    refine (sigma_limit hρ hd h1 h2 hl).congr' ?_
    filter_upwards [hpos] with s hs
    rw [mkNet_x hs hl]
  · -- first matrices
    obtain ⟨C, hC0, hC⟩ := (fresh_initW1 (d := d) ⟨l, hl⟩).opNorm b1 b2 b4
    refine Bd.of_le (C := C) ?_
    filter_upwards [hC] with s hs
    rw [abs_of_nonneg (opn_nonneg _), mkNet_W1_succ _ _ hl]
    exact opn_le hC0 hs
  · -- second matrices
    obtain ⟨C, hC0, hC⟩ := (fresh_initW2 (d := d) ⟨l, hl⟩).opNorm b2 b1 b3
    refine Bd.of_le (C := C) ?_
    filter_upwards [hC] with s hs
    rw [abs_of_nonneg (opn_nonneg _), mkNet_W2_succ _ _ hl]
    exact opn_le hC0 hs
  · -- readout
    exact readout_init x0
  · -- initial response
    exact .of_tendsto (nrm_z_limit hq hρ hd h1 h2 hl)
  · -- preactivations near the kink, with threshold `n^{-1/4}`
    refine ⟨fun s => (√√(s.1 : ℝ))⁻¹, ?_, ?_, fun l hl => gates_init hq hρ hd h1 h2 hl⟩
    · filter_upwards [eventually_whp_det (eventually_gt_atTop 0)] with s hn
      have : (0 : ℝ) < s.1 := by exact_mod_cast hn
      positivity
    · refine (tendsto_whp_det hw).congr fun s => ?_
      rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← div_eq_mul_inv, Real.div_sqrt]
  · -- `(W^{l,2})ᵀ Y^l`
    obtain ⟨j, hj⟩ := hrev hl
    refine fourth_init hq hρ hd h1 h2 (b := fun s => ((mkNet (x0 s.1) s.2).W2 (l + 1))ᵀ
        *ᵥ (mkNet (x0 s.1) s.2).Y L (l + 1))
      (fun n => measurable_transpose_mulVec ((measNet_mkNet (x0 n)).W2 _)
        ((measNet_mkNet (x0 n)).Y L _))
      ((op_BT hρ hd j).apply (linBdd_Ye hρ hd hq h1 h2 j.2.le)) fun s hs => ?_
    simp only
    rw [mkNet_Y hs hl hj, mkNet_W2 _ _ hl hj]
  · -- `k^l + W^{l,1} J^{l-1} z^{l-1}`
    obtain ⟨j, hj⟩ := hrev hl
    refine fourth_init hq hρ hd h1 h2 (b := fun s => (mkNet (x0 s.1) s.2).k L (l + 1)
        + (mkNet (x0 s.1) s.2).W1 (l + 1) *ᵥ J ((mkNet (x0 s.1) s.2).x l)
          ((mkNet (x0 s.1) s.2).z L l))
      (fun n => ((measNet_mkNet (x0 n)).k L _).add (measurable_mulVec ((measNet_mkNet (x0 n)).W1 _)
        (measurable_J ((measNet_mkNet (x0 n)).x l) ((measNet_mkNet (x0 n)).z L l))))
      (((op_K hρ hd j).apply (linBdd_Ye hρ hd hq h1 h2 j.2.le)).add ((op_A hρ hd j).apply
        ((op_J hρ hd hq h1 h2 hl.le).apply (linBdd_ze hρ hd hq h1 h2 hl.le)))) fun s hs => ?_
    simp only
    rw [mkNet_k hs hl hj, mkNet_x hs hl.le, mkNet_z hs hl.le, mkNet_W1 _ _ hl (hs l hl.le) hj,
      sepW_mulVec_J (hs l hl.le)]
    rfl

end start

end NeuronStat
