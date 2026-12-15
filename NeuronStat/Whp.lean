import Mathlib

/-!
# Convergence in probability along a sequence of probability spaces

`Ω n` is the space on which the network of width `n` lives, and `P n` is its law. The events whose
probability tends to one form a filter `whp P` on the disjoint union of the spaces `Ω n`.
Convergence in probability to a constant is ordinary convergence along this filter
(`tendsto_whp_iff`), so sums, products and continuous images of limits need no extra work.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NeuronStat

variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]

/-- The filter of events whose probability tends to one. -/
def whp (P : ∀ n, Measure (Ω n)) : Filter (Σ n, Ω n) where
  sets := {S | Tendsto (fun n => P n {ω | (⟨n, ω⟩ : Σ n, Ω n) ∉ S}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := fun {S T} hS hST =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le)
      (fun n => measure_mono fun ω hω h => hω (hST h))
  inter_sets := fun {S T} hS hT => by
    have h := Tendsto.add hS hT
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun n => (measure_mono ?_).trans (measure_union_le _ _))
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    exact hω ⟨hc.1, hc.2⟩

variable {P : ∀ n, Measure (Ω n)} {Q : ∀ n, Measure (Ω' n)}

/-- An event holds along `whp P` iff the probability that it fails tends to zero. -/
lemma eventually_whp {p : (Σ n, Ω n) → Prop} :
    (∀ᶠ s in whp P, p s) ↔ Tendsto (fun n => P n {ω | ¬ p ⟨n, ω⟩}) atTop (𝓝 0) := Iff.rfl

/-- Convergence along `whp P` is convergence in probability. -/
theorem tendsto_whp_iff {X : (Σ n, Ω n) → ℝ} {c : ℝ} :
    Tendsto X (whp P) (𝓝 c)
      ↔ ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P n {ω | δ ≤ |X ⟨n, ω⟩ - c|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun δ _ => ?_
  rw [eventually_whp]
  simp only [Real.dist_eq, not_lt]

/-- The width tends to infinity along `whp P`, so deterministic limits are limits in probability. -/
lemma tendsto_fst_whp : Tendsto (fun s : Σ n, Ω n => s.1) (whp P) atTop := by
  intro S hS
  change Tendsto (fun n => P n {ω | ¬ (n ∈ S)}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hS] with n hn
  simp [hn]

/-- A deterministic limit. -/
lemma tendsto_whp_det {α : Type*} {f : ℕ → α} {l : Filter α} (h : Tendsto f atTop l) :
    Tendsto (fun s : Σ n, Ω n => f s.1) (whp P) l := h.comp tendsto_fst_whp

lemma eventually_whp_det {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ s : Σ n, Ω n in whp P, p s.1 := tendsto_fst_whp.eventually h

/-! ## Changing the probability space -/

section map

variable {φ : ∀ n, Ω n → Ω' n}

/-- Statements on the target of measure-preserving maps can be pulled back. -/
lemma tendsto_map_whp (h : ∀ n, MeasurePreserving (φ n) (P n) (Q n)) :
    Tendsto (fun s : Σ n, Ω n => (⟨s.1, φ s.1 s.2⟩ : Σ n, Ω' n)) (whp P) (whp Q) := by
  intro S hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le)
    (fun n => ?_)
  change P n (φ n ⁻¹' {ω | (⟨n, ω⟩ : Σ n, Ω' n) ∉ S}) ≤ _
  exact (Measure.le_map_apply (h n).measurable.aemeasurable _).trans_eq (by rw [(h n).map_eq])

/-- Measurable events can be pushed forward. -/
lemma eventually_whp_of_map (h : ∀ᶠ n in atTop, MeasurePreserving (φ n) (P n) (Q n))
    {p : (Σ n, Ω' n) → Prop} (hp : ∀ n, MeasurableSet {ω | p ⟨n, ω⟩})
    (H : ∀ᶠ s : Σ n, Ω n in whp P, p ⟨s.1, φ s.1 s.2⟩) : ∀ᶠ s in whp Q, p s := by
  rw [eventually_whp] at H ⊢
  refine H.congr' ?_
  filter_upwards [h] with n hn
  exact hn.measure_preimage (hp n).compl.nullMeasurableSet

/-- Limits of measurable quantities can be pushed forward. -/
lemma tendsto_whp_of_map (h : ∀ᶠ n in atTop, MeasurePreserving (φ n) (P n) (Q n))
    {X : (Σ n, Ω' n) → ℝ} {c : ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (H : Tendsto (fun s : Σ n, Ω n => X ⟨s.1, φ s.1 s.2⟩) (whp P) (𝓝 c)) :
    Tendsto X (whp Q) (𝓝 c) := by
  rw [Metric.tendsto_nhds] at H ⊢
  exact fun ε hε => eventually_whp_of_map h
    (fun n => measurableSet_lt ((hX n).dist measurable_const) measurable_const) (H ε hε)

end map

/-! ## Lemma 3.1 -/

/-- **Lemma 3.1 (conditional variance).** `S n (ω, g)` is the outcome `ω` with one of its independent
ingredients replaced by the fresh value `g`. If the second moment of `X` over the fresh value alone
tends to zero in probability, then `X → 0` in probability. -/
theorem tendsto_zero_of_resample' [∀ n, IsProbabilityMeasure (P n)]
    {G : ℕ → Type*} [∀ n, MeasurableSpace (G n)] {γ : ∀ n, Measure (G n)}
    [∀ n, IsProbabilityMeasure (γ n)] {S : ∀ n, Ω n × G n → Ω n}
    (hS : ∀ n, MeasurePreserving (S n) ((P n).prod (γ n)) (P n))
    {X : (Σ n, Ω n) → ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ s in whp P,
      ∫⁻ g, ENNReal.ofReal (X ⟨s.1, S s.1 (s.2, g)⟩ ^ 2) ∂γ s.1 ≤ ENNReal.ofReal r) :
    Tendsto X (whp P) (𝓝 0) := by
  rw [tendsto_whp_iff]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hε.ne')
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  have h' := (ENNReal.tendsto_nhds_zero.1 (eventually_whp.1 (h (r * δ ^ 2) (by positivity))))
    (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [h'] with n hn
  -- split according to the size of the conditional second moment
  set B : Set (Ω n) := {ω | ¬ ∫⁻ g, ENNReal.ofReal (X ⟨n, S n (ω, g)⟩ ^ 2) ∂γ n
    ≤ ENNReal.ofReal (r * δ ^ 2)} with hB
  have hE : MeasurableSet {ω | δ ≤ |X ⟨n, ω⟩ - 0|} :=
    measurableSet_le measurable_const ((hX n).sub_const 0).norm
  have key : P n {ω | δ ≤ |X ⟨n, ω⟩ - 0|} ≤ P n B + ENNReal.ofReal r := by
    rw [← (hS n).measure_preimage hE.nullMeasurableSet,
      Measure.prod_apply ((hS n).measurable hE)]
    calc ∫⁻ ω, γ n (Prod.mk ω ⁻¹' (S n ⁻¹' {ω | δ ≤ |X ⟨n, ω⟩ - 0|})) ∂P n
        ≤ ∫⁻ ω, ((toMeasurable (P n) B).indicator 1 ω + ENNReal.ofReal r) ∂P n := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ toMeasurable (P n) B
          · simp only [indicator_of_mem hω, Pi.one_apply]
            exact prob_le_one.trans le_self_add
          · have hω' : ω ∉ B := fun h => hω (subset_toMeasurable _ _ h)
            simp only [hB, mem_ofPred_eq, not_not] at hω'
            have hm : Measurable fun g => ENNReal.ofReal (X ⟨n, S n (ω, g)⟩ ^ 2) :=
              (((hX n).comp ((hS n).measurable.comp measurable_prodMk_left)).pow_const 2).ennreal_ofReal
            have hδ2 : 0 < δ ^ 2 := by positivity
            have hmk := meas_ge_le_lintegral_div (μ := γ n) hm.aemeasurable
              (ENNReal.ofReal_pos.2 hδ2).ne' ENNReal.ofReal_ne_top
            simp only [indicator_of_notMem hω, zero_add]
            refine (measure_mono ?_).trans (hmk.trans ?_)
            · intro g hg
              simp only [mem_preimage, mem_ofPred_eq, sub_zero] at hg ⊢
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs (X _)]
              gcongr
            · refine ENNReal.div_le_of_le_mul (hω'.trans ?_)
              rw [← ENNReal.ofReal_mul hr.le]
      _ = P n B + ENNReal.ofReal r := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
          simp
  calc P n {ω | δ ≤ |X ⟨n, ω⟩ - 0|} ≤ P n B + ENNReal.ofReal r := key
    _ ≤ ε / 2 + ε / 2 := add_le_add hn hrε.le
    _ = ε := ENNReal.add_halves ε

/-- Lemma 3.1 with an explicit conditional variance `V → 0`. -/
theorem tendsto_zero_of_resample [∀ n, IsProbabilityMeasure (P n)]
    {G : ℕ → Type*} [∀ n, MeasurableSpace (G n)] {γ : ∀ n, Measure (G n)}
    [∀ n, IsProbabilityMeasure (γ n)] {S : ∀ n, Ω n × G n → Ω n}
    (hS : ∀ n, MeasurePreserving (S n) ((P n).prod (γ n)) (P n))
    {X V : (Σ n, Ω n) → ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (hV : ∀ n ω, ∫⁻ g, ENNReal.ofReal (X ⟨n, S n (ω, g)⟩ ^ 2) ∂γ n ≤ ENNReal.ofReal (V ⟨n, ω⟩))
    (h : Tendsto V (whp P) (𝓝 0)) : Tendsto X (whp P) (𝓝 0) := by
  refine tendsto_zero_of_resample' hS hX fun r hr => ?_
  filter_upwards [h.eventually (gt_mem_nhds hr)] with s hs
  exact (hV s.1 s.2).trans (ENNReal.ofReal_le_ofReal hs.le)

/-! ## Maps that replace one ingredient -/

section resample

variable {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace G]
  {μ : Measure α} {ν : Measure β} {γ : Measure G} [SFinite μ] [SFinite ν] [SFinite γ]

/-- Replace an ingredient of the first component. -/
lemma resample_fst {S : α × G → α} (hS : MeasurePreserving S (μ.prod γ) μ) :
    MeasurePreserving (fun w : (α × β) × G => (S (w.1.1, w.2), w.1.2))
      ((μ.prod ν).prod γ) (μ.prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν γ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := γ))
  have h3 := (measurePreserving_prodAssoc μ γ ν).symm MeasurableEquiv.prodAssoc
  have h4 := hS.prod (MeasurePreserving.id ν)
  exact h4.comp (h3.comp (h2.comp h1))

/-- Replace an ingredient of the second component. -/
lemma resample_snd {S : β × G → β} (hS : MeasurePreserving S (ν.prod γ) ν) :
    MeasurePreserving (fun w : (α × β) × G => (w.1.1, S (w.1.2, w.2)))
      ((μ.prod ν).prod γ) (μ.prod ν) :=
  ((MeasurePreserving.id μ).prod hS).comp (measurePreserving_prodAssoc μ ν γ)

/-- Replace the whole ingredient. -/
lemma resample_self {μ : Measure α} [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : α × α => w.2) (μ.prod μ) μ := measurePreserving_snd

/-- Replace one coordinate of a product measure. -/
lemma resample_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : MeasurePreserving (fun w : (∀ j, X j) × X i => Function.update w.1 i w.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have : (fun w : (∀ j, X j) × X i => Function.update w.1 i w.2) ⁻¹' (univ.pi s)
      = (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext w
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun i => μ i (s i)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end resample

end NeuronStat
