import NeuronStat.Conditioning

/-!
# Lemma 4.1(b): conditioning on the whole reduced backward pass

The reduced backward pass (26) visits the blocks from the top down. In block `l` it uses the second
matrix only through `(W^{l,2})ᵀ Ỹ^l` and the first only through `(W̄^{l,1})ᵀ b_l`. So all matrices
can be resampled at once, each on the complement of the vector it was multiplied by, without
changing the joint law or any backward vector.

Blocks are indexed here by `j = 0, …, L - 1` in the order in which the backward pass meets them:
`j` stands for block `l = L - j`. The scalar `c j` stands for `1 / √q_{l-1}`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped NNReal ENNReal

namespace NeuronStat

/-! ## Adaptive maps that preserve a product measure -/

section adaptive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Transform one coordinate by a measure-preserving map that depends only on the others. -/
theorem measurePreserving_update (i : ι) (r : (∀ j, X j) → X i → X i)
    (hm : Measurable fun w : (∀ j, X j) × X i => r w.1 w.2)
    (hind : ∀ ω x, r (update ω i x) = r ω) (hr : ∀ ω, MeasurePreserving (r ω) (μ i) (μ i)) :
    MeasurePreserving (fun ω => update ω i (r ω (ω i))) (Measure.pi μ) (Measure.pi μ) := by
  have hT : Measurable fun ω : ∀ j, X j => update ω i (r ω (ω i)) :=
    measurable_update'.comp
      (measurable_id.prodMk (hm.comp (measurable_id.prodMk (measurable_pi_apply i))))
  refine ⟨hT, Measure.ext fun s hs => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := (Measure.pi μ).nonempty_of_neZero
  set F : (∀ j, X j) → ℝ≥0∞ := s.indicator 1 with hF
  have hFm : Measurable F := measurable_one.indicator hs
  have hG : Measurable fun ω => F (update ω i (r ω (ω i))) := hFm.comp hT
  have key : ∫⁻ ω, F (update ω i (r ω (ω i))) ∂Measure.pi μ = ∫⁻ ω, F ω ∂Measure.pi μ := by
    rw [lintegral_eq_lmarginal_univ x₀, lintegral_eq_lmarginal_univ x₀,
      lmarginal_erase' _ hG (mem_univ i), lmarginal_erase' _ hFm (mem_univ i)]
    congr 2
    funext x
    have h1 : ∀ y, update (update x i y) i (r (update x i y) (update x i y i))
        = update x i (r x y) := fun y => by rw [hind, update_self, update_idem]
    simp only [h1]
    exact (hr x).lintegral_comp (hFm.comp (measurable_update x))
  rw [Measure.map_apply hT hs, ← lintegral_indicator_one hs, ← lintegral_indicator_one (hT hs)]
  exact key

/-- Transform all coordinates at once. Map `r j` does not look at coordinate `j`, and is not
affected when another coordinate is transformed. -/
theorem measurePreserving_adaptive (r : ∀ i, (∀ j, X j) → X i → X i)
    (hm : ∀ i, Measurable fun w : (∀ j, X j) × X i => r i w.1 w.2)
    (hind : ∀ i ω x, r i (update ω i x) = r i ω)
    (hinv : ∀ i j ω, r j (update ω i (r i ω (ω i))) = r j ω)
    (hr : ∀ i ω, MeasurePreserving (r i ω) (μ i) (μ i)) :
    MeasurePreserving (fun ω i => r i ω (ω i)) (Measure.pi μ) (Measure.pi μ) := by
  -- transform the coordinates in `s` only
  have main : ∀ s : Finset ι,
      MeasurePreserving (fun ω i => if i ∈ s then r i ω (ω i) else ω i)
        (Measure.pi μ) (Measure.pi μ)
      ∧ ∀ j ω, r j (fun i => if i ∈ s then r i ω (ω i) else ω i) = r j ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun j ω => by simp⟩
      have : (fun (ω : ∀ j, X j) i => if i ∈ (∅ : Finset ι) then r i ω (ω i) else ω i) = id := by
        funext ω i; simp
      rw [this]
      exact MeasurePreserving.id _
    | insert a s ha ih =>
      have hstep : ∀ ω : ∀ j, X j, (fun i => if i ∈ insert a s then r i ω (ω i) else ω i)
          = update (fun i => if i ∈ s then r i ω (ω i) else ω i) a
              (r a (fun i => if i ∈ s then r i ω (ω i) else ω i)
                ((fun i => if i ∈ s then r i ω (ω i) else ω i) a)) := by
        intro ω
        rw [ih.2 a ω]
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      constructor
      · have h := (measurePreserving_update μ a (r a) (hm a) (hind a) (hr a)).comp ih.1
        rw [show (fun (ω : ∀ j, X j) i => if i ∈ insert a s then r i ω (ω i) else ω i)
            = (fun ω => update ω a (r a ω (ω a))) ∘
              (fun ω i => if i ∈ s then r i ω (ω i) else ω i) from funext hstep]
        exact h
      · intro j ω
        rw [hstep, hinv, ih.2]
  simpa using (main univ).1

/-- Transform the first component of a product by a map that depends on the second. -/
lemma measurePreserving_skew_left {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μa : Measure α} {μc : Measure γ} [SFinite μa] [SFinite μc] {g : γ → α → α}
    (hg : Measurable fun p : α × γ => g p.2 p.1) (h : ∀ x, MeasurePreserving (g x) μa μa) :
    MeasurePreserving (fun p : α × γ => (g p.2 p.1, p.2)) (μa.prod μc) (μa.prod μc) := by
  have h1 := (MeasurePreserving.id μc).skew_product (μc := μa) (μd := μa) (g := g)
    (hg.comp measurable_swap) (Filter.Eventually.of_forall fun x => (h x).map_eq)
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

/-- Transform the second component of a product by a map that depends on the first. -/
lemma measurePreserving_skew_right {α γ δ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace δ] {μa : Measure α} {μc : Measure γ} {μd : Measure δ} [SFinite μa] [SFinite μc]
    {g : α → γ → δ} (hg : Measurable fun p : α × γ => g p.1 p.2)
    (h : ∀ x, MeasurePreserving (g x) μc μd) :
    MeasurePreserving (fun p : α × γ => (p.1, g p.1 p.2)) (μa.prod μc) (μa.prod μd) :=
  (MeasurePreserving.id μa).skew_product hg (Filter.Eventually.of_forall fun x => (h x).map_eq)

end adaptive

/-! ## Measurability helpers -/

section meas

variable {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}

lemma measurable_entry {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : Measurable M) (i : Fin m)
    (j : Fin k) : Measurable fun ω => M ω i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)

lemma measurable_transpose_mulVec {M : Ω → Matrix (Fin m) (Fin k) ℝ} {x : Ω → Fin m → ℝ}
    (hM : Measurable M) (hx : Measurable x) : Measurable fun ω => (M ω)ᵀ *ᵥ x ω := by
  refine Measurable.of_eval fun j => ?_
  simp only [mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_entry hM i j).mul ((measurable_pi_apply i).comp hx)

lemma measurable_gate {a b : Ω → Fin k → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω => gate (a ω) (b ω) := by
  refine Measurable.of_eval fun i => ?_
  simp only [gate]
  exact Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply i).comp ha))
    ((measurable_pi_apply i).comp hb) measurable_const

lemma measurable_rot_proj {y : Ω → Fin m → ℝ}
    {w : Ω → Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ} (hy : Measurable y)
    (hw : Measurable w) : Measurable fun ω => rot (proj (y ω)) (w ω) := by
  have hP : ∀ i l, Measurable fun ω => proj (y ω) i l := fun i l =>
    (measurable_proj_apply i l).comp hy
  have hQ : ∀ i l, Measurable fun ω => (1 - proj (y ω)) i l := fun i l => by
    simp only [Matrix.sub_apply]
    exact (hP i l).const_sub _
  have hmul : ∀ {R : Ω → Matrix (Fin m) (Fin m) ℝ} {B : Ω → Matrix (Fin m) (Fin k) ℝ},
      (∀ i l, Measurable fun ω => R ω i l) → Measurable B →
      ∀ i j, Measurable fun ω => (R ω * B ω) i j := by
    intro R B hR hB i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (hR i l).mul (measurable_entry hB l j)
  have h1 := measurable_fst.comp hw
  have h2 := measurable_snd.comp hw
  refine Measurable.prodMk ?_ ?_ <;>
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  · exact (hmul hP h1 i j).add (hmul hQ h2 i j)
  · exact (hmul hQ h1 i j).add (hmul hP h2 i j)

end meas

/-! ## The reduced backward pass (26) -/

section backward

variable {n d L : ℕ} (c : ℕ → ℝ)

/-- `Ỹ`, after `j` blocks of the reduced backward pass. The arguments are the preactivations `a`
that set the gates, the top vector `y₀ = w / √q_L`, and the two families of matrices. -/
noncomputable def Yred (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (A : Fin L → Matrix (Fin d) (Fin n) ℝ) :
    ℕ → Fin n → ℝ
  | 0 => y₀
  | j + 1 => if hj : j < L then
      Yred a y₀ B A j
        + c j • ((A ⟨j, hj⟩)ᵀ *ᵥ gate (a ⟨j, hj⟩) ((B ⟨j, hj⟩)ᵀ *ᵥ Yred a y₀ B A j))
    else Yred a y₀ B A j

/-- `b_l = E^l (W^{l,2})ᵀ Ỹ^l`. -/
noncomputable def bred (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (A : Fin L → Matrix (Fin d) (Fin n) ℝ) (j : Fin L) :
    Fin d → ℝ :=
  gate (a j) ((B j)ᵀ *ᵥ Yred c a y₀ B A j)

variable {c} {a : Fin L → Fin d → ℝ} {y₀ : Fin n → ℝ}
  {B B' : Fin L → Matrix (Fin n) (Fin d) ℝ} {A A' : Fin L → Matrix (Fin d) (Fin n) ℝ}

/-- `Ỹ` after `j` blocks sees the matrices of those blocks only through the two products. -/
lemma Yred_congr {j : ℕ}
    (hB : ∀ i : Fin L, i.1 < j →
      (B' i)ᵀ *ᵥ Yred c a y₀ B A i = (B i)ᵀ *ᵥ Yred c a y₀ B A i)
    (hA : ∀ i : Fin L, i.1 < j →
      (A' i)ᵀ *ᵥ bred c a y₀ B A i = (A i)ᵀ *ᵥ bred c a y₀ B A i) :
    Yred c a y₀ B' A' j = Yred c a y₀ B A j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (fun i hi => hB i (by omega)) (fun i hi => hA i (by omega))
    simp only [Yred]
    split_ifs with hj
    · rw [ih', hB ⟨j, hj⟩ (Nat.lt_succ_self j)]
      have := hA ⟨j, hj⟩ (Nat.lt_succ_self j)
      simp only [bred] at this
      rw [this]
    · exact ih'

lemma bred_congr {j : Fin L}
    (hB : ∀ i : Fin L, i.1 ≤ j.1 →
      (B' i)ᵀ *ᵥ Yred c a y₀ B A i = (B i)ᵀ *ᵥ Yred c a y₀ B A i)
    (hA : ∀ i : Fin L, i.1 < j.1 →
      (A' i)ᵀ *ᵥ bred c a y₀ B A i = (A i)ᵀ *ᵥ bred c a y₀ B A i) :
    bred c a y₀ B' A' j = bred c a y₀ B A j := by
  rw [bred, Yred_congr (fun i hi => hB i hi.le) hA, hB j le_rfl, ← bred]

/-! ## Resampling every block -/

/-- All second matrices, resampled as in (30). -/
noncomputable def Bhat (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (A : Fin L → Matrix (Fin d) (Fin n) ℝ)
    (GB : Fin L → Matrix (Fin n) (Fin d) ℝ) : Fin L → Matrix (Fin n) (Fin d) ℝ :=
  fun j => resample (Yred c a y₀ B A j) (B j) (GB j)

/-- All first matrices, resampled as in (30). -/
noncomputable def Ahat (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (A : Fin L → Matrix (Fin d) (Fin n) ℝ)
    (GA : Fin L → Matrix (Fin d) (Fin n) ℝ) : Fin L → Matrix (Fin d) (Fin n) ℝ :=
  fun j => resample (bred c a y₀ B A j) (A j) (GA j)

/-- Resampling leaves every `Ỹ^l` unchanged. -/
theorem Yred_hat (GB : Fin L → Matrix (Fin n) (Fin d) ℝ) (GA : Fin L → Matrix (Fin d) (Fin n) ℝ)
    (j : ℕ) : Yred c a y₀ (Bhat c a y₀ B A GB) (Ahat c a y₀ B A GA) j = Yred c a y₀ B A j :=
  Yred_congr (fun _ _ => resample_transpose_mulVec _ _ _)
    (fun _ _ => resample_transpose_mulVec _ _ _)

/-- Resampling leaves every `b_l` unchanged. -/
theorem bred_hat (GB : Fin L → Matrix (Fin n) (Fin d) ℝ) (GA : Fin L → Matrix (Fin d) (Fin n) ℝ)
    (j : Fin L) : bred c a y₀ (Bhat c a y₀ B A GB) (Ahat c a y₀ B A GA) j = bred c a y₀ B A j :=
  bred_congr (fun _ _ => resample_transpose_mulVec _ _ _)
    (fun _ _ => resample_transpose_mulVec _ _ _)

/-- Resampling leaves every `v_l = (W̄^{l,1})ᵀ b_l` unchanged. -/
theorem vred_hat (GB : Fin L → Matrix (Fin n) (Fin d) ℝ) (GA : Fin L → Matrix (Fin d) (Fin n) ℝ)
    (j : Fin L) : (Ahat c a y₀ B A GA j)ᵀ *ᵥ bred c a y₀ (Bhat c a y₀ B A GB) (Ahat c a y₀ B A GA) j
      = (A j)ᵀ *ᵥ bred c a y₀ B A j := by
  rw [bred_hat]; exact resample_transpose_mulVec _ _ _

section measurable

variable {Ω : Type*} [MeasurableSpace Ω] {fa : Ω → Fin L → Fin d → ℝ} {fy : Ω → Fin n → ℝ}
  {fB : Ω → Fin L → Matrix (Fin n) (Fin d) ℝ} {fA : Ω → Fin L → Matrix (Fin d) (Fin n) ℝ}

lemma measurable_Yred (ha : Measurable fa) (hy : Measurable fy) (hB : Measurable fB)
    (hA : Measurable fA) (j : ℕ) :
    Measurable fun ω => Yred c (fa ω) (fy ω) (fB ω) (fA ω) j := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    simp only [Yred]
    split_ifs with hj
    · exact ih.add ((measurable_transpose_mulVec ((measurable_pi_apply _).comp hA)
        (measurable_gate ((measurable_pi_apply _).comp ha)
          (measurable_transpose_mulVec ((measurable_pi_apply _).comp hB) ih))).const_smul (c j))
    · exact ih

lemma measurable_bred (ha : Measurable fa) (hy : Measurable fy) (hB : Measurable fB)
    (hA : Measurable fA) (j : Fin L) :
    Measurable fun ω => bred c (fa ω) (fy ω) (fB ω) (fA ω) j :=
  measurable_gate ((measurable_pi_apply _).comp ha)
    (measurable_transpose_mulVec ((measurable_pi_apply _).comp hB)
      (measurable_Yred ha hy hB hA j))

end measurable

/-- First phase: for fixed first matrices, rotate every pair `(B_j, G_j)`. -/
lemma measurePreserving_phaseB (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (A : Fin L → Matrix (Fin d) (Fin n) ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun (w : Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) (j : Fin L) =>
        rot (proj (Yred c a y₀ (fun i => (w i).1) A j)) (w j))
      (Measure.pi fun _ => (gaussMat n d v).prod (gaussMat n d v))
      (Measure.pi fun _ => (gaussMat n d v).prod (gaussMat n d v)) := by
  refine measurePreserving_adaptive
    (X := fun _ : Fin L => Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) _
    (fun j w => rot (proj (Yred c a y₀ (fun i => (w i).1) A j))) ?_ ?_ ?_ ?_
  · intro j
    refine measurable_rot_proj (measurable_Yred measurable_const measurable_const ?_
      measurable_const j) measurable_snd
    exact Measurable.of_eval fun i =>
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  · intro j w x
    congr 2
    refine Yred_congr (fun i hi => ?_) (fun _ _ => rfl)
    rw [update_of_ne (Fin.ne_of_val_ne hi.ne)]
  · intro i j w
    congr 2
    refine Yred_congr (fun l _ => ?_) (fun _ _ => rfl)
    by_cases hl : l = i
    · subst hl
      rw [update_self, ← resample_eq_rot]
      exact resample_transpose_mulVec _ _ _
    · rw [update_of_ne hl]
  · exact fun j w => measurePreserving_rot (proj_transpose _) (proj_mul_self _) v

/-- Second phase: for fixed second matrices, rotate every pair `(A_j, G_j)`. -/
lemma measurePreserving_phaseA (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun (w : Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) (j : Fin L) =>
        rot (proj (bred c a y₀ B (fun i => (w i).1) j)) (w j))
      (Measure.pi fun _ => (gaussMat d n v).prod (gaussMat d n v))
      (Measure.pi fun _ => (gaussMat d n v).prod (gaussMat d n v)) := by
  refine measurePreserving_adaptive
    (X := fun _ : Fin L => Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) _
    (fun j w => rot (proj (bred c a y₀ B (fun i => (w i).1) j))) ?_ ?_ ?_ ?_
  · intro j
    refine measurable_rot_proj (measurable_bred measurable_const measurable_const
      measurable_const ?_ j) measurable_snd
    exact Measurable.of_eval fun i =>
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  · intro j w x
    congr 2
    refine bred_congr (fun _ _ => rfl) (fun i hi => ?_)
    rw [update_of_ne (Fin.ne_of_val_ne hi.ne)]
  · intro i j w
    congr 2
    refine bred_congr (fun _ _ => rfl) (fun l _ => ?_)
    by_cases hl : l = i
    · subst hl
      rw [update_self, ← resample_eq_rot]
      exact resample_transpose_mulVec _ _ _
    · rw [update_of_ne hl]
  · exact fun j w => measurePreserving_rot (proj_transpose _) (proj_mul_self _) v

end backward

/-! ## Lemma 4.1(b) -/

section main

variable {n d L : ℕ} {H : Type*} [MeasurableSpace H]

/-- The law of the weights of `L` blocks, each with an independent copy for the residuals. -/
noncomputable def pairLaw (n d L : ℕ) (vB vA : ℝ≥0) :
    Measure ((Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
      × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)) :=
  (Measure.pi fun _ => (gaussMat n d vB).prod (gaussMat n d vB)).prod
    (Measure.pi fun _ => (gaussMat d n vA).prod (gaussMat d n vA))

/-- The law of the weights of `L` blocks. -/
noncomputable def weightLaw (n d L : ℕ) (vB vA : ℝ≥0) :
    Measure ((Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin n) ℝ)) :=
  (Measure.pi fun _ => gaussMat n d vB).prod (Measure.pi fun _ => gaussMat d n vA)

instance (vB vA : ℝ≥0) : IsProbabilityMeasure (pairLaw n d L vB vA) := by
  unfold pairLaw; infer_instance

instance (vB vA : ℝ≥0) : IsProbabilityMeasure (weightLaw n d L vB vA) := by
  unfold weightLaw; infer_instance

/-- Forgetting the residual copies gives the law of the weights. -/
lemma measurePreserving_forget (vB vA : ℝ≥0) :
    MeasurePreserving (fun w : (Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
        × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) =>
          ((fun j => (w.1 j).1, fun j => (w.2 j).1) :
            (Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin n) ℝ)))
      (pairLaw n d L vB vA) (weightLaw n d L vB vA) :=
  (measurePreserving_pi _ _ fun _ => measurePreserving_fst).prod
    (measurePreserving_pi _ _ fun _ => measurePreserving_fst)

/-- For a fixed history, resampling all blocks preserves the law of the weights. -/
lemma measurePreserving_hat (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (y₀ : Fin n → ℝ) (vB vA : ℝ≥0) :
    MeasurePreserving (fun w : (Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
        × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) =>
          ((Bhat c a y₀ (fun j => (w.1 j).1) (fun j => (w.2 j).1) (fun j => (w.1 j).2),
            Ahat c a y₀ (fun j => (w.1 j).1) (fun j => (w.2 j).1) (fun j => (w.2 j).2)) :
            (Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin n) ℝ)))
      (pairLaw n d L vB vA) (weightLaw n d L vB vA) := by
  have hfst : ∀ {E : Type} [MeasurableSpace E], Measurable fun w : Fin L → E × E =>
      fun j => (w j).1 := fun {E} _ => Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  -- first phase, as a map of the product space
  have hB : MeasurePreserving
      (fun w : (Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
        × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) =>
        ((fun j : Fin L => rot (proj (Yred c a y₀ (fun i => (w.1 i).1) (fun i => (w.2 i).1) j)) (w.1 j)),
          w.2)) (pairLaw n d L vB vA) (pairLaw n d L vB vA) := by
    unfold pairLaw
    refine measurePreserving_skew_left
      (g := fun (wA : Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)
          (wB : Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) (j : Fin L) =>
        rot (proj (Yred c a y₀ (fun i => (wB i).1) (fun i => (wA i).1) j)) (wB j))
      ?_ (fun wA => measurePreserving_phaseB c a y₀ _ vB)
    refine Measurable.of_eval fun j => ?_
    exact measurable_rot_proj (measurable_Yred measurable_const measurable_const
      (hfst.comp measurable_fst) (hfst.comp measurable_snd) j)
      ((measurable_pi_apply j).comp measurable_fst)
  -- second phase
  have hA : MeasurePreserving
      (fun w : (Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
        × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) =>
        (w.1, fun j =>
          rot (proj (bred c a y₀ (fun i => (w.1 i).1) (fun i => (w.2 i).1) j)) (w.2 j)))
      (pairLaw n d L vB vA) (pairLaw n d L vB vA) := by
    unfold pairLaw
    refine measurePreserving_skew_right
      (g := fun (wB : Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
          (wA : Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) (j : Fin L) =>
        rot (proj (bred c a y₀ (fun i => (wB i).1) (fun i => (wA i).1) j)) (wA j))
      ?_ (fun wB => measurePreserving_phaseA c a y₀ _ vA)
    refine Measurable.of_eval fun j => ?_
    exact measurable_rot_proj (measurable_bred measurable_const measurable_const
      (hfst.comp measurable_fst) (hfst.comp measurable_snd) j)
      ((measurable_pi_apply j).comp measurable_snd)
  have h := (measurePreserving_forget vB vA).comp (hA.comp hB)
  convert h using 1
  funext w
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact resample_eq_rot _ _ _
  · simp only [Ahat, Function.comp_apply, resample_eq_rot]
    congr 3
    refine (bred_congr (fun i _ => ?_) (fun _ _ => rfl)).symm
    rw [← resample_eq_rot]
    exact resample_transpose_mulVec _ _ _

/-- **Lemma 4.1(b)**. Let the history `h` carry the preactivations `a` and the top vector `y₀`, and
let the weights and the residual matrices be independent of it and of each other. Then the history
together with the weights has the same joint law as the history together with the weights resampled
as in (30). By `Yred_hat`, `bred_hat` and `vred_hat`, the resampled weights produce exactly the same
backward vectors `Ỹ^l, b_l, v_l`. So given the backward pass, the residual matrices are fresh. -/
theorem backward_conditioning (ν : Measure H) [SFinite ν] (c : ℕ → ℝ)
    {a : H → Fin L → Fin d → ℝ} {y₀ : H → Fin n → ℝ} (ha : Measurable a) (hy : Measurable y₀)
    (vB vA : ℝ≥0) :
    MeasurePreserving
      (fun w : H × ((Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
          × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)) =>
        (w.1,
          Bhat c (a w.1) (y₀ w.1) (fun j => (w.2.1 j).1) (fun j => (w.2.2 j).1)
            (fun j => (w.2.1 j).2),
          Ahat c (a w.1) (y₀ w.1) (fun j => (w.2.1 j).1) (fun j => (w.2.2 j).1)
            (fun j => (w.2.2 j).2)))
      (ν.prod (pairLaw n d L vB vA)) (ν.prod (weightLaw n d L vB vA)) := by
  have hfst : ∀ {E : Type} [MeasurableSpace E], Measurable fun w : Fin L → E × E =>
      fun j => (w j).1 := fun {E} _ => Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  refine measurePreserving_skew_right
    (g := fun h (w : (Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
        × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)) =>
      (Bhat c (a h) (y₀ h) (fun j => (w.1 j).1) (fun j => (w.2 j).1) (fun j => (w.1 j).2),
        Ahat c (a h) (y₀ h) (fun j => (w.1 j).1) (fun j => (w.2 j).1) (fun j => (w.2 j).2)))
    ?_ (fun h => measurePreserving_hat c (a h) (y₀ h) vB vA)
  have m1 : Measurable fun w : H × ((Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
      × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)) => w.2.1 :=
    measurable_fst.comp measurable_snd
  have m2 : Measurable fun w : H × ((Fin L → Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ)
      × (Fin L → Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ)) => w.2.2 :=
    measurable_snd.comp measurable_snd
  refine Measurable.prodMk ?_ ?_ <;> refine Measurable.of_eval fun j => ?_
  · simp only [Bhat, resample_eq_rot]
    exact measurable_fst.comp (measurable_rot_proj
      (measurable_Yred (ha.comp measurable_fst) (hy.comp measurable_fst) (hfst.comp m1)
        (hfst.comp m2) j) ((measurable_pi_apply j).comp m1))
  · simp only [Ahat, resample_eq_rot]
    exact measurable_fst.comp (measurable_rot_proj
      (measurable_bred (ha.comp measurable_fst) (hy.comp measurable_fst) (hfst.comp m1)
        (hfst.comp m2) j) ((measurable_pi_apply j).comp m2))

end main

end NeuronStat
