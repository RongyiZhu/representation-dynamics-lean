import NeuronStat.Accuracy

/-!
# Lemma 3.3: gate separation

A row of the first matrix that is kept because its preactivation is positive is no longer a centered
Gaussian. The lemma separates the preactivation from the rest of the row: the first matrices can be
built from independent draws `a^l` and `W̄^{l,1}` by (24). Here this says that the map from the draws
to the weights preserves the law (`measurePreserving_weights`). On the event that no LayerNorm
denominator vanishes, the network with these weights produces exactly the signals of
`Accuracy.lean`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

variable {n d L : ℕ}

/-! ## One block -/

/-- `a uᵀ / n + W̄ (I - u uᵀ / ‖u‖²)`, the right side of (24). -/
noncomputable def sepW (u : Fin n → ℝ) (a : Fin d → ℝ) (A : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := (n : ℝ)⁻¹ • vecMulVec a u + A * (1 - proj u)

lemma sepW_mulVec (u : Fin n → ℝ) (a : Fin d → ℝ) (A : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℝ) :
    sepW u a A *ᵥ v = ((u ⬝ᵥ v) / n) • a + A *ᵥ (v - proj u *ᵥ v) := by
  rw [sepW, add_mulVec, smul_mulVec, vecMulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  congr 1
  ext i
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

/-- `W^{l,1} u = a^l`. -/
lemma sepW_mulVec_self (hn : 0 < n) {u : Fin n → ℝ} (hu : u ⬝ᵥ u = n) (a : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) : sepW u a A *ᵥ u = a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sepW_mulVec, proj_mulVec_self, sub_self, mulVec_zero, add_zero, hu, div_self hn', one_smul]

/-- On vectors orthogonal to `u`, the first matrix acts as the fresh one. -/
lemma sepW_mulVec_of_orthogonal {u v : Fin n → ℝ} (h : u ⬝ᵥ v = 0) (a : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) : sepW u a A *ᵥ v = A *ᵥ v := by
  rw [sepW_mulVec, proj_mulVec, h]
  simp

lemma sepW_transpose_mulVec (u : Fin n → ℝ) (a : Fin d → ℝ) (A : Matrix (Fin d) (Fin n) ℝ)
    (k : Fin d → ℝ) : (sepW u a A)ᵀ *ᵥ k
      = Aᵀ *ᵥ k + ((a ⬝ᵥ k) / n - (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (Aᵀ *ᵥ k))) • u := by
  have e1 : (vecMulVec a u)ᵀ *ᵥ k = (a ⬝ᵥ k) • u := by
    ext i
    simp only [mulVec, dotProduct, transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [sepW, transpose_add, transpose_smul, transpose_mul, transpose_sub, transpose_one,
    proj_transpose, add_mulVec, smul_mulVec, e1, ← mulVec_mulVec, sub_mulVec, one_mulVec,
    proj_mulVec]
  module

/-- (24), second equality, in the form used by the response: `W^{l,1} J v = W̄^{l,1} J v`. -/
lemma sepW_mulVec_J {x : Fin n → ℝ} (h : 0 < sigma x) (a : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℝ) :
    sepW (LN x) a A *ᵥ J x v = A *ᵥ J x v :=
  sepW_mulVec_of_orthogonal (by rw [← J_symm h, J_LN h, zero_dotProduct]) a A

/-- (24), second equality, transposed: `J (W^{l,1})ᵀ k = J (W̄^{l,1})ᵀ k`. -/
lemma J_sepW_transpose {x : Fin n → ℝ} (h : 0 < sigma x) (a : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (k : Fin d → ℝ) :
    J x ((sepW (LN x) a A)ᵀ *ᵥ k) = J x (Aᵀ *ᵥ k) := by
  rw [sepW_transpose_mulVec, J_add, J_smul, J_LN h, smul_zero, add_zero]

lemma measurable_sepW {α : Type*} [MeasurableSpace α] {u : α → Fin n → ℝ} {a : α → Fin d → ℝ}
    {A : α → Matrix (Fin d) (Fin n) ℝ} (hu : Measurable u) (ha : Measurable a) (hA : Measurable A) :
    Measurable fun ω => sepW (u ω) (a ω) (A ω) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hP : ∀ i l, Measurable fun ω => proj (u ω) i l := fun i l =>
    (measurable_proj_apply i l).comp hu
  simp only [sepW, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.sub_apply]
  exact ((((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply j).comp hu)).const_mul _).add
    (Finset.measurable_sum _ fun l _ => (measurable_entry hA i l).mul ((hP l j).const_sub _))

/-- **Lemma 3.3(i)** for one block: drawing `a ~ N(0, I_d)` and a Gaussian matrix `W̄` independently
and building (24) gives a Gaussian matrix. The first component records what the construction throws
away, which makes the map volume preserving in a form that can be iterated over the blocks. -/
theorem measurePreserving_sepW (hn : 0 < n) {u : Fin n → ℝ} (hu : u ⬝ᵥ u = n) :
    MeasurePreserving
      (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ => (p.2 *ᵥ u, sepW u p.1 p.2))
      ((gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹))
      ((gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹)) := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  set v : ℝ≥0 := (n : ℝ≥0)⁻¹ with hv
  have hvar : v * (u ⬝ᵥ u).toNNReal = 1 := by
    rw [hu, hv, Real.toNNReal_natCast, inv_mul_cancel₀ hn']
  -- `a` is realized as `G u` with another Gaussian matrix `G`
  have hπ : MeasurePreserving (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ =>
      (p.1 *ᵥ u, p.2)) ((gaussMat d n v).prod (gaussMat d n v))
        ((gaussVec d 1).prod (gaussMat d n v)) := by
    have h := measurePreserving_mulVec (m := d) u v
    rw [hvar] at h
    exact h.prod (MeasurePreserving.id _)
  have hT : MeasurePreserving (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ =>
      (p.2ᵀ, p.1ᵀ)) ((gaussMat d n v).prod (gaussMat d n v))
        ((gaussMat n d v).prod (gaussMat n d v)) :=
    ((measurePreserving_transpose v).prod (measurePreserving_transpose v)).comp
      Measure.measurePreserving_swap
  have hT' : MeasurePreserving (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ =>
      (p.1ᵀ, p.2ᵀ)) ((gaussMat n d v).prod (gaussMat n d v))
        ((gaussMat d n v).prod (gaussMat d n v)) :=
    (measurePreserving_transpose v).prod (measurePreserving_transpose v)
  have hrot := measurePreserving_rot (k := d) (proj_transpose u) (proj_mul_self u) v
  have hcomp := hπ.comp (hT'.comp (hrot.comp hT))
  have hfm : Measurable fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ =>
      (p.2 *ᵥ u, sepW u p.1 p.2) :=
    (measurable_mulVec measurable_snd measurable_const).prodMk
      (measurable_sepW measurable_const measurable_fst measurable_snd)
  refine ⟨hfm, ?_⟩
  conv_lhs => rw [← hπ.map_eq]
  rw [Measure.map_map hfm hπ.measurable, ← hcomp.map_eq]
  congr 1
  funext p
  have hGP : ∀ G : Matrix (Fin d) (Fin n) ℝ, G * proj u = (n : ℝ)⁻¹ • vecMulVec (G *ᵥ u) u := fun G => by
    rw [proj, hu, Matrix.mul_smul, mul_vecMulVec]
  have h0 : (1 - proj u) *ᵥ u = 0 := by rw [sub_mulVec, one_mulVec, proj_mulVec_self, sub_self]
  have hQt : (1 - proj u)ᵀ = 1 - proj u := by rw [transpose_sub, transpose_one, proj_transpose]
  refine Prod.ext ?_ ?_
  · simp only [Function.comp_apply, rot]
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      proj_transpose, hQt, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h0, proj_mulVec_self,
      mulVec_zero, add_zero]
  · simp only [Function.comp_apply, rot]
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      proj_transpose, hQt, hGP, sepW, add_comm]

/-! ## All blocks -/

section triangular

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Transform all coordinates at once, where the map for coordinate `i` may depend on the old values
of the coordinates after `i`. -/
theorem measurePreserving_triangular (r : ∀ i, (∀ j, X j) → X i → X i)
    (hm : ∀ i, Measurable fun w : (∀ j, X j) × X i => r i w.1 w.2)
    (hind : ∀ i ω ω', (∀ j, i < j → ω j = ω' j) → r i ω = r i ω')
    (hr : ∀ i ω, MeasurePreserving (r i ω) (μ i) (μ i)) :
    MeasurePreserving (fun ω i => r i ω (ω i)) (Measure.pi μ) (Measure.pi μ) := by
  have main : ∀ s : Finset ι, MeasurePreserving (fun ω i => if i ∈ s then r i ω (ω i) else ω i)
      (Measure.pi μ) (Measure.pi μ) := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      have : (fun (ω : ∀ j, X j) i => if i ∈ (∅ : Finset ι) then r i ω (ω i) else ω i) = id := by
        funext ω i; simp
      rw [this]
      exact MeasurePreserving.id _
    | insert a s hs ih =>
      have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
      have hstep : ∀ ω : ∀ j, X j, (fun i => if i ∈ insert a s then r i ω (ω i) else ω i)
          = update (fun i => if i ∈ s then r i ω (ω i) else ω i) a
              (r a (fun i => if i ∈ s then r i ω (ω i) else ω i)
                ((fun i => if i ∈ s then r i ω (ω i) else ω i) a)) := by
        intro ω
        have e : r a (fun i => if i ∈ s then r i ω (ω i) else ω i) = r a ω :=
          hind a _ _ fun j hj => by
            have : j ∉ s := fun h => lt_asymm hj (hs j h)
            simp [this]
        rw [e]
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      have h := (measurePreserving_update μ a (r a) (hm a)
        (fun ω x => hind a _ _ fun j hj => update_of_ne hj.ne' _ _) (hr a)).comp ih
      rw [show (fun (ω : ∀ j, X j) i => if i ∈ insert a s then r i ω (ω i) else ω i)
          = (fun ω => update ω a (r a ω (ω a))) ∘
            (fun ω i => if i ∈ s then r i ω (ω i) else ω i) from funext hstep]
      exact h
  simpa using main univ

end triangular

/-- The direction that (24) separates: `LN(x)`. Where `LN` is not defined (an event of vanishing
probability) any fixed vector of the same length will do. -/
noncomputable def dirn (x : Fin n → ℝ) : Fin n → ℝ := if 0 < sigma x then LN x else fun _ => 1

lemma dirn_dot_self (x : Fin n → ℝ) : dirn x ⬝ᵥ dirn x = n := by
  unfold dirn
  split_ifs with h
  · exact LN_dot_self h
  · simp [dotProduct]

lemma measurable_dirn {α : Type*} [MeasurableSpace α] {x : α → Fin n → ℝ} (hx : Measurable x) :
    Measurable fun ω => dirn (x ω) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_sigma hx)) (measurable_LN hx)
    measurable_const

/-- The first matrices built from the draws by (24). Index `j` stands for block `L - j`, whose input
is the state `x^{L-j-1}`. -/
noncomputable def Draw.W1 (x0 : Fin n → ℝ) (ω : Draw n d L) (j : Fin L) : Matrix (Fin d) (Fin n) ℝ :=
  sepW (dirn (xs x0 ω.a ω.B (L - j - 1))) (ω.a j) (ω.A j)

/-- For fixed second matrices, the construction (24) preserves the law of all pairs `(a^l, W̄^l)`. -/
lemma measurePreserving_pairs (hn : 0 < n) (x0 : Fin n → ℝ) (B : Fin L → Matrix (Fin n) (Fin d) ℝ) :
    MeasurePreserving (fun (p : Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ) (j : Fin L) =>
        ((p j).2 *ᵥ dirn (xs x0 (fun i => (p i).1) B (L - j - 1)),
          sepW (dirn (xs x0 (fun i => (p i).1) B (L - j - 1))) (p j).1 (p j).2))
      (Measure.pi fun _ => (gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹))
      (Measure.pi fun _ => (gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹)) := by
  refine measurePreserving_triangular
    (X := fun _ : Fin L => (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ) _
    (fun j p y => (y.2 *ᵥ dirn (xs x0 (fun i => (p i).1) B (L - j - 1)),
      sepW (dirn (xs x0 (fun i => (p i).1) B (L - j - 1))) y.1 y.2)) ?_ ?_ ?_
  · intro j
    have hu : Measurable fun w : (Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ)
        × ((Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ) =>
        dirn (xs x0 (fun i => (w.1 i).1) B (L - j - 1)) := by
      refine measurable_dirn (measurable_xs x0 ?_ measurable_const _)
      exact Measurable.of_eval fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    exact (measurable_mulVec (measurable_snd.comp measurable_snd) hu).prodMk
      (measurable_sepW hu (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  · intro j p p' h
    have e : xs x0 (fun i => (p i).1) B (L - j - 1) = xs x0 (fun i => (p' i).1) B (L - j - 1) :=
      xs_congr (fun i hi => by rw [h i (by rw [Fin.lt_def]; omega)]) fun _ _ => rfl
    rw [e]
  · intro j p
    exact measurePreserving_sepW hn (dirn_dot_self _)

/-! ## The law of the weights -/

/-- The trainable weights and the readout: first matrices, second matrices, `V`. Entry `i` of a
family belongs to block `i + 1`. -/
abbrev Weights (n d L : ℕ) : Type :=
  (Fin L → Matrix (Fin d) (Fin n) ℝ) × ((Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin n → ℝ))

/-- The law (4) at initialization: all entries are independent, with variances `1/n`, `1/d`, `1/n`. -/
noncomputable def initLaw (n d L : ℕ) : Measure (Weights n d L) :=
  (Measure.pi fun _ => gaussMat d n (n : ℝ≥0)⁻¹).prod
    ((Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹).prod (gaussVec n (n : ℝ≥0)⁻¹))

instance : IsProbabilityMeasure (initLaw n d L) := by unfold initLaw; infer_instance

/-- The weights built from the draws: (24) for the first matrices, `V = w / √n`. The draws number
the blocks from the top, so the order is reversed. -/
noncomputable def Draw.weights (x0 : Fin n → ℝ) (ω : Draw n d L) : Weights n d L :=
  (fun i => ω.W1 x0 (Fin.rev i), (fun i => ω.B (Fin.rev i), √(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • ω.w))

/-- Reversing the order of independent, identically distributed blocks. -/
lemma measurePreserving_rev {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (f : Fin L → E) i => f (Fin.rev i)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have hm : Measurable fun (f : Fin L → E) (i : Fin L) => f (Fin.rev i) :=
    Measurable.of_eval fun i => measurable_pi_apply (Fin.rev i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (f : Fin L → E) (i : Fin L) => f (Fin.rev i)) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun i => s (Fin.rev i) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => by simpa using h (Fin.rev i), fun h i => by simpa using h (Fin.rev i)⟩
  rw [e, Measure.pi_pi]
  exact Equiv.prod_comp Fin.revPerm fun i => μ (s i)

/-- **Lemma 3.3(i)**: the weights built from the independent draws have the law (4). -/
theorem measurePreserving_weights (hn : 0 < n) (x0 : Fin n → ℝ) :
    MeasurePreserving (Draw.weights x0 : Draw n d L → Weights n d L) (drawLaw n d L)
      (initLaw n d L) := by
  -- regroup the draws into the pairs `(a^l, W̄^l)` and the rest
  have e1 : MeasurePreserving (fun ω : Draw n d L => (ω.1, (ω.2.2, ω.2.1))) (drawLaw n d L)
      (((Measure.pi fun _ => gaussVec d 1).prod (gaussVec n 1)).prod
        ((Measure.pi fun _ => gaussMat d n (n : ℝ≥0)⁻¹).prod
          (Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹))) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have e2 := measurePreserving_regroup (Measure.pi fun _ : Fin L => gaussVec d 1) (gaussVec n 1)
    (Measure.pi fun _ : Fin L => gaussMat d n (n : ℝ≥0)⁻¹)
    (Measure.pi fun _ : Fin L => gaussMat n d (d : ℝ≥0)⁻¹)
  have e3 := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin L) (fun _ => gaussVec d 1)
    (fun _ => gaussMat d n (n : ℝ≥0)⁻¹)).symm _
  -- apply (24) to all pairs
  have e4 : MeasurePreserving
      (fun p : (Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ)
          × ((Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin d) ℝ)) =>
        ((fun j : Fin L => ((p.1 j).2 *ᵥ dirn (xs x0 (fun i => (p.1 i).1) p.2.2 (L - j - 1)),
          sepW (dirn (xs x0 (fun i => (p.1 i).1) p.2.2 (L - j - 1))) (p.1 j).1 (p.1 j).2)), p.2))
      ((Measure.pi fun _ => (gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹)).prod
        ((gaussVec n 1).prod (Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹)))
      ((Measure.pi fun _ => (gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹)).prod
        ((gaussVec n 1).prod (Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹))) := by
    refine measurePreserving_skew_left
      (g := fun (c : (Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin d) ℝ))
          (p : Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ) (j : Fin L) =>
        ((p j).2 *ᵥ dirn (xs x0 (fun i => (p i).1) c.2 (L - j - 1)),
          sepW (dirn (xs x0 (fun i => (p i).1) c.2 (L - j - 1))) (p j).1 (p j).2))
      ?_ (fun c => measurePreserving_pairs hn x0 c.2)
    refine Measurable.of_eval fun j => ?_
    have hj : Measurable fun p : (Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ)
        × ((Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin d) ℝ)) => p.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    have hu : Measurable fun p : (Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ)
        × ((Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin d) ℝ)) =>
        dirn (xs x0 (fun i => (p.1 i).1) p.2.2 (L - j - 1)) := by
      refine measurable_dirn (measurable_xs x0 ?_ (measurable_snd.comp measurable_snd) _)
      exact Measurable.of_eval fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    exact (measurable_mulVec (measurable_snd.comp hj) hu).prodMk
      (measurable_sepW hu (measurable_fst.comp hj) (measurable_snd.comp hj))
  -- forget the first components, rescale the readout, reverse the order of the blocks
  have e5 : MeasurePreserving (fun p : Fin L → (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ =>
      fun i => (p (Fin.rev i)).2)
      (Measure.pi fun _ => (gaussVec d 1).prod (gaussMat d n (n : ℝ≥0)⁻¹))
      (Measure.pi fun _ => gaussMat d n (n : ℝ≥0)⁻¹) :=
    (measurePreserving_rev _).comp (measurePreserving_pi _ _ fun _ => measurePreserving_snd)
  have e6 : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin d) ℝ) =>
      ((fun i => p.2 (Fin.rev i), √(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • p.1) :
        (Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin n → ℝ)))
      ((gaussVec n 1).prod (Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹))
      ((Measure.pi fun _ => gaussMat n d (d : ℝ≥0)⁻¹).prod (gaussVec n (n : ℝ≥0)⁻¹)) :=
    ((measurePreserving_rev _).prod (map_smul_gaussVec n (n : ℝ≥0)⁻¹)).comp
      Measure.measurePreserving_swap
  exact (e5.prod e6).comp (e4.comp ((e3.prod (MeasurePreserving.id _)).comp (e2.comp e1)))

/-! ## The network built from the draws -/

/-- The network with input state `x0` and the given weights. -/
noncomputable def mkNet (x0 : Fin n → ℝ) (W : Weights n d L) : Net n d where
  x0 := x0
  W1
    | 0 => 0
    | l + 1 => if h : l < L then W.1 ⟨l, h⟩ else 0
  W2
    | 0 => 0
    | l + 1 => if h : l < L then W.2.1 ⟨l, h⟩ else 0
  V := W.2.2

section coupling

variable (x0 : Fin n → ℝ) (ω : Draw n d L)

lemma mkNet_W1 {l : ℕ} (h : l < L) (hs : 0 < sigma (xs x0 ω.a ω.B l)) {j : Fin L}
    (hj : j = Fin.rev ⟨l, h⟩) :
    (mkNet x0 (ω.weights x0)).W1 (l + 1) = sepW (LN (xs x0 ω.a ω.B l)) (ω.a j) (ω.A j) := by
  have hjv : (j : ℕ) + (l + 1) = L := by rw [hj]; exact rev_add h
  simp only [mkNet, h, dite_true, Draw.weights, Draw.W1, ← hj]
  rw [show L - (j : ℕ) - 1 = l by omega, dirn, ite_eq_left hs]

lemma mkNet_W2 {l : ℕ} (h : l < L) {j : Fin L} (hj : j = Fin.rev ⟨l, h⟩) :
    (mkNet x0 (ω.weights x0)).W2 (l + 1) = ω.B j := by
  simp only [mkNet, h, dite_true, Draw.weights, ← hj]

variable {x0} {ω} (hs : ∀ l ≤ L, 0 < sigma (xs x0 ω.a ω.B l))

include hs

/-- The states of the network are those of Lemma 3.2. -/
theorem mkNet_x {l : ℕ} (hl : l ≤ L) : (mkNet x0 (ω.weights x0)).x l = xs x0 ω.a ω.B l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h : l < L := by omega
    have ih := ih (by omega)
    have hsl := hs l (by omega)
    rw [Net.x, ih, mkNet_W1 x0 ω h hsl rfl, mkNet_W2 x0 ω h rfl,
      sepW_mulVec_self (width_pos hsl) (LN_dot_self hsl)]
    simp only [xs, h, dite_true]

/-- The preactivations are the draws `a^l`. -/
theorem mkNet_a {l : ℕ} (h : l < L) {j : Fin L} (hj : j = Fin.rev ⟨l, h⟩) :
    (mkNet x0 (ω.weights x0)).a (l + 1) = ω.a j := by
  have hsl := hs l (by omega)
  rw [Net.a, Net.u, Nat.add_sub_cancel, mkNet_x hs (by omega), mkNet_W1 x0 ω h hsl hj,
    sepW_mulVec_self (width_pos hsl) (LN_dot_self hsl)]

/-- The backward states agree: the selected form of (18). -/
theorem mkNet_Yback {j : ℕ} (hj : j ≤ L) :
    (mkNet x0 (ω.weights x0)).Yback L j = ω.Ye x0 j := by
  have hn : 0 < n := width_pos (hs L le_rfl)
  induction j with
  | zero =>
    have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hV : √(n : ℝ) • (mkNet x0 (ω.weights x0)).V = ω.w := by
      change √(n : ℝ) • (√(((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • ω.w) = ω.w
      rw [smul_smul, NNReal.coe_inv, NNReal.coe_natCast, Real.sqrt_inv, mul_inv_cancel₀ hn'.ne',
        one_smul]
    rw [Net.Yback, mkNet_x hs le_rfl, hV]
    rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨l, hl⟩ : ∃ l, L - j = l + 1 := ⟨L - j - 1, by omega⟩
    have h : l < L := by omega
    have hsl := hs l (by omega)
    have hjr : (⟨j, by omega⟩ : Fin L) = Fin.rev ⟨l, h⟩ := by
      apply Fin.ext
      have := rev_add h
      simp only at this ⊢
      omega
    rw [Net.Yback, hl, Nat.add_sub_cancel, ih, Net.kOf, mkNet_x hs (by omega), mkNet_a hs h hjr,
      mkNet_W1 x0 ω h hsl hjr, mkNet_W2 x0 ω h hjr, J_sepW_transpose hsl,
      ω.Ye_succ x0 ⟨j, by omega⟩]
    simp only [hl, Nat.add_sub_cancel]
    rfl

theorem mkNet_Y {l : ℕ} (h : l < L) {j : Fin L} (hj : j = Fin.rev ⟨l, h⟩) :
    (mkNet x0 (ω.weights x0)).Y L (l + 1) = ω.Ye x0 j := by
  have hjv : (j : ℕ) + (l + 1) = L := by rw [hj]; exact rev_add h
  rw [Net.Y, show L - (l + 1) = (j : ℕ) by omega, mkNet_Yback hs j.2.le]

theorem mkNet_k {l : ℕ} (h : l < L) {j : Fin L} (hj : j = Fin.rev ⟨l, h⟩) :
    (mkNet x0 (ω.weights x0)).k L (l + 1) = ω.ke x0 j := by
  rw [Net.k, Net.kOf, mkNet_Y hs h hj, mkNet_a hs h hj, mkNet_W2 x0 ω h hj]
  rfl

/-- The responses agree: the selected form of (20). -/
theorem mkNet_z {l : ℕ} (hl : l ≤ L) : (mkNet x0 (ω.weights x0)).z L l = ω.ze x0 l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h : l < L := by omega
    have ih := ih (by omega)
    have hsl := hs l (by omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨l, h⟩ := ⟨_, rfl⟩
    rw [Net.z, ih, Net.p, mkNet_Y hs h hj, mkNet_a hs h hj, mkNet_x hs (by omega),
      mkNet_W1 x0 ω h hsl hj, mkNet_W2 x0 ω h hj, sepW_mulVec_J hsl, ω.ze_succ x0 h hj]
    rfl

end coupling

end NeuronStat
