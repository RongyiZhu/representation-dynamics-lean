import NeuronStat.Perturb
import NeuronStat.Whp

/-!
# Orders in probability, and the operator norm

`Vn F X` says that the scalar `X` tends to zero along the filter `F`, and `Bd F X` that it is bounded
in probability. With `F = whp P` these are `X = o_p(1)` and `X = O_p(1)`. The tactics `vn_tac` and
`bd_tac` combine such statements through sums and products.
-/

open Filter Topology Matrix Finset MeasureTheory
open scoped ENNReal

namespace NeuronStat

section order

variable {α : Type*} {F : Filter α} {X Y : α → ℝ}

/-- `X = o_p(1)`. -/
def Vn (F : Filter α) (X : α → ℝ) : Prop := Tendsto X F (𝓝 0)

/-- `X = O_p(1)`, in the form in which it is used: the product of `X` with anything that vanishes
also vanishes. `Tight.bd` derives it from the usual definition. -/
def Bd (F : Filter α) (X : α → ℝ) : Prop :=
  ∀ Y : α → ℝ, Tendsto Y F (𝓝 0) → Tendsto (fun s => Y s * X s) F (𝓝 0)

lemma Vn.add (h : Vn F X) (h' : Vn F Y) : Vn F fun s => X s + Y s := by
  have := Tendsto.add h h'
  rwa [add_zero] at this

lemma Vn.mul_bd (h : Vn F X) (h' : Bd F Y) : Vn F fun s => X s * Y s := h' X h

lemma Bd.mul_vn (h : Bd F X) (h' : Vn F Y) : Vn F fun s => X s * Y s :=
  (h Y h').congr fun _ => mul_comm _ _

lemma Bd.add (h : Bd F X) (h' : Bd F Y) : Bd F fun s => X s + Y s := fun Z hZ => by
  have := (h Z hZ).add (h' Z hZ)
  rw [add_zero] at this
  exact this.congr fun s => (mul_add _ _ _).symm

lemma Bd.mul (h : Bd F X) (h' : Bd F Y) : Bd F fun s => X s * Y s := fun Z hZ =>
  (h' _ (h Z hZ)).congr fun _ => mul_assoc _ _ _

lemma Bd.of_tendsto {c : ℝ} (h : Tendsto X F (𝓝 c)) : Bd F X := fun Z hZ => by
  have := hZ.mul h
  rwa [zero_mul] at this

lemma Bd.const (c : ℝ) : Bd F fun _ => c := .of_tendsto tendsto_const_nhds

lemma Vn.bd (h : Vn F X) : Bd F X := .of_tendsto h

lemma Vn.zero : Vn F fun _ => 0 := tendsto_const_nhds

lemma Vn.mono (h : Vn F Y) (hle : ∀ᶠ s in F, |X s| ≤ Y s) : Vn F X := squeeze_zero_norm' hle h

lemma Vn.abs (h : Vn F X) : Vn F fun s => |X s| := by
  have := Tendsto.abs h
  rwa [abs_zero] at this

lemma Bd.mono (h : Bd F Y) (hle : ∀ᶠ s in F, |X s| ≤ Y s) : Bd F X := fun Z hZ => by
  refine squeeze_zero_norm' ?_ (h (fun s => |Z s|) (Vn.abs hZ))
  filter_upwards [hle] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

lemma Bd.abs (h : Bd F X) : Bd F fun s => |X s| := fun Z hZ => by
  refine squeeze_zero_norm (fun s => le_of_eq ?_) (Vn.abs (h Z hZ))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul]

lemma Bd.of_le {C : ℝ} (h : ∀ᶠ s in F, |X s| ≤ C) : Bd F X := (Bd.const C).mono h

lemma Vn.sqrt (h : Vn F X) : Vn F fun s => √(X s) := by
  have := Tendsto.sqrt h
  rwa [Real.sqrt_zero] at this

lemma Bd.sqrt (h : Bd F X) : Bd F fun s => √(X s) := by
  refine ((Bd.const 1).add h.abs).mono (Eventually.of_forall fun s => ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [le_abs_self (X s), abs_nonneg (X s)]

end order

/-- Closes `Bd F X` when `X` is built by sums and products from quantities in the context. -/
syntax "bd_tac" : tactic
macro_rules
  | `(tactic| bd_tac) => `(tactic| with_reducible first
      | assumption
      | exact Bd.const _
      | (refine Vn.bd ?_; assumption)
      | (refine Bd.abs ?_; bd_tac)
      | (refine Bd.add ?_ ?_ <;> bd_tac)
      | (refine Bd.mul ?_ ?_ <;> bd_tac))

/-- Closes `Vn F X` when `X` is built by sums and products from quantities in the context, with a
vanishing factor in every term. -/
syntax "vn_tac" : tactic
macro_rules
  | `(tactic| vn_tac) => `(tactic| with_reducible first
      | assumption
      | (refine Vn.abs ?_; vn_tac)
      | (refine Vn.add ?_ ?_ <;> vn_tac)
      | (refine Vn.mul_bd ?_ ?_ <;> [vn_tac; bd_tac])
      | (refine Bd.mul_vn ?_ ?_ <;> [bd_tac; vn_tac]))

/-! ## The usual definition of boundedness in probability -/

section tight

variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
  {P : ∀ n, Measure (Ω n)} {Q : ∀ n, Measure (Ω' n)}

/-- `X = O_p(1)`: for every `ε` there is `M` with `P(|X| > M) ≤ ε` for large `n`. -/
def Tight (P : ∀ n, Measure (Ω n)) (X : (Σ n, Ω n) → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P n {ω | M < |X ⟨n, ω⟩|} ≤ ε

/-- A quantity that is bounded in probability, times one that vanishes in probability, vanishes in
probability. -/
theorem Tight.bd {X : (Σ n, Ω n) → ℝ} (h : Tight P X) : Bd (whp P) X := fun Y hY => by
  rw [tendsto_whp_iff]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM, h1⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  have h2 := (ENNReal.tendsto_nhds_zero.1 (tendsto_whp_iff.1 hY (δ / M) (by positivity)))
    (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [h1, h2] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
  simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero, abs_mul] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt, not_le] at hc
  have h3 : |Y ⟨n, ω⟩| * |X ⟨n, ω⟩| < δ / M * M :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hc.2 hc.1 (abs_nonneg _) hM
  rw [div_mul_cancel₀ _ hM.ne'] at h3
  exact absurd hω (not_le.2 h3)

/-- Tightness of a measurable quantity can be pushed forward. -/
lemma Tight.of_map {φ : ∀ n, Ω n → Ω' n}
    (h : ∀ᶠ n in atTop, MeasurePreserving (φ n) (P n) (Q n)) {X : (Σ n, Ω' n) → ℝ}
    (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (H : Tight P fun s : Σ n, Ω n => X ⟨s.1, φ s.1 s.2⟩) : Tight Q X := fun ε hε => by
  obtain ⟨M, hM, h1⟩ := H ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, h1] with n hn h1
  have hm : MeasurableSet {ω | M < |X ⟨n, ω⟩|} := measurableSet_lt measurable_const (hX n).norm
  rw [← hn.measure_preimage hm.nullMeasurableSet]
  exact h1

/-- Markov's inequality: a nonnegative quantity whose mean tends to zero vanishes in probability. -/
lemma vn_of_lintegral {X : (Σ n, Ω n) → ℝ} (hX : ∀ n, Measurable fun ω => X ⟨n, ω⟩)
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |X ⟨n, ω⟩| ∂P n) atTop (𝓝 0)) :
    Vn (whp P) X := by
  refine tendsto_whp_iff.2 fun δ hδ => ?_
  have h0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have h1 := ENNReal.Tendsto.div_const h (Or.inr h0)
  rw [ENNReal.zero_div] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (meas_ge_le_lintegral_div
    ((hX n).norm.ennreal_ofReal.aemeasurable) h0 ENNReal.ofReal_ne_top)
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  exact ENNReal.ofReal_le_ofReal hω

end tight

/-! ## The operator norm -/

section opn

variable {m k : ℕ}

open scoped Matrix.Norms.L2Operator in
/-- The operator norm `‖A‖_op` with respect to the Euclidean norms. -/
noncomputable def opn (A : Matrix (Fin m) (Fin k) ℝ) : ℝ := ‖A‖

open scoped Matrix.Norms.L2Operator in
lemma opn_nonneg (A : Matrix (Fin m) (Fin k) ℝ) : 0 ≤ opn A := norm_nonneg A

open scoped Matrix.Norms.L2Operator in
lemma nrm_mulVec_le (A : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    nrm (A *ᵥ v) ≤ opn A * nrm v := by
  rw [nrm_eq, nrm_eq]
  exact l2_opNorm_mulVec A (WithLp.toLp 2 v)

open scoped Matrix.Norms.L2Operator in
lemma opn_le {A : Matrix (Fin m) (Fin k) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, nrm (A *ᵥ v) ≤ C * nrm v) : opn A ≤ C := by
  rw [opn, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have := h (WithLp.ofLp x)
  rw [nrm_eq, nrm_eq] at this
  exact this

open scoped Matrix.Norms.L2Operator in
lemma opn_add_le (A B : Matrix (Fin m) (Fin k) ℝ) : opn (A + B) ≤ opn A + opn B := norm_add_le A B

open scoped Matrix.Norms.L2Operator in
lemma opn_smul (c : ℝ) (A : Matrix (Fin m) (Fin k) ℝ) : opn (c • A) = |c| * opn A := by
  rw [opn, norm_smul, Real.norm_eq_abs, opn]

lemma opn_transpose_le (A : Matrix (Fin m) (Fin k) ℝ) : opn Aᵀ ≤ opn A :=
  opn_le (opn_nonneg A) (nrm_transpose_le (opn_nonneg A) (nrm_mulVec_le A))

lemma nrm_transpose_mulVec_le (A : Matrix (Fin m) (Fin k) ℝ) (v : Fin m → ℝ) :
    nrm (Aᵀ *ᵥ v) ≤ opn A * nrm v := nrm_transpose_le (opn_nonneg A) (nrm_mulVec_le A) v

lemma vecMulVec_mulVec' (a : Fin m → ℝ) (b v : Fin k → ℝ) :
    vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma opn_vecMulVec_le (a : Fin m → ℝ) (b : Fin k → ℝ) : opn (vecMulVec a b) ≤ nrm a * nrm b := by
  refine opn_le (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)) fun v => ?_
  rw [vecMulVec_mulVec', nrm_smul]
  calc |b ⬝ᵥ v| * nrm a ≤ nrm b * nrm v * nrm a :=
        mul_le_mul_of_nonneg_right (abs_dot_le _ _) (nrm_nonneg _)
    _ = nrm a * nrm b * nrm v := by ring

/-- The change of an outer product. -/
lemma opn_vecMulVec_sub_le (a a' : Fin m → ℝ) (b b' : Fin k → ℝ) :
    opn (vecMulVec a b - vecMulVec a' b') ≤ nrm (a - a') * nrm b' + nrm a * nrm (b - b') := by
  have e : vecMulVec a b - vecMulVec a' b' = vecMulVec (a - a') b' + vecMulVec a (b - b') := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply]
    ring
  rw [e]
  exact (opn_add_le _ _).trans (add_le_add (opn_vecMulVec_le _ _) (opn_vecMulVec_le _ _))

end opn

end NeuronStat
