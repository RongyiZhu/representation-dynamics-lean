import NeuronStat.Whp
import NeuronStat.Conditioning

/-!
# Gaussian matrices acting on known vectors

* the law of `G y` (`measurePreserving_mulVec`) and of `Gᵀ` (`measurePreserving_transpose`);
* second moments of linear and quadratic statistics of `G y`;
* Lemma A.1, the operator norm bound.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise

namespace NeuronStat

variable {m k : ℕ}

/-! ## Euclidean norm of a vector -/

/-- The Euclidean norm `‖v‖₂`. -/
noncomputable def nrm (v : Fin m → ℝ) : ℝ := √(v ⬝ᵥ v)

lemma dot_self_nonneg (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _

lemma nrm_nonneg (v : Fin m → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_sq (v : Fin m → ℝ) : nrm v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg v)

lemma nrm_eq (v : Fin m → ℝ) : nrm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  rw [EuclideanSpace.norm_eq, nrm]
  congr 1
  exact sum_congr rfl fun i _ => by simp [sq]

lemma nrm_add_le (v w : Fin m → ℝ) : nrm (v + w) ≤ nrm v + nrm w := by
  simp only [nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

lemma nrm_smul (c : ℝ) (v : Fin m → ℝ) : nrm (c • v) = |c| * nrm v := by
  simp only [nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma nrm_zero : nrm (0 : Fin m → ℝ) = 0 := by simp [nrm]

lemma nrm_sub_comm (v w : Fin m → ℝ) : nrm (v - w) = nrm (w - v) := by
  simp only [nrm_eq, WithLp.toLp_sub]; exact norm_sub_rev _ _

lemma abs_nrm_sub_le (v w : Fin m → ℝ) : |nrm v - nrm w| ≤ nrm (v - w) := by
  simp only [nrm_eq, WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _

/-- Cauchy–Schwarz. -/
lemma abs_dot_le (v w : Fin m → ℝ) : |v ⬝ᵥ w| ≤ nrm v * nrm w := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 w)
  rw [← nrm_eq, ← nrm_eq] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-! ## The law of a Gaussian matrix times a vector -/

/-- The law of a vector with independent `N(0, v)` entries. -/
noncomputable def gaussVec (k : ℕ) (v : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 v

instance (v : ℝ≥0) : IsProbabilityMeasure (gaussVec k v) := by unfold gaussVec; infer_instance

lemma charFunDual_gaussianReal (v : ℝ≥0) (g : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 v) g = Complex.exp (-(v * g 1 ^ 2 : ℝ) / 2) := by
  have hg : ∀ x, g x = g 1 * x := fun x => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_eq_charFun_map_one]
  have : (g : ℝ → ℝ) = fun x => g 1 * x := funext hg
  rw [this, gaussianReal_map_const_mul, charFun_gaussianReal]
  congr 1
  simp
  ring

/-- `xᵀ y ~ N(0, v ‖y‖²)` for a Gaussian vector `x`. -/
lemma measurePreserving_dot (y : Fin k → ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun x : Fin k → ℝ => x ⬝ᵥ y) (gaussVec k v)
      (gaussianReal 0 (v * (y ⬝ᵥ y).toNNReal)) := by
  let ℓ : (Fin k → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => x ⬝ᵥ y
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => by simp }
  have hℓ : ∀ x, ℓ x = x ⬝ᵥ y := fun _ => rfl
  refine ⟨ℓ.continuous.measurable, ?_⟩
  change (gaussVec k v).map ℓ = _
  refine Measure.ext_of_charFunDual (funext fun g => ?_)
  rw [charFunDual_map, charFunDual_gaussianReal, gaussVec, charFunDual_pi]
  simp only [charFunDual_gaussianReal, ← Complex.exp_sum]
  have hi : ∀ i, (g.comp ℓ).comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i) 1
      = y i * g 1 := by
    intro i
    change g (ℓ (Pi.single i 1)) = _
    rw [hℓ, single_dotProduct, one_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [hi]
  congr 1
  rw [← sum_div, sum_neg_distrib, ← Complex.ofReal_sum]
  congr 3
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (dot_self_nonneg y), dotProduct, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- `G y` has independent `N(0, v ‖y‖²)` entries. -/
lemma measurePreserving_mulVec (y : Fin k → ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin k) ℝ => G *ᵥ y) (gaussMat m k v)
      (gaussVec m (v * (y ⬝ᵥ y).toNNReal)) :=
  measurePreserving_pi (fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 v)
    (fun _ : Fin m => gaussianReal 0 (v * (y ⬝ᵥ y).toNNReal)) fun _ => measurePreserving_dot y v

/-- Transposition as a continuous linear map. -/
noncomputable def transposeL : Matrix (Fin m) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => Gᵀ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The transpose of a Gaussian matrix is a Gaussian matrix. -/
lemma measurePreserving_transpose (v : ℝ≥0) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin k) ℝ => Gᵀ) (gaussMat m k v) (gaussMat k m v) := by
  refine ⟨Continuous.measurable (α := Fin m → Fin k → ℝ) (γ := Fin k → Fin m → ℝ)
    (transposeL (m := m) (k := k)).continuous, ?_⟩
  change (gaussMat m k v).map (transposeL (m := m) (k := k)) = _
  have hfin : IsFiniteMeasure ((gaussMat m k v).map (transposeL (m := m) (k := k))) := inferInstance
  have hfin' : IsFiniteMeasure (gaussMat k m v) := inferInstance
  refine @Measure.ext_of_charFunDual (Fin k → Fin m → ℝ) _ _ _ _ _ _ _ _ hfin hfin'
    (funext fun (g : StrongDual ℝ (Matrix (Fin k) (Fin m) ℝ)) => ?_)
  have h1 : charFunDual ((gaussMat m k v).map (transposeL (m := m) (k := k))) g
      = charFunDual (gaussMat m k v) (g.comp transposeL) :=
    charFunDual_map (E := Fin m → Fin k → ℝ) (F := Fin k → Fin m → ℝ) transposeL g
  refine h1.trans ((charFunDual_gaussMat v _).trans ((charFunDual_gaussMat v g).trans ?_).symm)
  congr 5
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  change g (single j i 1) = g (single i j 1)ᵀ
  rw [transpose_single]

/-! ## Second moments -/

/-- The second moment of a centered sum of independent, identically distributed terms. -/
lemma lintegral_sq_sum {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (c : Fin k → ℝ) :
    ∫⁻ x, ENNReal.ofReal ((∑ i, c i * (f (x i) - ∫ t, f t ∂μ)) ^ 2) ∂(Measure.pi fun _ => μ)
      = ENNReal.ofReal (Var[f; μ] * ∑ i, c i ^ 2) := by
  set E := ∫ t, f t ∂μ with hE
  have hX : ∀ i, MemLp (fun t => c i * (f t - E)) 2 μ := fun i =>
    (hf.sub (memLp_const E)).const_mul (c i)
  have hXi : ∀ i, MemLp (fun x : Fin k → ℝ => c i * (f (x i) - E)) 2 (Measure.pi fun _ => μ) :=
    fun i => (hX i).comp_measurePreserving (measurePreserving_eval _ i)
  have hvar := variance_sum_pi (μ := fun _ : Fin k => μ) hX
  have hS : (∑ i, fun x : Fin k → ℝ => c i * (f (x i) - E))
      = fun x => ∑ i, c i * (f (x i) - E) := by ext x; simp
  rw [hS] at hvar
  have hmean : ∫ x, (∑ i, c i * (f (x i) - E)) ∂(Measure.pi fun _ : Fin k => μ) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hXi i).integrable one_le_two]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) (f := fun t => c i * (f t - E))
      (hX i).aestronglyMeasurable, integral_const_mul,
      integral_sub (hf.integrable one_le_two) (integrable_const E)]
    simp [hE]
  have h1 := evariance_eq_lintegral_ofReal (fun x : Fin k → ℝ => ∑ i, c i * (f (x i) - E))
    (Measure.pi fun _ => μ)
  simp only [hmean, sub_zero] at h1
  rw [← h1, ← MemLp.ofReal_variance_eq (memLp_finsetSum _ fun i _ => hXi i), hvar]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, variance_sub_const hf.aestronglyMeasurable, mul_comm]

/-- The variance of `Z²` for a standard Gaussian `Z`. Its value is `2`, but only finiteness is
used. -/
noncomputable def varSq : ℝ := Var[fun x => x ^ 2; gaussianReal 0 1]

lemma varSq_nonneg : 0 ≤ varSq := variance_nonneg _ _

lemma memLp_sq (v : ℝ≥0) : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := integrable_pow_of_mem_interior_integrableExpSet (X := id) (μ := gaussianReal 0 v)
    (by simp) 4
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [id]; ring

/-- `E[Z²] = v`. -/
lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

/-- `Var[(√v Z)²] = v² Var[Z²]`. -/
lemma variance_sq_gaussianReal (v : ℝ≥0) :
    Var[fun x => x ^ 2; gaussianReal 0 v] = (v : ℝ) ^ 2 * varSq := by
  have hmap : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← hmap, variance_map (by fun_prop) (by fun_prop), varSq, ← variance_const_mul]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [mul_pow, Real.sq_sqrt v.coe_nonneg]

/-- Second moment of `⟨G y, t⟩`. -/
lemma lintegral_dot_sq (v : ℝ≥0) (y : Fin k → ℝ) (t : Fin m → ℝ) :
    ∫⁻ G, ENNReal.ofReal (((G *ᵥ y) ⬝ᵥ t) ^ 2) ∂gaussMat m k v
      = ENNReal.ofReal (v * (y ⬝ᵥ y) * (t ⬝ᵥ t)) := by
  have h1 := (measurePreserving_mulVec (m := m) y v).lintegral_comp
    (f := fun x : Fin m → ℝ => ENNReal.ofReal ((x ⬝ᵥ t) ^ 2)) (by unfold dotProduct; fun_prop)
  rw [h1]
  have h2 := lintegral_sq_sum (μ := gaussianReal 0 (v * (y ⬝ᵥ y).toNNReal)) (f := id)
    (memLp_id_gaussianReal 2) t
  simp only [id, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at h2
  have e1 : ∀ x : Fin m → ℝ, x ⬝ᵥ t = ∑ i, t i * x i := fun x =>
    sum_congr rfl fun i _ => mul_comm _ _
  have e2 : t ⬝ᵥ t = ∑ i, t i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (dot_self_nonneg y)] at h2
  rw [e2]
  simp only [e1]
  exact h2

/-- Second moment of `∑ᵢ cᵢ ((G y)ᵢ² - v ‖y‖²)`. -/
lemma lintegral_normSq_sq (v : ℝ≥0) (y : Fin k → ℝ) (c : Fin m → ℝ) :
    ∫⁻ G, ENNReal.ofReal ((∑ i, c i * ((G *ᵥ y) i ^ 2 - v * (y ⬝ᵥ y))) ^ 2) ∂gaussMat m k v
      = ENNReal.ofReal ((v * (y ⬝ᵥ y)) ^ 2 * varSq * ∑ i, c i ^ 2) := by
  have h1 := (measurePreserving_mulVec (m := m) y v).lintegral_comp
    (f := fun x : Fin m → ℝ => ENNReal.ofReal ((∑ i, c i * (x i ^ 2 - v * (y ⬝ᵥ y))) ^ 2))
    (by fun_prop)
  rw [h1]
  have h2 := lintegral_sq_sum (memLp_sq (v * (y ⬝ᵥ y).toNNReal)) c
  simp only [integral_sq_gaussianReal, variance_sq_gaussianReal, NNReal.coe_mul,
    Real.coe_toNNReal _ (dot_self_nonneg y)] at h2
  exact h2

/-! ## Lemma A.1: the operator norm -/

/-- A `1/2`-net of the unit ball of `ℝᵏ` with at most `5ᵏ` points. -/
lemma exists_net (k : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin k)), N.card ≤ 5 ^ k ∧
    (∀ y ∈ N, ‖y‖ ≤ 1) ∧ ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 2 := by
  classical
  let p : Finset (EuclideanSpace ℝ (Fin k)) → Prop := fun s =>
    (∀ c ∈ s, ‖c‖ ≤ 1) ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1 / 2 ≤ ‖c - d‖
  have hcard : ∀ s, p s → s.card ≤ 5 ^ k := by
    intro s hs
    have hinj : Function.Injective fun x : EuclideanSpace ℝ (Fin k) => (2 : ℝ) • x :=
      smul_right_injective _ two_ne_zero
    have h := Besicovitch.card_le_of_separated (s.image fun x => (2 : ℝ) • x) ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj, finrank_euclideanSpace_fin] at h
    · simp only [Finset.forall_mem_image, norm_smul, Real.norm_ofNat]
      intro c hc
      linarith [hs.1 c hc]
    · simp only [Finset.forall_mem_image]
      intro c hc d hd hcd
      have := hs.2 c hc d hd (fun h => hcd (by rw [h]))
      rw [← smul_sub, norm_smul, Real.norm_ofNat]
      linarith
  obtain ⟨s, hs, hmax⟩ : ∃ s, p s ∧ ∀ t, p t → t.card ≤ s.card := by
    let J := {j | ∃ s, p s ∧ s.card = j}
    have hne : J.Nonempty := ⟨0, ∅, by simp [p], rfl⟩
    have hbdd : BddAbove J := ⟨5 ^ k, by rintro j ⟨s, hs, rfl⟩; exact hcard s hs⟩
    obtain ⟨s, hs, hsc⟩ := Nat.sSup_mem hne hbdd
    exact ⟨s, hs, fun t ht => hsc ▸ le_csSup hbdd ⟨t, ht, rfl⟩⟩
  refine ⟨s, hcard s hs, hs.1, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxs : x ∉ s := fun h => by
    have := hcon x h
    rw [sub_self, norm_zero] at this
    linarith
  have hp : p (insert x s) := by
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_⟩
    · rcases Finset.mem_insert.1 hc with rfl | hc
      exacts [hx, hs.1 c hc]
    · rcases Finset.mem_insert.1 hc with hc | hc <;> rcases Finset.mem_insert.1 hd with hd | hd
      · exact absurd (hc.trans hd.symm) hcd
      · rw [hc]; exact (hcon d hd).le
      · rw [hd, norm_sub_rev]; exact (hcon c hc).le
      · exact hs.2 c hc d hd hcd
  have := hmax _ hp
  rw [Finset.card_insert_of_notMem hxs] at this
  omega

/-- A matrix as an operator between Euclidean spaces. -/
noncomputable def toE (G : Matrix (Fin m) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (G *ᵥ WithLp.ofLp x)
      map_add' := fun x y => by simp [mulVec_add]
      map_smul' := fun c x => by simp [mulVec_smul] }

lemma norm_toE (G : Matrix (Fin m) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ‖toE G x‖ = nrm (G *ᵥ WithLp.ofLp x) := (nrm_eq _).symm

/-- It is enough to control a matrix on a `1/2`-net. -/
lemma nrm_mulVec_le_of_net (G : Matrix (Fin m) (Fin k) ℝ) {N : Finset (EuclideanSpace ℝ (Fin k))}
    (hN : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 2) {a : ℝ}
    (ha : ∀ y ∈ N, nrm (G *ᵥ WithLp.ofLp y) ≤ a) (x : Fin k → ℝ) :
    nrm (G *ᵥ x) ≤ 2 * a * nrm x := by
  have ha0 : 0 ≤ a := by
    obtain ⟨y, hy, -⟩ := hN 0 (by simp)
    exact (nrm_nonneg _).trans (ha y hy)
  have h : ‖toE G‖ ≤ a + ‖toE G‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := hN x hx.le
    calc ‖toE G x‖ = ‖toE G y + toE G (x - y)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖toE G y‖ + ‖toE G (x - y)‖ := norm_add_le _ _
      _ ≤ a + ‖toE G‖ * (1 / 2) := by
          refine add_le_add ((norm_toE G y).trans_le (ha y hy)) ?_
          exact ((toE G).le_opNorm _).trans (by gcongr)
      _ = a + ‖toE G‖ / 2 := by ring
  have h2 := (toE G).le_opNorm (WithLp.toLp 2 x)
  rw [norm_toE, ← nrm_eq] at h2
  refine h2.trans ?_
  have := nrm_nonneg x
  gcongr
  linarith

/-- Exponential moments of `‖Z‖²` for a standard Gaussian vector (from Fernique's theorem). -/
lemma exists_exp_sq : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ p : ℕ,
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * (x ⬝ᵥ x))) ∂gaussVec p 1 ≤ ENNReal.ofReal (C ^ p) := by
  obtain ⟨c, hc, hint⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  refine ⟨c, max 1 (∫ x, Real.exp (c * ‖x‖ ^ 2) ∂gaussianReal 0 1), hc, le_max_left _ _, fun p => ?_⟩
  have hprod : ∀ x : Fin p → ℝ, Real.exp (c * (x ⬝ᵥ x)) = ∏ i, Real.exp (c * ‖x i‖ ^ 2) := fun x => by
    rw [← Real.exp_sum, dotProduct, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hI : Integrable (fun x : Fin p → ℝ => ∏ i, Real.exp (c * ‖x i‖ ^ 2)) (gaussVec p 1) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (c * ‖t‖ ^ 2)) fun _ => hint
  simp only [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun x => prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussVec, integral_fintype_prod_eq_prod (f := fun _ t => Real.exp (c * ‖t‖ ^ 2)), prod_const,
    card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (le_max_right _ _) _

/-- Scaling a standard Gaussian vector. -/
lemma map_smul_gaussVec (p : ℕ) (v : ℝ≥0) :
    MeasurePreserving (fun x : Fin p → ℝ => √(v : ℝ) • x) (gaussVec p 1) (gaussVec p v) := by
  have h : MeasurePreserving (fun x : ℝ => √(v : ℝ) * x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  exact measurePreserving_pi (fun _ : Fin p => gaussianReal 0 1) (fun _ => gaussianReal 0 v)
    fun _ => h

/-- A tail bound for `‖x‖²`. -/
lemma tail_gaussVec {c C : ℝ} (hc : 0 < c) {p : ℕ}
    (hC : ∫⁻ x, ENNReal.ofReal (Real.exp (c * (x ⬝ᵥ x))) ∂gaussVec p 1 ≤ ENNReal.ofReal (C ^ p))
    {v' v : ℝ≥0} (hv : v' ≤ v) (hv0 : 0 < v) (a : ℝ) :
    gaussVec p v' {x | a ^ 2 ≤ x ⬝ᵥ x} ≤ ENNReal.ofReal (C ^ p * Real.exp (-(c * a ^ 2 / v))) := by
  have hms : MeasurableSet {x : Fin p → ℝ | a ^ 2 ≤ x ⬝ᵥ x} :=
    measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
  rw [← (map_smul_gaussVec p v').measure_preimage hms.nullMeasurableSet]
  have hv0' : (0 : ℝ) < v := hv0
  have hpos := Real.exp_pos (c * a ^ 2 / v)
  have hmk := meas_ge_le_lintegral_div (μ := gaussVec p 1)
    (f := fun x => ENNReal.ofReal (Real.exp (c * (x ⬝ᵥ x)))) (by unfold dotProduct; fun_prop)
    (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
  refine (measure_mono fun x hx => ?_).trans (hmk.trans ?_)
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      at hx ⊢
    rw [← mul_assoc, Real.mul_self_sqrt v'.coe_nonneg] at hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ hv0', mul_comm]
    exact hx.trans (mul_le_mul_of_nonneg_right hv (dot_self_nonneg x))
  · refine ENNReal.div_le_of_le_mul (hC.trans ?_)
    rw [← ENNReal.ofReal_mul' hpos.le, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one]

/-- **Lemma A.1**, for a matrix with independent `N(0, v)` entries. -/
lemma gaussMat_opNorm_le {c C : ℝ} (hc : 0 < c)
    (hC : ∫⁻ x, ENNReal.ofReal (Real.exp (c * (x ⬝ᵥ x))) ∂gaussVec m 1 ≤ ENNReal.ofReal (C ^ m))
    {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    gaussMat m k v {G | ¬ ∀ x, nrm (G *ᵥ x) ≤ 2 * a * nrm x}
      ≤ 5 ^ k * ENNReal.ofReal (C ^ m * Real.exp (-(c * a ^ 2 / v))) := by
  obtain ⟨N, hcard, hN1, hN⟩ := exists_net k
  have hsub : {G : Matrix (Fin m) (Fin k) ℝ | ¬ ∀ x, nrm (G *ᵥ x) ≤ 2 * a * nrm x}
      ⊆ ⋃ y ∈ N, (fun G : Matrix (Fin m) (Fin k) ℝ => G *ᵥ WithLp.ofLp y) ⁻¹' {x | a ^ 2 ≤ x ⬝ᵥ x} := by
    intro G hG
    by_contra hcon
    refine hG fun x => nrm_mulVec_le_of_net G hN (fun y hy => ?_) x
    simp only [Set.mem_iUnion, not_exists] at hcon
    have h := hcon y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at h
    rw [nrm, Real.sqrt_le_left ha]
    exact h.le
  have hms : MeasurableSet {x : Fin m → ℝ | a ^ 2 ≤ x ⬝ᵥ x} :=
    measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hb : ∀ y ∈ N, gaussMat m k v ((fun G : Matrix (Fin m) (Fin k) ℝ => G *ᵥ WithLp.ofLp y) ⁻¹'
      {x | a ^ 2 ≤ x ⬝ᵥ x}) ≤ ENNReal.ofReal (C ^ m * Real.exp (-(c * a ^ 2 / v))) := by
    intro y hy
    rw [(measurePreserving_mulVec (WithLp.ofLp y) v).measure_preimage hms.nullMeasurableSet]
    refine tail_gaussVec hc hC ?_ hv a
    have hy1 : WithLp.ofLp y ⬝ᵥ WithLp.ofLp y ≤ 1 := by
      have h1 := hN1 y hy
      have h2 := nrm_eq (WithLp.ofLp y)
      have h3 : nrm (WithLp.ofLp y) ≤ 1 := h2.trans_le h1
      rw [← nrm_sq]
      exact pow_le_one₀ (nrm_nonneg _) h3
    have : (WithLp.ofLp y ⬝ᵥ WithLp.ofLp y).toNNReal ≤ 1 := Real.toNNReal_le_one.2 hy1
    calc v * (WithLp.ofLp y ⬝ᵥ WithLp.ofLp y).toNNReal ≤ v * 1 := by gcongr
      _ = v := mul_one v
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hcard

/-- Gaussian matrices with sides of order `n` and entry variance of order `1/n` have bounded
operator norm, with probability tending to one. -/
theorem gaussMat_opNorm_tendsto {p k : ℕ → ℕ} {v : ℕ → ℝ≥0} {κ : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ κ * n) (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ κ * n)
    (hv : ∀ᶠ n : ℕ in atTop, 0 < v n ∧ (v n : ℝ) * n ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun n => gaussMat (p n) (k n) (v n)
      {G | ¬ ∀ x, nrm (G *ᵥ x) ≤ C * nrm x}) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC1, hC⟩ := exists_exp_sq
  have hκ : 0 < κ := by
    obtain ⟨n, h1, h2⟩ := ((hv.and (eventually_gt_atTop 0)).exists)
    have hn : (0 : ℝ) < n := by exact_mod_cast h2
    have hvn : (0 : ℝ) < v n := h1.1
    exact (mul_pos hvn hn).trans_le h1.2
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  set b : ℝ := κ * (κ * (Real.log 5 + Real.log C) + 1) / c with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨2 * √b, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hp, hk, hv, eventually_gt_atTop 0] with n hp hk hv hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvn : (0 : ℝ) < v n := hv.1
  refine (gaussMat_opNorm_le hc (hC _) hv.1 (Real.sqrt_nonneg b)).trans ?_
  have h5 : (5 : ℝ≥0∞) ^ k n = ENNReal.ofReal (Real.exp (k n * Real.log 5)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hCp : C ^ p n = Real.exp (p n * Real.log C) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [h5, hCp, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [Real.sq_sqrt hb0]
  have h1 : (κ * (Real.log 5 + Real.log C) + 1) * n ≤ c * b / v n := by
    rw [le_div_iff₀ hvn]
    have : c * b = κ * (κ * (Real.log 5 + Real.log C) + 1) := by rw [hb]; field_simp
    rw [this]
    calc (κ * (Real.log 5 + Real.log C) + 1) * n * v n
        = (κ * (Real.log 5 + Real.log C) + 1) * (v n * n) := by ring
      _ ≤ (κ * (Real.log 5 + Real.log C) + 1) * κ := by gcongr; exact hv.2
      _ = _ := by ring
  have h2 : (k n : ℝ) * Real.log 5 ≤ κ * n * Real.log 5 := by gcongr
  have h3 : (p n : ℝ) * Real.log C ≤ κ * n * Real.log C := by gcongr
  nlinarith

end NeuronStat
