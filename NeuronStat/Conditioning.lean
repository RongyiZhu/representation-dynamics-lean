import NeuronStat.Identities

/-!
# Lemma 4.1: conditioning on the backward pass

The post says: given `Bᵀ y = b`, the matrix `B` can be generated as `y bᵀ / ‖y‖² + Π_y^⊥ G` with a
fresh `G`. Here this is an equality of joint laws, with no conditional distributions. `B` and `G`
are drawn independently, and the pair `(Bᵀ y, B)` has the same law as
`(Bᵀ y, y (Bᵀ y)ᵀ / ‖y‖² + Π_y^⊥ G)`.

The reason is that for a projection `P` the map `(B, G) ↦ (P B + (1-P) G, (1-P) B + P G)` is
orthogonal, so it preserves the law of two independent Gaussian matrices.

Instead of selecting active coordinates with `P^l` we keep full matrices and apply the gate as a
mask. Restricted to the active rows and columns the formulas are those of (30).
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal Matrix.Norms.Elementwise

namespace NeuronStat

variable {m k n d L : ℕ}

/-- The law of an `m × k` matrix with independent `N(0, v)` entries. -/
noncomputable def gaussMat (m k : ℕ) (v : ℝ≥0) : Measure (Matrix (Fin m) (Fin k) ℝ) :=
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 v

instance (v : ℝ≥0) : IsProbabilityMeasure (gaussMat m k v) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin k => gaussianReal 0 v))

/-! ## The projection onto a vector -/

/-- `y yᵀ / ‖y‖²`, the projection onto `y`. It is `0` when `y = 0`. -/
noncomputable def proj (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (y ⬝ᵥ y)⁻¹ • vecMulVec y y

lemma proj_transpose (y : Fin m → ℝ) : (proj y)ᵀ = proj y := by
  ext i j; simp [proj, vecMulVec_apply, mul_comm]

lemma proj_mulVec (y x : Fin m → ℝ) : proj y *ᵥ x = ((y ⬝ᵥ y)⁻¹ * (y ⬝ᵥ x)) • y := by
  ext i
  rw [proj, smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

lemma proj_mulVec_self (y : Fin m → ℝ) : proj y *ᵥ y = y := by
  rw [proj_mulVec]
  by_cases h : y ⬝ᵥ y = 0
  · rw [dotProduct_self_eq_zero.1 h, smul_zero]
  · rw [inv_mul_cancel₀ h, one_smul]

/-- `P B = y (Bᵀ y)ᵀ / ‖y‖²`, the first term of (29). -/
lemma proj_mul (y : Fin m → ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    proj y * B = (y ⬝ᵥ y)⁻¹ • vecMulVec y (Bᵀ *ᵥ y) := by
  rw [proj, Matrix.smul_mul, vecMulVec_mul, mulVec_transpose]

lemma proj_mul_self (y : Fin m → ℝ) : proj y * proj y = proj y := by
  have h : (proj y)ᵀ *ᵥ y = y := by rw [proj_transpose, proj_mulVec_self]
  rw [proj_mul, h]; rfl

lemma proj_apply (y : Fin m → ℝ) (i j : Fin m) :
    proj y i j = (∑ l, y l * y l)⁻¹ * (y i * y j) := rfl

lemma measurable_proj_apply (i j : Fin m) : Measurable fun y : Fin m → ℝ => proj y i j := by
  simp only [proj_apply]
  fun_prop

/-! ## The Gaussian law is invariant under the rotation of a pair -/

/-- A linear functional on matrices is the Frobenius pairing with the matrix of its values on the
standard basis. -/
lemma dual_eq_trace (ℓ : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ] ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    ℓ B = (Bᵀ * Matrix.of fun i j => ℓ (single i j 1)).trace := by
  have hs : ∀ i j, ℓ (single i j (B i j)) = B i j * ℓ (single i j 1) := fun i j => by
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [matrix_eq_sum_single B]
  simp only [map_sum, hs]
  rw [sum_comm]
  rfl

/-- The characteristic function of `gaussMat`. -/
lemma charFunDual_gaussMat (v : ℝ≥0) (ℓ : StrongDual ℝ (Matrix (Fin m) (Fin k) ℝ)) :
    charFunDual (gaussMat m k v) ℓ
      = Complex.exp (-(v * ∑ i, ∑ j, ℓ (single i j 1) ^ 2 : ℝ) / 2) := by
  have h1 : charFunDual (gaussMat m k v) ℓ = ∏ i : Fin m, ∏ j : Fin k,
      charFunDual (gaussianReal 0 v)
        (((ℓ : StrongDual ℝ (Fin m → Fin k → ℝ)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin m => Fin k → ℝ) i)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j)) := by
    refine (charFunDual_pi (E := fun _ : Fin m => Fin k → ℝ)
      (ℓ : StrongDual ℝ (Fin m → Fin k → ℝ))).trans ?_
    exact prod_congr rfl fun i _ => charFunDual_pi (E := fun _ : Fin k => ℝ) _
  have h2 : ∀ g : StrongDual ℝ ℝ, charFunDual (gaussianReal 0 v) g
      = Complex.exp (-(v * g 1 ^ 2 : ℝ) / 2) := by
    intro g
    have hg : ∀ x, g x = g 1 * x := fun x => by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [charFunDual_eq_charFun_map_one]
    have : (g : ℝ → ℝ) = fun x => g 1 * x := funext hg
    rw [this, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp
    ring
  have h3 : ∀ i j, ((ℓ : StrongDual ℝ (Fin m → Fin k → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin m => Fin k → ℝ) i)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j) 1 = ℓ (single i j 1) := by
    intro i j
    change ℓ (Pi.single i (Pi.single j 1)) = _
    congr 1
    ext i' j'
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
  rw [h1]
  simp only [h2, h3, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, sum_neg_distrib, neg_div]

/-- The rotation `(B, G) ↦ (P B + (1-P) G, (1-P) B + P G)`. -/
def rot (P : Matrix (Fin m) (Fin m) ℝ)
    (w : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ :=
  (P * w.1 + (1 - P) * w.2, (1 - P) * w.1 + P * w.2)

/-- `rot P` as a continuous linear map. -/
noncomputable def rotL (P : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) →L[ℝ]
      (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := rot P
      map_add' := fun x y => by
        simp only [rot, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Prod.mk_add_mk]
        congr 1 <;> abel
      map_smul' := fun c x => by
        simp [rot, Prod.smul_mk, smul_add] }

lemma rotL_apply (P : Matrix (Fin m) (Fin m) ℝ)
    (w : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) : rotL P w = rot P w := rfl

/-- The rotation is orthogonal for the Frobenius norm. -/
lemma rot_gram {P : Matrix (Fin m) (Fin m) ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    (X Y : Matrix (Fin m) (Fin k) ℝ) :
    (P * X + (1 - P) * Y)ᵀ * (P * X + (1 - P) * Y)
      + ((1 - P) * X + P * Y)ᵀ * ((1 - P) * X + P * Y) = Xᵀ * X + Yᵀ * Y := by
  have hQs : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hs]
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have hPQ : P * (1 - P) = 0 := by simp [Matrix.mul_sub, hi]
  have hQP : (1 - P) * P = 0 := by simp [Matrix.sub_mul, hi]
  have e1 : (P * X + (1 - P) * Y)ᵀ * (P * X + (1 - P) * Y)
      = Xᵀ * ((P * P) * X) + Xᵀ * ((P * (1 - P)) * Y)
        + (Yᵀ * (((1 - P) * P) * X) + Yᵀ * (((1 - P) * (1 - P)) * Y)) := by
    rw [transpose_add, transpose_mul, transpose_mul, hs, hQs, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  have e2 : ((1 - P) * X + P * Y)ᵀ * ((1 - P) * X + P * Y)
      = Xᵀ * (((1 - P) * (1 - P)) * X) + Xᵀ * (((1 - P) * P) * Y)
        + (Yᵀ * ((P * (1 - P)) * X) + Yᵀ * ((P * P) * Y)) := by
    rw [transpose_add, transpose_mul, transpose_mul, hs, hQs, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  have hsplit : ∀ Z : Matrix (Fin m) (Fin k) ℝ, (1 - P) * Z = Z - P * Z := fun Z => by
    rw [Matrix.sub_mul, Matrix.one_mul]
  rw [e1, e2, hi, hQ, hPQ, hQP]
  simp only [Matrix.zero_mul, Matrix.mul_zero, hsplit, Matrix.mul_sub]
  abel

/-- **The law of two independent Gaussian matrices is invariant under `rot P`.** -/
theorem measurePreserving_rot {P : Matrix (Fin m) (Fin m) ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    (v : ℝ≥0) : MeasurePreserving (rot (k := k) P)
      ((gaussMat m k v).prod (gaussMat m k v)) ((gaussMat m k v).prod (gaussMat m k v)) := by
  refine ⟨Continuous.measurable (α := (Fin m → Fin k → ℝ) × (Fin m → Fin k → ℝ))
    (γ := (Fin m → Fin k → ℝ) × (Fin m → Fin k → ℝ)) (rotL P).continuous, ?_⟩
  change ((gaussMat m k v).prod (gaussMat m k v)).map (rotL P) = _
  have hfin : IsFiniteMeasure (((gaussMat m k v).prod (gaussMat m k v)).map (rotL P)) :=
    inferInstance
  have hfin' : IsFiniteMeasure ((gaussMat m k v).prod (gaussMat m k v)) := inferInstance
  refine @Measure.ext_of_charFunDual ((Fin m → Fin k → ℝ) × (Fin m → Fin k → ℝ)) _ _ _ _ _ _
    _ _ hfin hfin'
    (funext fun (ℓ : StrongDual ℝ (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ)) => ?_)
  have hmap : charFunDual (((gaussMat m k v).prod (gaussMat m k v)).map (rotL P)) ℓ
      = charFunDual ((gaussMat m k v).prod (gaussMat m k v)) (ℓ.comp (rotL P)) :=
    charFunDual_map (E := (Fin m → Fin k → ℝ) × (Fin m → Fin k → ℝ))
      (F := (Fin m → Fin k → ℝ) × (Fin m → Fin k → ℝ)) (rotL P) ℓ
  have hprod : ∀ ℓ' : StrongDual ℝ (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ),
      charFunDual ((gaussMat m k v).prod (gaussMat m k v)) ℓ'
        = charFunDual (gaussMat m k v) (ℓ'.comp (.inl ℝ _ _))
          * charFunDual (gaussMat m k v) (ℓ'.comp (.inr ℝ _ _)) := fun ℓ' => charFunDual_prod ℓ'
  refine hmap.trans (((hprod _).trans ?_).trans (hprod ℓ).symm)
  refine (congrArg₂ (· * ·) (charFunDual_gaussMat v _) (charFunDual_gaussMat v _)).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) (charFunDual_gaussMat v _) (charFunDual_gaussMat v _)).symm)
  simp only [← Complex.exp_add]
  congr 1
  -- the matrices of the two halves of `ℓ`
  set X : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j => ℓ (single i j 1, 0) with hX
  set Y : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j => ℓ (0, single i j 1) with hY
  have hl1 : ∀ B, ℓ (B, 0) = (Bᵀ * X).trace := fun B =>
    dual_eq_trace ((ℓ.comp (.inl ℝ _ _) : StrongDual ℝ _) : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ] ℝ) B
  have hl2 : ∀ B, ℓ (0, B) = (Bᵀ * Y).trace := fun B =>
    dual_eq_trace ((ℓ.comp (.inr ℝ _ _) : StrongDual ℝ _) : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ] ℝ) B
  have hl : ∀ B C, ℓ (B, C) = (Bᵀ * X).trace + (Cᵀ * Y).trace := fun B C => by
    rw [← hl1, ← hl2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hentry : ∀ (Z : Matrix (Fin m) (Fin k) ℝ) i j, ((single i j (1 : ℝ))ᵀ * Z).trace = Z i j := by
    intro Z i j
    rw [transpose_single, trace_single_mul, one_smul]
  have hQs : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hs]
  have hcomp1 : ∀ i j, ℓ (rot P (single i j 1, 0)) = (P * X + (1 - P) * Y : Matrix (Fin m) (Fin k) ℝ) i j := by
    intro i j
    simp only [rot, Matrix.mul_zero, add_zero]
    rw [hl, transpose_mul, transpose_mul, hs, hQs, Matrix.mul_assoc, Matrix.mul_assoc, hentry,
      hentry, Matrix.add_apply]
  have hcomp2 : ∀ i j, ℓ (rot P (0, single i j 1)) = ((1 - P) * X + P * Y : Matrix (Fin m) (Fin k) ℝ) i j := by
    intro i j
    simp only [rot, Matrix.mul_zero, zero_add]
    rw [hl, transpose_mul, transpose_mul, hs, hQs, Matrix.mul_assoc, Matrix.mul_assoc, hentry,
      hentry, Matrix.add_apply]
  have hsq : ∀ Z : Matrix (Fin m) (Fin k) ℝ, ∑ i, ∑ j, Z i j ^ 2 = (Zᵀ * Z).trace := by
    intro Z
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact sum_comm
  have main : (∑ i, ∑ j, ℓ (rot P (single i j 1, 0)) ^ 2)
      + (∑ i, ∑ j, ℓ (rot P (0, single i j 1)) ^ 2)
      = (∑ i, ∑ j, ℓ (single i j 1, 0) ^ 2) + (∑ i, ∑ j, ℓ (0, single i j 1) ^ 2) := by
    simp only [hcomp1, hcomp2, hsq, ← trace_add]
    rw [rot_gram hs hi, trace_add, ← hsq X, ← hsq Y]
    rfl
  have main' := congrArg (fun r : ℝ => (-(v * r : ℝ) / 2 : ℂ)) main
  simp only [mul_add, neg_add, add_div, Complex.ofReal_add] at main'
  exact main'

/-! ## Lemma 4.1(a) -/

/-- The right side of (29): `y (Bᵀ y)ᵀ / ‖y‖² + Π_y^⊥ G`. -/
noncomputable def resample (y : Fin m → ℝ) (B G : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  (y ⬝ᵥ y)⁻¹ • vecMulVec y (Bᵀ *ᵥ y) + (1 - proj y) * G

lemma resample_eq_rot (y : Fin m → ℝ) (B G : Matrix (Fin m) (Fin k) ℝ) :
    resample y B G = (rot (proj y) (B, G)).1 := by
  rw [resample, rot, proj_mul]

/-- Resampling does not change the observation: `B̂ᵀ y = Bᵀ y`. -/
lemma resample_transpose_mulVec (y : Fin m → ℝ) (B G : Matrix (Fin m) (Fin k) ℝ) :
    (resample y B G)ᵀ *ᵥ y = Bᵀ *ᵥ y := by
  have h0 : (1 - proj y) *ᵥ y = 0 := by rw [sub_mulVec, one_mulVec, proj_mulVec_self, sub_self]
  rw [resample, ← proj_mul, transpose_add, transpose_mul, transpose_mul, transpose_sub,
    transpose_one, proj_transpose, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h0,
    proj_mulVec_self, mulVec_zero, add_zero]

/-- **Lemma 4.1(a)**. Let `B` and `G` be independent Gaussian matrices, both independent of a
history `h`, and let `y` depend on `h`. Then `(h, Bᵀ y, B)` has the same joint law as
`(h, Bᵀ y, y (Bᵀ y)ᵀ / ‖y‖² + Π_y^⊥ G)`. The vector `y` may vanish: then nothing is observed and the
right side is just `G`. -/
theorem conditioning {H : Type*} [MeasurableSpace H] (ν : Measure H) [SFinite ν]
    {y : H → Fin m → ℝ} (hy : Measurable y) (v : ℝ≥0) :
    (ν.prod (gaussMat m k v)).map (fun w => (w.1, w.2ᵀ *ᵥ y w.1, w.2))
      = (ν.prod ((gaussMat m k v).prod (gaussMat m k v))).map
          (fun w => (w.1, w.2.1ᵀ *ᵥ y w.1, resample (y w.1) w.2.1 w.2.2)) := by
  -- measurability
  have hobs : Measurable fun w : H × Matrix (Fin m) (Fin k) ℝ => (w.1, w.2ᵀ *ᵥ y w.1, w.2) := by
    refine measurable_fst.prodMk (Measurable.prodMk ?_ measurable_snd)
    refine Measurable.of_eval fun j => ?_
    simp only [mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun w : H × Matrix (Fin m) (Fin k) ℝ => w.2 i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have h2 : Measurable fun w : H × Matrix (Fin m) (Fin k) ℝ => y w.1 i :=
      (measurable_pi_apply i).comp (hy.comp measurable_fst)
    exact h1.mul h2
  have hres : Measurable fun w : H × (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) =>
      (w.1, resample (y w.1) w.2.1 w.2.2) := by
    refine measurable_fst.prodMk ?_
    simp only [resample, ← proj_mul]
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply]
    have hPe : ∀ i l, Measurable fun w :
        H × (Matrix (Fin m) (Fin k) ℝ × Matrix (Fin m) (Fin k) ℝ) => proj (y w.1) i l :=
      fun i l => (measurable_proj_apply i l).comp (hy.comp measurable_fst)
    refine (Finset.measurable_sum _ fun l _ => (hPe i l).mul ?_).add
      (Finset.measurable_sum _ fun l _ => ((hPe i l).const_sub _).mul ?_)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply l).comp
        (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply l).comp
        (measurable_snd.comp measurable_snd))
  -- it is enough to compare the laws of `(h, B)` and `(h, B̂)`
  have hmarg : (ν.prod ((gaussMat m k v).prod (gaussMat m k v))).map
      (fun w => (w.1, resample (y w.1) w.2.1 w.2.2)) = ν.prod (gaussMat m k v) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hres hs, Measure.prod_apply (hres hs), Measure.prod_apply hs]
    refine lintegral_congr fun h => ?_
    have hmp := measurePreserving_rot (k := k) (proj_transpose (y h)) (proj_mul_self (y h)) v
    have hfst := (measurePreserving_fst (μ := gaussMat m k v) (ν := gaussMat m k v)).comp hmp
    rw [← hfst.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet]
    congr 1
    ext w
    simp [resample_eq_rot]
  rw [← hmarg, Measure.map_map hobs hres]
  congr 1
  funext w
  simp [resample_transpose_mulVec]

end NeuronStat
