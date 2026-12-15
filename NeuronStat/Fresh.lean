import NeuronStat.Gaussian

/-!
# Fresh matrices

A Gaussian matrix `M` is fresh at some stage of the computation if everything computed so far is
independent of it. Here this is expressed by a map `S` that replaces `M` by an independent copy and
keeps the law of the whole sample. A quantity is known if `S` does not change it. The two facts used
again and again are, for a known vector `y`:

* `M y` is asymptotically orthogonal to every known vector (`Fresh.inner`);
* `‖M y‖²` concentrates, also when restricted to a known set of coordinates (`Fresh.normSq`).
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped NNReal ENNReal Topology

namespace NeuronStat

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m k : ℕ → ℕ}

/-- The number of active gates. -/
noncomputable def cnt {m : ℕ} (a : Fin m → ℝ) : ℝ := ∑ i, if 0 < a i then (1 : ℝ) else 0

lemma cnt_one (m : ℕ) : cnt (fun _ : Fin m => (1 : ℝ)) = m := by simp [cnt]

lemma gate_one {m : ℕ} (b : Fin m → ℝ) : gate (fun _ => (1 : ℝ)) b = b := by
  ext i; simp [gate]

lemma measurable_cnt {m : ℕ} : Measurable (cnt : (Fin m → ℝ) → ℝ) := by
  unfold cnt
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const

lemma measurable_dot {α : Type*} [MeasurableSpace α] {m : ℕ} {x y : α → Fin m → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable fun ω => x ω ⬝ᵥ y ω := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hx).mul ((measurable_pi_apply i).comp hy)

lemma measurable_smul_vec {α : Type*} [MeasurableSpace α] {m : ℕ} {r : α → ℝ}
    {y : α → Fin m → ℝ} (hr : Measurable r) (hy : Measurable y) : Measurable fun ω => r ω • y ω :=
  Measurable.of_eval fun i => hr.mul ((measurable_pi_apply i).comp hy)

lemma measurable_mulVec {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {M : α → Matrix (Fin m) (Fin k) ℝ} {y : α → Fin k → ℝ}
    (hM : Measurable M) (hy : Measurable y) : Measurable fun ω => M ω *ᵥ y ω :=
  Measurable.of_eval fun i => measurable_dot ((measurable_pi_apply i).comp hM) hy

lemma measurable_gate_one {α : Type*} [MeasurableSpace α] {m : ℕ} {a : α → Fin m → ℝ}
    (ha : Measurable a) (i : Fin m) : Measurable fun ω => if 0 < a ω i then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply i).comp ha))
    measurable_const measurable_const

lemma measurable_fluct {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {M : α → Matrix (Fin m) (Fin k) ℝ} {y : α → Fin k → ℝ} {a : α → Fin m → ℝ}
    (hM : Measurable M) (hy : Measurable y) (ha : Measurable a) (v c : ℝ) :
    Measurable fun ω => (∑ i, (if 0 < a ω i then (1 : ℝ) else 0)
      * ((M ω *ᵥ y ω) i ^ 2 - v * (y ω ⬝ᵥ y ω))) / c :=
  (Finset.measurable_sum _ fun i _ => (measurable_gate_one ha i).mul
    ((((measurable_pi_apply i).comp (measurable_mulVec hM hy)).pow_const 2).sub
      ((measurable_dot hy hy).const_mul v))).div_const c

lemma measurable_sum_comp {α : Type*} [MeasurableSpace α] {m : ℕ} {x : α → Fin m → ℝ}
    (hx : Measurable x) {f : ℝ → ℝ} (hf : Measurable f) (E c : ℝ) :
    Measurable fun ω => (∑ i, (1 : ℝ) * (f (x ω i) - E)) / c :=
  (Finset.measurable_sum _ fun i _ =>
    ((hf.comp ((measurable_pi_apply i).comp hx)).sub_const E).const_mul 1).div_const c

/-- Expanding a square. -/
lemma dot_add_smul_self {m : ℕ} (u v : Fin m → ℝ) (c : ℝ) :
    (u + c • v) ⬝ᵥ (u + c • v) = u ⬝ᵥ u + 2 * c * (v ⬝ᵥ u) + c ^ 2 * (v ⬝ᵥ v) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u v]
  ring

/-- Scaling inside a second moment. -/
lemma lintegral_sq_div {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) {c V : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal V) :
    ∫⁻ x, ENNReal.ofReal ((f x / c) ^ 2) ∂μ ≤ ENNReal.ofReal (V / c ^ 2) := by
  have h0 : (0 : ℝ) ≤ 1 / c ^ 2 := by positivity
  have e : ∀ x, ENNReal.ofReal ((f x / c) ^ 2)
      = ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal (f x ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul h0]; congr 1; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul h0]; congr 1; ring

/-- `1/n → 0` along the sequence of spaces. -/
lemma tendsto_inv_width : Tendsto (fun s : Σ n, Ω n => (1 : ℝ) / s.1) (whp P) (𝓝 0) :=
  tendsto_whp_det tendsto_one_div_atTop_nhds_zero_nat

/-- A random vector that is measurable at every width. -/
def MeasV (y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) : Prop :=
  ∀ n, @Measurable (Ω n) (Fin (m n) → ℝ) _ _ fun ω => y ⟨n, ω⟩

/-- A random vector that does not change when the ingredient handled by `S` is replaced. -/
def Known {G : ℕ → Type*} (S : ∀ n, Ω n × G n → Ω n) (y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) :
    Prop :=
  ∀ n ω g, (y ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) = y ⟨n, ω⟩

/-! ## Fresh matrices -/

/-- `M` is a Gaussian matrix with entry variance `v`, and `S n (ω, G)` is the outcome `ω` with `M`
replaced by the independent copy `G`. -/
structure Fresh (P : ∀ n, Measure (Ω n)) (M : ∀ s : Σ n, Ω n, Matrix (Fin (m s.1)) (Fin (k s.1)) ℝ)
    (v : ℕ → ℝ≥0) (S : ∀ n, Ω n × Matrix (Fin (m n)) (Fin (k n)) ℝ → Ω n) : Prop where
  pres : ∀ n, MeasurePreserving (S n) ((P n).prod (gaussMat (m n) (k n) (v n))) (P n)
  get : ∀ n ω G, (M ⟨n, S n (ω, G)⟩ : Matrix (Fin (m n)) (Fin (k n)) ℝ) = G
  meas : ∀ n, @Measurable (Ω n) (Matrix (Fin (m n)) (Fin (k n)) ℝ) _ _ fun ω => M ⟨n, ω⟩

/-- The same for the transposed matrix. -/
lemma Fresh.transpose {M : ∀ s : Σ n, Ω n, Matrix (Fin (m s.1)) (Fin (k s.1)) ℝ} {v : ℕ → ℝ≥0}
    {S : ∀ n, Ω n × Matrix (Fin (m n)) (Fin (k n)) ℝ → Ω n} [∀ n, SFinite (P n)]
    (h : Fresh P M v S) :
    Fresh (m := k) (k := m) P (fun s => (M s)ᵀ) v (fun n w => S n (w.1, w.2ᵀ)) where
  pres n := (h.pres n).comp ((MeasurePreserving.id (P n)).prod (measurePreserving_transpose (v n)))
  get n ω G := by rw [h.get, Matrix.transpose_transpose]
  meas n := (measurePreserving_transpose (v n)).measurable.comp (h.meas n)

omit [∀ n, MeasurableSpace (Ω n)] in
lemma Known.transpose {l : ℕ → ℕ} {S : ∀ n, Ω n × Matrix (Fin (m n)) (Fin (k n)) ℝ → Ω n}
    {y : ∀ s : Σ n, Ω n, Fin (l s.1) → ℝ} (h : Known S y) :
    Known (G := fun n => Matrix (Fin (k n)) (Fin (m n)) ℝ) (fun n w => S n (w.1, w.2ᵀ)) y :=
  fun n ω G => h n ω Gᵀ

section fresh

variable [∀ n, IsProbabilityMeasure (P n)]
  {M : ∀ s : Σ n, Ω n, Matrix (Fin (m s.1)) (Fin (k s.1)) ℝ} {v : ℕ → ℝ≥0}
  {S : ∀ n, Ω n × Matrix (Fin (m n)) (Fin (k n)) ℝ → Ω n}
  {y : ∀ s : Σ n, Ω n, Fin (k s.1) → ℝ} {t a : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} {c c' : ℝ}

/-- A fresh matrix sends a known vector to one that is asymptotically orthogonal to every known
vector. -/
theorem Fresh.inner (h : Fresh P M v S)
    (hy : Known S y) (ht : Known S t) (hym : MeasV y) (htm : MeasV t)
    (hy2 : Tendsto (fun s => (v s.1 : ℝ) * (y s ⬝ᵥ y s)) (whp P) (𝓝 c))
    (ht2 : Tendsto (fun s => (t s ⬝ᵥ t s) / s.1) (whp P) (𝓝 c')) :
    Tendsto (fun s => ((M s *ᵥ y s) ⬝ᵥ t s) / s.1) (whp P) (𝓝 0) := by
  refine tendsto_zero_of_resample h.pres
    (V := fun s => (v s.1 : ℝ) * (y s ⬝ᵥ y s) * (t s ⬝ᵥ t s) / (s.1 : ℝ) ^ 2)
    (fun n => (measurable_dot (measurable_mulVec (h.meas n) (hym n)) (htm n)).div_const (n : ℝ))
    (fun n ω => ?_) ?_
  · simp only [h.get, hy n, ht n]
    exact lintegral_sq_div _ _ (lintegral_dot_sq (v n) (y ⟨n, ω⟩) (t ⟨n, ω⟩)).le
  · have := (hy2.mul ht2).mul (tendsto_inv_width (P := P))
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    ring

/-- The squared norm of a fresh matrix applied to a known vector, over a known set of coordinates. -/
theorem Fresh.normSq (h : Fresh P M v S)
    (hy : Known S y) (ha : Known S a) (hym : MeasV y) (ham : MeasV a)
    (hy2 : Tendsto (fun s => (v s.1 : ℝ) * (y s ⬝ᵥ y s)) (whp P) (𝓝 c))
    (ha2 : Tendsto (fun s => cnt (a s) / s.1) (whp P) (𝓝 c')) :
    Tendsto (fun s => (gate (a s) (M s *ᵥ y s) ⬝ᵥ gate (a s) (M s *ᵥ y s)) / s.1) (whp P)
      (𝓝 (c * c')) := by
  -- the fluctuation
  have hX : Tendsto (fun s => (∑ i, (if 0 < a s i then (1 : ℝ) else 0)
      * ((M s *ᵥ y s) i ^ 2 - v s.1 * (y s ⬝ᵥ y s))) / s.1) (whp P) (𝓝 0) := by
    refine tendsto_zero_of_resample h.pres
      (V := fun s => ((v s.1 : ℝ) * (y s ⬝ᵥ y s)) ^ 2 * varSq * cnt (a s) / (s.1 : ℝ) ^ 2)
      (fun n => measurable_fluct (h.meas n) (hym n) (ham n) (v n) n) (fun n ω => ?_) ?_
    · simp only [h.get, hy n, ha n]
      refine lintegral_sq_div _ _ ((lintegral_normSq_sq (v n) (y ⟨n, ω⟩) _).trans_le ?_)
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      congr 1
      exact sum_congr rfl fun i _ => by split_ifs <;> norm_num
    · have := (((hy2.pow 2).mul_const varSq).mul ha2).mul (tendsto_inv_width (P := P))
      rw [mul_zero] at this
      refine this.congr fun s => ?_
      ring
  have := hX.add (hy2.mul ha2)
  rw [zero_add] at this
  refine this.congr fun s => ?_
  have e : gate (a s) (M s *ᵥ y s) ⬝ᵥ gate (a s) (M s *ᵥ y s)
      = (∑ i, (if 0 < a s i then (1 : ℝ) else 0) * ((M s *ᵥ y s) i ^ 2 - v s.1 * (y s ⬝ᵥ y s)))
        + (v s.1 * (y s ⬝ᵥ y s)) * cnt (a s) := by
    rw [cnt, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [gate]; split_ifs <;> ring
  rw [e]; ring

/-- The squared norm of a fresh matrix applied to a known vector. -/
theorem Fresh.normSq_full (h : Fresh P M v S)
    (hy : Known S y) (hym : MeasV y)
    (hy2 : Tendsto (fun s => (v s.1 : ℝ) * (y s ⬝ᵥ y s)) (whp P) (𝓝 c))
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c')) :
    Tendsto (fun s => ((M s *ᵥ y s) ⬝ᵥ (M s *ᵥ y s)) / s.1) (whp P) (𝓝 (c * c')) := by
  have hone : MeasV (Ω := Ω) (m := m) fun _ _ => (1 : ℝ) := fun n =>
    (measurable_const : Measurable fun _ : Ω n => fun _ : Fin (m n) => (1 : ℝ))
  have := h.normSq (a := fun s _ => 1) hy (fun _ _ _ => rfl) hym hone hy2
    (by simpa only [cnt_one] using tendsto_whp_det hm)
  simpa only [gate_one] using this

end fresh

/-! ## Fresh vectors: the law of large numbers -/

/-- `x` is a Gaussian vector with independent `N(0, v)` entries, and `S n (ω, g)` is the outcome `ω`
with `x` replaced by the independent copy `g`. -/
structure FreshVec (P : ∀ n, Measure (Ω n)) (x : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) (v : ℕ → ℝ≥0)
    (S : ∀ n, Ω n × (Fin (m n) → ℝ) → Ω n) : Prop where
  pres : ∀ n, MeasurePreserving (S n) ((P n).prod (gaussVec (m n) (v n))) (P n)
  get : ∀ n ω g, (x ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) = g
  meas : MeasV x

/-- Weak law of large numbers for `∑ᵢ f(xᵢ) / m` with standard Gaussian `xᵢ`. -/
theorem FreshVec.lln [∀ n, IsProbabilityMeasure (P n)] {x : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ}
    {S : ∀ n, Ω n × (Fin (m n) → ℝ) → Ω n} (h : FreshVec P x (fun _ => 1) S) {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hfm : Measurable f) (hm : Tendsto m atTop atTop) :
    Tendsto (fun s => (∑ i, f (x s i)) / m s.1) (whp P) (𝓝 (∫ t, f t ∂gaussianReal 0 1)) := by
  set E := ∫ t, f t ∂gaussianReal 0 1 with hE
  have hm' : Tendsto (fun n => (1 : ℝ) / m n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hm
  have hX : Tendsto (fun s => (∑ i, (1 : ℝ) * (f (x s i) - E)) / m s.1) (whp P) (𝓝 0) := by
    refine tendsto_zero_of_resample h.pres
      (V := fun s => Var[f; gaussianReal 0 1] * ∑ _i : Fin (m s.1), (1 : ℝ) ^ 2 / (m s.1 : ℝ) ^ 2)
      (fun n => measurable_sum_comp (h.meas n) hfm E (m n)) (fun n ω => ?_) ?_
    · simp only [h.get]
      refine (lintegral_sq_div _ _ (lintegral_sq_sum hf fun _ : Fin (m n) => (1 : ℝ)).le).trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [← sum_div, mul_div_assoc]
    · have := (tendsto_whp_det (P := P) hm').const_mul Var[f; gaussianReal 0 1]
      rw [mul_zero] at this
      refine this.congr fun s => ?_
      simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_ne (m s.1 : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
  have := hX.add_const E
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_whp_det (hm.eventually_gt_atTop 0)] with s hs
  have : (m s.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- If `f(t) + f(-t) = g(t)` then `E f(Z) = E g(Z) / 2`. -/
lemma integral_half {f g : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    (hfg : ∀ᵐ t ∂gaussianReal 0 1, f t + f (-t) = g t) :
    ∫ t, f t ∂gaussianReal 0 1 = (∫ t, g t ∂gaussianReal 0 1) / 2 := by
  have hmp : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hneg : ∫ t, f (-t) ∂gaussianReal 0 1 = ∫ t, f t ∂gaussianReal 0 1 :=
    hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hf' : Integrable (fun t => f (-t)) (gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable hf
  rw [← integral_congr_ae hfg, integral_add hf hf', hneg]
  ring

/-- `Pr(Z > 0) = 1/2`. -/
lemma integral_gate : ∫ t, (if 0 < t then (1 : ℝ) else 0) ∂gaussianReal 0 1 = 1 / 2 := by
  have hi : Integrable (fun t : ℝ => if 0 < t then (1 : ℝ) else 0) (gaussianReal 0 1) := by
    refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (Measurable.ite
      (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)) ?_
    exact Filter.Eventually.of_forall fun t => by split_ifs <;> simp
  rw [integral_half (g := fun _ => 1) hi]
  · simp
  · have : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rw [ae_iff]
      simp
    filter_upwards [this] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [h, h.le]
    · simp [h, h.le]

/-- `E[ReLU(Z)²] = 1/2`. -/
lemma integral_relu_sq : ∫ t, (max t 0) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hi : Integrable (fun t : ℝ => (max t 0) ^ 2) (gaussianReal 0 1) := by
    refine ((memLp_sq 1).integrable one_le_two).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total t 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg t]
    · rw [max_eq_left h]
  rw [integral_half (g := fun t => t ^ 2) hi, integral_sq_gaussianReal]
  · simp
  · refine Filter.Eventually.of_forall fun t => ?_
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- The first two limits in (22), and the normalized length of a Gaussian vector. -/
theorem FreshVec.limits [∀ n, IsProbabilityMeasure (P n)] {x : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ}
    {S : ∀ n, Ω n × (Fin (m n) → ℝ) → Ω n} (h : FreshVec P x (fun _ => 1) S)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun s => cnt (x s) / m s.1) (whp P) (𝓝 (1 / 2))
      ∧ Tendsto (fun s => (relu (x s) ⬝ᵥ relu (x s)) / m s.1) (whp P) (𝓝 (1 / 2))
      ∧ Tendsto (fun s => (x s ⬝ᵥ x s) / m s.1) (whp P) (𝓝 1) := by
  have hg : Measurable fun t : ℝ => if 0 < t then (1 : ℝ) else 0 := Measurable.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  have hg2 : MemLp (fun t : ℝ => if 0 < t then (1 : ℝ) else 0) 2 (gaussianReal 0 1) :=
    MemLp.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by split_ifs <;> simp)
  have hr : Measurable fun t : ℝ => (max t 0) ^ 2 := by fun_prop
  have hr2 : MemLp (fun t : ℝ => (max t 0) ^ 2) 2 (gaussianReal 0 1) := by
    refine (memLp_sq 1).mono hr.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total t 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg t]
    · rw [max_eq_left h]
  have h1 := h.lln hg2 hg hm
  have h2 := h.lln hr2 hr hm
  have h3 := h.lln (memLp_sq 1) (by fun_prop) hm
  rw [integral_gate] at h1
  rw [integral_relu_sq] at h2
  rw [integral_sq_gaussianReal] at h3
  refine ⟨h1, h2.congr fun s => ?_, h3.congr fun s => ?_⟩
  · congr 1
    exact sum_congr rfl fun i _ => by simp only [relu]; ring
  · congr 1
    exact sum_congr rfl fun i _ => by ring

end NeuronStat
