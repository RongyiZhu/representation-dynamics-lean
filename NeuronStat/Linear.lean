import NeuronStat.Fresh
import NeuronStat.Backward

/-!
# Signals that are linear in the readout

The readout `w = √n V` is independent of the hidden weights. Every backward vector and every response
is a linear function of `w` whose operator norm is bounded with probability tending to one
(`LinBdd`). Such a vector has bounded RMS, and it is asymptotically orthogonal to every vector that
does not depend on `w`. This is what makes it possible to replace the LayerNorm Jacobian `J(x)` by
the scalar `1/σ(x)` (`small_jacobian`): the two differ by the projection onto the span of `1` and
`LN(x)`, and neither direction depends on `w`.

`S n (ω, g)` is the outcome `ω` with the readout replaced by `g`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## Second moment of a linear functional -/

/-- If `|φ g| ≤ c ‖g‖` for a linear functional `φ`, then `E φ(g)² ≤ c²` for a standard Gaussian. -/
lemma lintegral_linear_sq {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : IsLinearMap ℝ φ) {c : ℝ}
    (h : ∀ g, |φ g| ≤ c * nrm g) :
    ∫⁻ g, ENNReal.ofReal (φ g ^ 2) ∂gaussVec k 1 ≤ ENNReal.ofReal (c ^ 2) := by
  set e : Fin k → ℝ := fun i => φ fun j => if i = j then 1 else 0 with he
  have hrep : ∀ g, φ g = ∑ i, e i * g i := fun g => by
    have := LinearMap.pi_apply_eq_sum_univ (hφ.mk' φ) g
    simp only [IsLinearMap.mk'_apply, smul_eq_mul] at this
    rw [this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hee : nrm e ^ 2 ≤ c * nrm e := by
    have h1 : φ e = e ⬝ᵥ e := hrep e
    rw [nrm_sq, ← h1]
    exact (le_abs_self _).trans (h e)
  have hle : e ⬝ᵥ e ≤ c ^ 2 := by
    rw [← nrm_sq]
    rcases (nrm_nonneg e).eq_or_lt with h0 | h0
    · rw [← h0]; nlinarith [sq_nonneg c]
    · have : nrm e ≤ c := by nlinarith
      nlinarith
  have hid : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h2 := lintegral_sq_sum (μ := gaussianReal 0 1) hid e
  have h3 : ∫ t, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have h4 : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by simp
  simp only [h3, h4, sub_zero, one_mul] at h2
  simp only [hrep]
  refine (le_of_eq h2).trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hle))
  exact sum_congr rfl fun i _ => sq (e i)

/-! ## Vectors with vanishing RMS, bounded operators, bounded linear functions of the readout -/

section linear

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m k r : ℕ → ℕ}
  {S : ∀ n, Ω n × (Fin n → ℝ) → Ω n}

/-- `‖y‖₂ / √n → 0` in probability. -/
def Small (P : ∀ n, Measure (Ω n)) (y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) : Prop :=
  Tendsto (fun s => nrm (y s) / √(s.1 : ℝ)) (whp P) (𝓝 0)

/-- `‖y‖₂ ≤ C √n` with probability tending to one. -/
def RmsBdd (P : ∀ n, Measure (Ω n)) (y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in whp P, nrm (y s) ≤ C * √(s.1 : ℝ)

/-- A linear operator that does not depend on the readout and has bounded norm, with probability
tending to one. -/
structure OpBdd (P : ∀ n, Measure (Ω n)) (S : ∀ n, Ω n × (Fin n → ℝ) → Ω n)
    (T : ∀ s : Σ n, Ω n, (Fin (k s.1) → ℝ) → (Fin (m s.1) → ℝ)) : Prop where
  lin : ∀ s, IsLinearMap ℝ (T s)
  known : ∀ n ω g v, (T ⟨n, S n (ω, g)⟩ v : Fin (m n) → ℝ) = T ⟨n, ω⟩ v
  meas : ∀ y, MeasV (m := k) y → MeasV (m := m) fun s => T s (y s)
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in whp P, ∀ v, nrm (T s v) ≤ C * nrm v

/-- A linear function of the readout whose operator norm is bounded with probability tending to
one. -/
structure LinBdd (P : ∀ n, Measure (Ω n)) (S : ∀ n, Ω n × (Fin n → ℝ) → Ω n)
    (y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ) : Prop where
  lin : ∀ n ω, @IsLinearMap ℝ (Fin n → ℝ) (Fin (m n) → ℝ) _ _ _ _ _ fun g => y ⟨n, S n (ω, g)⟩
  meas : MeasV y
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : Σ n, Ω n in whp P, ∀ g : Fin s.1 → ℝ,
    nrm (y ⟨s.1, S s.1 (s.2, g)⟩ : Fin (m s.1) → ℝ) ≤ C * nrm g

lemma Small.add {y y' : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} (h : Small P y) (h' : Small P y') :
    Small P fun s => y s + y' s := by
  have := Tendsto.add h h'
  rw [add_zero] at this
  refine squeeze_zero (fun s => div_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _)) (fun s => ?_) this
  rw [← add_div]
  exact div_le_div_of_nonneg_right (nrm_add_le _ _) (Real.sqrt_nonneg _)

lemma small_zero : Small P fun s : Σ n, Ω n => (0 : Fin (m s.1) → ℝ) := by
  refine tendsto_const_nhds.congr fun s => ?_
  rw [nrm_zero, zero_div]

/-- A bounded operator preserves vanishing RMS. -/
lemma OpBdd.small {T : ∀ s : Σ n, Ω n, (Fin (k s.1) → ℝ) → (Fin (m s.1) → ℝ)} (hT : OpBdd P S T)
    {y : ∀ s : Σ n, Ω n, Fin (k s.1) → ℝ} (h : Small P y) : Small P fun s => T s (y s) := by
  obtain ⟨C, -, hC⟩ := hT.bdd
  have := Tendsto.const_mul C h
  rw [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun s =>
    div_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _)) ?_ this
  filter_upwards [hC] with s hs
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hs _) (Real.sqrt_nonneg _)

lemma OpBdd.comp {T : ∀ s : Σ n, Ω n, (Fin (k s.1) → ℝ) → (Fin (m s.1) → ℝ)}
    {T' : ∀ s : Σ n, Ω n, (Fin (r s.1) → ℝ) → (Fin (k s.1) → ℝ)} (hT : OpBdd P S T)
    (hT' : OpBdd P S T') : OpBdd P S fun s v => T s (T' s v) where
  lin s := ((hT.lin s).mk' _ ∘ₗ (hT'.lin s).mk' _).isLinear
  known n ω g v := by rw [hT'.known, hT.known]
  meas y hy := hT.meas _ (hT'.meas y hy)
  bdd := by
    obtain ⟨C, hC0, hC⟩ := hT.bdd
    obtain ⟨C', hC0', hC'⟩ := hT'.bdd
    refine ⟨C * C', mul_nonneg hC0 hC0', ?_⟩
    filter_upwards [hC, hC'] with s hs hs' v
    calc nrm (T s (T' s v)) ≤ C * nrm (T' s v) := hs _
      _ ≤ C * (C' * nrm v) := mul_le_mul_of_nonneg_left (hs' v) hC0
      _ = C * C' * nrm v := by ring

/-- A bounded operator applied to a bounded linear function of the readout. -/
lemma OpBdd.apply {T : ∀ s : Σ n, Ω n, (Fin (k s.1) → ℝ) → (Fin (m s.1) → ℝ)} (hT : OpBdd P S T)
    {y : ∀ s : Σ n, Ω n, Fin (k s.1) → ℝ} (hy : LinBdd P S y) : LinBdd P S fun s => T s (y s) where
  lin n ω := by
    have h1 := ((hT.lin ⟨n, ω⟩).mk' _ ∘ₗ (hy.lin n ω).mk' _).isLinear
    have e : (fun g : Fin n → ℝ => (T ⟨n, S n (ω, g)⟩ (y ⟨n, S n (ω, g)⟩) : Fin (m n) → ℝ))
        = fun g => T ⟨n, ω⟩ (y ⟨n, S n (ω, g)⟩) := funext fun g => hT.known n ω g _
    rw [e]; exact h1
  meas := hT.meas y hy.meas
  bdd := by
    obtain ⟨C, hC0, hC⟩ := hT.bdd
    obtain ⟨C', hC0', hC'⟩ := hy.bdd
    refine ⟨C * C', mul_nonneg hC0 hC0', ?_⟩
    filter_upwards [hC, hC'] with s hs hs' g
    rw [hT.known]
    calc nrm (T s (y ⟨s.1, S s.1 (s.2, g)⟩)) ≤ C * nrm (y ⟨s.1, S s.1 (s.2, g)⟩) := hs _
      _ ≤ C * (C' * nrm g) := mul_le_mul_of_nonneg_left (hs' g) hC0
      _ = C * C' * nrm g := by ring

lemma LinBdd.add {y y' : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} (h : LinBdd P S y) (h' : LinBdd P S y') :
    LinBdd P S fun s => y s + y' s where
  lin n ω := ((h.lin n ω).mk' _ + (h'.lin n ω).mk' _).isLinear
  meas n := (h.meas n).add (h'.meas n)
  bdd := by
    obtain ⟨C, hC0, hC⟩ := h.bdd
    obtain ⟨C', hC0', hC'⟩ := h'.bdd
    refine ⟨C + C', add_nonneg hC0 hC0', ?_⟩
    filter_upwards [hC, hC'] with s hs hs' g
    calc _ ≤ _ := nrm_add_le _ _
      _ ≤ C * nrm g + C' * nrm g := add_le_add (hs g) (hs' g)
      _ = (C + C') * nrm g := by ring

lemma linBdd_zero : LinBdd P S fun s : Σ n, Ω n => (0 : Fin (m s.1) → ℝ) where
  lin n ω := (0 : (Fin n → ℝ) →ₗ[ℝ] (Fin (m n) → ℝ)).isLinear
  meas n := (measurable_const : Measurable fun _ : Ω n => (0 : Fin (m n) → ℝ))
  bdd := ⟨0, le_rfl, Eventually.of_forall fun s g => by rw [nrm_zero, zero_mul]⟩

section readout

variable {w : ∀ s : Σ n, Ω n, Fin s.1 → ℝ}

/-- The readout itself. -/
lemma linBdd_readout (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S) :
    LinBdd (m := fun n => n) P S w where
  lin n ω := by
    have e : (fun g : Fin n → ℝ => (w ⟨n, S n (ω, g)⟩ : Fin n → ℝ)) = fun g => g :=
      funext fun g => hw.get n ω g
    rw [e]; exact LinearMap.id.isLinear
  meas := hw.meas
  bdd := ⟨1, zero_le_one, Eventually.of_forall fun s g => by
    rw [hw.get s.1 s.2 g, one_mul]⟩

variable [∀ n, IsProbabilityMeasure (P n)]

/-- The readout has bounded RMS. -/
lemma rmsBdd_readout (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S) :
    RmsBdd (m := fun n => n) P w := by
  refine ⟨2, zero_le_two, ?_⟩
  filter_upwards [((hw.limits tendsto_id).2.2).eventually (gt_mem_nhds (show (1 : ℝ) < 4 by norm_num)),
    eventually_whp_det (eventually_gt_atTop 0)] with s hs hn
  have hn' : (0 : ℝ) < s.1 := by exact_mod_cast hn
  have h1 : w s ⬝ᵥ w s ≤ 4 * s.1 := by
    have := (div_lt_iff₀ hn').1 hs
    exact this.le
  rw [nrm]
  calc √(w s ⬝ᵥ w s) ≤ √(4 * s.1) := Real.sqrt_le_sqrt h1
    _ = 2 * √s.1 := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- Bounded linear functions of the readout have bounded RMS. -/
lemma LinBdd.rmsBdd (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S)
    (hS : ∀ s : Σ n, Ω n, S s.1 (s.2, w s) = s.2) {y : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ}
    (hy : LinBdd P S y) : RmsBdd P y := by
  obtain ⟨C, hC0, hC⟩ := hy.bdd
  obtain ⟨C', hC0', hC'⟩ := rmsBdd_readout hw
  refine ⟨C * C', mul_nonneg hC0 hC0', ?_⟩
  filter_upwards [hC, hC'] with s hs hs'
  have h := hs (w s)
  rw [hS s] at h
  calc nrm (y s) ≤ C * nrm (w s) := h
    _ ≤ C * (C' * √s.1) := mul_le_mul_of_nonneg_left hs' hC0
    _ = C * C' * √s.1 := by ring

/-- A bounded linear function of the readout is asymptotically orthogonal to every vector that does
not depend on the readout. -/
theorem LinBdd.inner (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S)
    {y t : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} (hy : LinBdd P S y) (ht : Known S t) (htm : MeasV t)
    (htb : RmsBdd P t) : Tendsto (fun s => (t s ⬝ᵥ y s) / s.1) (whp P) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hy.bdd
  obtain ⟨C', hC0', hC'⟩ := htb
  refine tendsto_zero_of_resample' hw.pres
    (fun n => (measurable_dot (htm n) (hy.meas n)).div_const (n : ℝ)) fun ε hε => ?_
  have hlim : Tendsto (fun s : Σ n, Ω n => (C' * C) ^ 2 * (1 / (s.1 : ℝ))) (whp P) (𝓝 0) := by
    have := (tendsto_inv_width (P := P)).const_mul ((C' * C) ^ 2)
    rwa [mul_zero] at this
  filter_upwards [hC, hC', hlim.eventually (gt_mem_nhds hε),
    eventually_whp_det (eventually_gt_atTop 0)] with s hs hs' hsε hn
  have hn' : (0 : ℝ) < s.1 := by exact_mod_cast hn
  obtain ⟨n, ω⟩ := s
  simp only at hs hs' hsε hn hn' ⊢
  have hφ : IsLinearMap ℝ fun g : Fin n → ℝ => (t ⟨n, ω⟩ : Fin (m n) → ℝ) ⬝ᵥ y ⟨n, S n (ω, g)⟩ :=
    { map_add := fun g g' => by rw [(hy.lin n ω).map_add, dotProduct_add]
      map_smul := fun c g => by rw [(hy.lin n ω).map_smul, dotProduct_smul] }
  have hb : ∀ g : Fin n → ℝ, |(t ⟨n, ω⟩ : Fin (m n) → ℝ) ⬝ᵥ y ⟨n, S n (ω, g)⟩|
      ≤ C' * √n * C * nrm g := fun g => by
    calc _ ≤ nrm (t ⟨n, ω⟩) * nrm (y ⟨n, S n (ω, g)⟩ : Fin (m n) → ℝ) := abs_dot_le _ _
      _ ≤ (C' * √n) * (C * nrm g) := mul_le_mul hs' (hs g) (nrm_nonneg _) (by positivity)
      _ = C' * √n * C * nrm g := by ring
  simp only [ht n ω]
  refine (lintegral_sq_div _ _ (lintegral_linear_sq hφ hb)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (le_of_eq ?_) hsε.le
  rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
  field_simp

end readout

end linear

/-! ## The LayerNorm Jacobian against the scalar `1/σ` -/

section jacobian

variable {n : ℕ}

lemma measurable_LN {α : Type*} [MeasurableSpace α] {x : α → Fin n → ℝ} (hx : Measurable x) :
    Measurable fun ω => LN (x ω) := by
  have h : Measurable (LN : (Fin n → ℝ) → Fin n → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    simp only [LN, sigma, center, dotProduct]
    fun_prop
  exact h.comp hx

lemma measurable_sigma {α : Type*} [MeasurableSpace α] {x : α → Fin n → ℝ} (hx : Measurable x) :
    Measurable fun ω => sigma (x ω) := by
  have h : Measurable (sigma : (Fin n → ℝ) → ℝ) := by
    unfold sigma center dotProduct
    fun_prop
  exact h.comp hx

lemma measurable_center {α : Type*} [MeasurableSpace α] {x : α → Fin n → ℝ} (hx : Measurable x) :
    Measurable fun ω => center (x ω) := by
  have h : Measurable (center : (Fin n → ℝ) → Fin n → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    simp only [center]
    fun_prop
  exact h.comp hx

lemma measurable_J {α : Type*} [MeasurableSpace α] {x v : α → Fin n → ℝ} (hx : Measurable x)
    (hv : Measurable v) : Measurable fun ω => J (x ω) (v ω) := by
  refine Measurable.of_eval fun i => ?_
  simp only [J]
  exact (((measurable_pi_apply i).comp (measurable_center hv)).sub
    ((((measurable_pi_apply i).comp (measurable_LN hx)).mul
      (measurable_dot (measurable_LN hx) hv)).div_const _)).div (measurable_sigma hx)

lemma sigma_nonneg (x : Fin n → ℝ) : 0 ≤ sigma x := Real.sqrt_nonneg _

lemma nrm_LN_le (x : Fin n → ℝ) : nrm (LN x) ≤ √(n : ℝ) := by
  rcases (sigma_nonneg x).eq_or_lt with h | h
  · have : LN x = 0 := by ext i; simp [LN, ← h]
    rw [this, nrm_zero]; positivity
  · rw [nrm, LN_dot_self h]

lemma nrm_ones : nrm (fun _ : Fin n => (1 : ℝ)) = √(n : ℝ) := by simp [nrm, dotProduct]

/-- (16): `J(x) v` is `v / σ` minus its components along `1` and `LN(x)`. -/
lemma J_eq (x v : Fin n → ℝ) :
    J x v = (sigma x)⁻¹ • (v - (((fun _ => 1) ⬝ᵥ v) / n) • (fun _ => 1)
      - ((LN x ⬝ᵥ v) / n) • LN x) := by
  ext i
  simp only [J, center, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one, one_mul]
  ring

/-- The error of the scalar replacement on one vector. -/
lemma nrm_J_sub_le (x v : Fin n → ℝ) (c : ℝ) :
    nrm (J x v - c • v) ≤ |(sigma x)⁻¹ - c| * nrm v
      + |(sigma x)⁻¹| * ((|((fun _ => 1) ⬝ᵥ v) / n| + |(LN x ⬝ᵥ v) / n|) * √(n : ℝ)) := by
  have e : J x v - c • v = ((sigma x)⁻¹ - c) • v + (-(sigma x)⁻¹) •
      ((((fun _ => 1) ⬝ᵥ v) / n) • (fun _ => 1) + ((LN x ⬝ᵥ v) / n) • LN x) := by
    rw [J_eq]; module
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_smul, nrm_smul, abs_neg]
  gcongr
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_smul, nrm_smul, nrm_ones, add_mul]
  gcongr
  exact nrm_LN_le x

end jacobian

/-! ## Bounded operators -/

section operators

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m k : ℕ → ℕ}
  {S : ∀ n, Ω n × (Fin n → ℝ) → Ω n}

lemma nrm_gate_le {m : ℕ} (a v : Fin m → ℝ) : nrm (gate a v) ≤ nrm v := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  simp only [gate]
  split_ifs
  · exact le_rfl
  · simpa using mul_self_nonneg (v i)

lemma gate_smul {m : ℕ} (a v : Fin m → ℝ) (c : ℝ) : gate a (c • v) = c • gate a v := by
  ext i; simp only [gate, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The gate. -/
lemma opBdd_gate {a : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} (hk : Known S a) (hm : MeasV a) :
    OpBdd (k := m) P S fun s v => gate (a s) v where
  lin s := ⟨gate_add _, fun c v => gate_smul _ _ _⟩
  known n ω g v := by rw [hk n ω g]
  meas y hy n := measurable_gate (hm n) (hy n)
  bdd := ⟨1, zero_le_one, Eventually.of_forall fun s v => by rw [one_mul]; exact nrm_gate_le _ _⟩

/-- A matrix. -/
lemma opBdd_mulVec {M : ∀ s : Σ n, Ω n, Matrix (Fin (m s.1)) (Fin (k s.1)) ℝ}
    (hk : ∀ n ω g, (M ⟨n, S n (ω, g)⟩ : Matrix (Fin (m n)) (Fin (k n)) ℝ) = M ⟨n, ω⟩)
    (hm : ∀ n, @Measurable (Ω n) (Matrix (Fin (m n)) (Fin (k n)) ℝ) _ _ fun ω => M ⟨n, ω⟩)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in whp P, ∀ v, nrm (M s *ᵥ v) ≤ C * nrm v) :
    OpBdd P S fun s v => M s *ᵥ v where
  lin s := ⟨mulVec_add _, fun c v => mulVec_smul _ _ _⟩
  known n ω g v := by rw [hk n ω g]
  meas y hy n := measurable_mulVec (hm n) (hy n)
  bdd := hb

/-- A scalar. -/
lemma opBdd_smul {c : (Σ n, Ω n) → ℝ} (hk : ∀ n ω g, c ⟨n, S n (ω, g)⟩ = c ⟨n, ω⟩)
    (hm : ∀ n, Measurable fun ω => c ⟨n, ω⟩) {c₀ : ℝ} (hc : Tendsto c (whp P) (𝓝 c₀)) :
    OpBdd (m := m) (k := m) P S fun s v => c s • v where
  lin s := ⟨fun v w => smul_add _ _ _, fun r v => smul_comm _ _ _⟩
  known n ω g v := by rw [hk n ω g]
  meas y hy n := measurable_smul_vec (hm n) (hy n)
  bdd := by
    refine ⟨|c₀| + 1, by positivity, ?_⟩
    filter_upwards [hc.abs.eventually (gt_mem_nhds (lt_add_one |c₀|))] with s hs v
    rw [nrm_smul]
    exact mul_le_mul_of_nonneg_right hs.le (nrm_nonneg _)

/-- The exact Jacobian of LayerNorm. -/
lemma opBdd_jacobian {x : ∀ s : Σ n, Ω n, Fin s.1 → ℝ} (hk : Known (m := fun n => n) S x)
    (hm : MeasV (m := fun n => n) x) {c : ℝ} (hc : 0 < c)
    (hσ : Tendsto (fun s => sigma (x s)) (whp P) (𝓝 c)) :
    OpBdd (m := fun n => n) (k := fun n => n) P S fun s v => J (x s) v where
  lin s := ⟨J_add _, fun c v => J_smul _ _ _⟩
  known n ω g v := by rw [hk n ω g]
  meas y hy n := measurable_J (hm n) (hy n)
  bdd := by
    refine ⟨2 / c, by positivity, ?_⟩
    filter_upwards [hσ.eventually (lt_mem_nhds (half_lt_self hc))] with s hs v
    have h0 : 0 < sigma (x s) := (half_pos hc).trans hs
    calc nrm (J (x s) v) ≤ √((v ⬝ᵥ v) / sigma (x s) ^ 2) := Real.sqrt_le_sqrt (J_norm_le h0 v)
      _ = nrm v / sigma (x s) := by
        rw [Real.sqrt_div (dot_self_nonneg v), Real.sqrt_sq h0.le, nrm]
      _ ≤ nrm v / (c / 2) := by
        exact div_le_div_of_nonneg_left (nrm_nonneg _) (half_pos hc) hs.le
      _ = 2 / c * nrm v := by field_simp

/-- A bound for a matrix also holds for its transpose. -/
lemma nrm_transpose_le {m k : ℕ} {G : Matrix (Fin m) (Fin k) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, nrm (G *ᵥ v) ≤ C * nrm v) (v : Fin m → ℝ) : nrm (Gᵀ *ᵥ v) ≤ C * nrm v := by
  have h1 : nrm (Gᵀ *ᵥ v) ^ 2 ≤ C * nrm (Gᵀ *ᵥ v) * nrm v := by
    have e : (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) = (G *ᵥ (Gᵀ *ᵥ v)) ⬝ᵥ v := by
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [nrm_sq, e]
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := abs_dot_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (h _) (nrm_nonneg _)
  rcases (nrm_nonneg (Gᵀ *ᵥ v)).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hC (nrm_nonneg _)
  · nlinarith

end operators

/-! ## Lemma 3.5, Step 1: the scalar replacement is accurate on functions of the readout -/

section replacement

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {S : ∀ n, Ω n × (Fin n → ℝ) → Ω n}
  {w : ∀ s : Σ n, Ω n, Fin s.1 → ℝ}

/-- `J(x) y` loses nothing but the factor `1/σ`: the components along `1` and `LN(x)` vanish. -/
lemma inner_removed (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S)
    {x y : ∀ s : Σ n, Ω n, Fin s.1 → ℝ} (hk : Known (m := fun n => n) S x)
    (hm : MeasV (m := fun n => n) x) (hy : LinBdd (m := fun n => n) P S y) :
    Tendsto (fun s : Σ n, Ω n => ((fun _ : Fin s.1 => (1 : ℝ)) ⬝ᵥ y s) / s.1) (whp P) (𝓝 0)
      ∧ Tendsto (fun s : Σ n, Ω n => (LN (x s) ⬝ᵥ y s) / s.1) (whp P) (𝓝 0) := by
  have k1 : Known (m := fun n => n) S fun s _ => (1 : ℝ) := fun _ _ _ => rfl
  have m1 : MeasV (Ω := Ω) (m := fun n => n) fun _ _ => (1 : ℝ) := fun n =>
    (measurable_const : Measurable fun _ : Ω n => fun _ : Fin n => (1 : ℝ))
  have b1 : RmsBdd (m := fun n => n) P fun s _ => (1 : ℝ) :=
    ⟨1, zero_le_one, Eventually.of_forall fun s => by rw [nrm_ones, one_mul]⟩
  have k2 : Known (m := fun n => n) S fun s => LN (x s) := fun n ω g => congrArg LN (hk n ω g)
  have m2 : MeasV (m := fun n => n) fun s => LN (x s) := fun n => measurable_LN (hm n)
  have b2 : RmsBdd (m := fun n => n) P fun s => LN (x s) :=
    ⟨1, zero_le_one, Eventually.of_forall fun s => by rw [one_mul]; exact nrm_LN_le _⟩
  exact ⟨LinBdd.inner (m := fun n => n) hw hy k1 m1 b1,
    LinBdd.inner (m := fun n => n) hw hy k2 m2 b2⟩

/-- **Lemma 3.5, Steps 1, 3, 4.** On bounded linear functions of the readout, `J(x)` may be replaced
by the limit of `1/σ(x)`. -/
theorem small_jacobian (hw : FreshVec (m := fun n => n) P w (fun _ => 1) S)
    (hS : ∀ s : Σ n, Ω n, S s.1 (s.2, w s) = s.2) {x y : ∀ s : Σ n, Ω n, Fin s.1 → ℝ}
    (hk : Known (m := fun n => n) S x) (hm : MeasV (m := fun n => n) x) {c : ℝ} (hc : 0 < c)
    (hσ : Tendsto (fun s => sigma (x s)) (whp P) (𝓝 c)) (hy : LinBdd (m := fun n => n) P S y) :
    Small (m := fun n => n) P fun s => J (x s) (y s) - c⁻¹ • y s := by
  obtain ⟨C, hC0, hC⟩ := LinBdd.rmsBdd (m := fun n => n) hw hS hy
  obtain ⟨h1, h2⟩ := inner_removed hw hk hm hy
  have hinv : Tendsto (fun s => (sigma (x s))⁻¹) (whp P) (𝓝 c⁻¹) := hσ.inv₀ hc.ne'
  have h3 := ((hinv.sub_const c⁻¹).abs.mul_const C).add (hinv.abs.mul (h1.abs.add h2.abs))
  rw [sub_self, abs_zero, zero_mul, add_zero, mul_zero, add_zero] at h3
  unfold Small
  refine squeeze_zero' (Eventually.of_forall fun s =>
    div_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _)) ?_ h3
  filter_upwards [hC, eventually_whp_det (eventually_gt_atTop 0)] with s hs hn
  have hn' : (0 : ℝ) < √(s.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_iff₀ hn']
  refine (nrm_J_sub_le _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_left hs (abs_nonneg ((sigma (x s))⁻¹ - c⁻¹))
  linarith

end replacement

end NeuronStat
