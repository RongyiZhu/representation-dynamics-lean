import NeuronStat.Response
import NeuronStat.Linear

/-!
# Lemma 3.5: the reduced recursions are accurate

`Draw.Ye`, `Draw.ke` and `Draw.ze` are the exact signals `Y^l`, `k^l` and `z^l`, written with the
draws of Lemma 3.3: they contain the true LayerNorm Jacobians. They are linear functions of the
readout with bounded operator norm, so `small_jacobian` applies to each of them, and the differences
from the reduced signals vanish in RMS.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## Operator norm of a fresh matrix -/

section freshop

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m k : ℕ → ℕ}
  {M : ∀ s : Σ n, Ω n, Matrix (Fin (m s.1)) (Fin (k s.1)) ℝ} {v : ℕ → ℝ≥0}
  {S : ∀ n, Ω n × Matrix (Fin (m n)) (Fin (k n)) ℝ → Ω n}

/-- The law of a fresh matrix. -/
lemma Fresh.law (h : Fresh P M v S) (n : ℕ) :
    @MeasurePreserving (Ω n) (Matrix (Fin (m n)) (Fin (k n)) ℝ) _ _ (fun ω => M ⟨n, ω⟩) (P n)
      (gaussMat (m n) (k n) (v n)) := by
  refine ⟨h.meas n, ?_⟩
  have e : (fun ω => (M ⟨n, ω⟩ : Matrix (Fin (m n)) (Fin (k n)) ℝ)) ∘ S n = Prod.snd :=
    funext fun p => h.get n p.1 p.2
  conv_lhs => rw [← (h.pres n).map_eq]
  rw [Measure.map_map (h.meas n) (h.pres n).measurable, e]
  exact measurePreserving_snd.map_eq

/-- **Lemma A.1** for a fresh matrix. -/
lemma Fresh.opNorm (h : Fresh P M v S) {κ : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ κ * n) (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ κ * n)
    (hv : ∀ᶠ n : ℕ in atTop, 0 < v n ∧ (v n : ℝ) * n ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in whp P, ∀ x, nrm (M s *ᵥ x) ≤ C * nrm x := by
  obtain ⟨C, hC0, hC⟩ := gaussMat_opNorm_tendsto hp hk hv
  refine ⟨C, hC0, ?_⟩
  rw [eventually_whp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => zero_le)
    fun n => ?_
  have hle := Measure.le_map_apply (μ := P n) (h.law n).measurable.aemeasurable
    {G : Matrix (Fin (m n)) (Fin (k n)) ℝ | ¬ ∀ x, nrm (G *ᵥ x) ≤ C * nrm x}
  rw [(h.law n).map_eq] at hle
  exact hle

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- From a small difference to equal limits of the squared RMS. -/
lemma Small.transfer {y y' : ∀ s : Σ n, Ω n, Fin (m s.1) → ℝ} (h : Small P fun s => y s - y' s)
    {c : ℝ} (hc : 0 ≤ c) (h' : Tendsto (fun s => (y' s ⬝ᵥ y' s) / s.1) (whp P) (𝓝 c)) :
    Tendsto (fun s => (y s ⬝ᵥ y s) / s.1) (whp P) (𝓝 c) := by
  have h1 : Tendsto (fun s => nrm (y' s) / √(s.1 : ℝ)) (whp P) (𝓝 (√c)) :=
    h'.sqrt.congr fun s => by rw [Real.sqrt_div (dot_self_nonneg _), nrm]
  have h2 : Tendsto (fun s => nrm (y s) / √(s.1 : ℝ) - nrm (y' s) / √(s.1 : ℝ)) (whp P) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_) h
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg (s.1 : ℝ))]
    exact div_le_div_of_nonneg_right (abs_nrm_sub_le _ _) (Real.sqrt_nonneg _)
  have h3 := (h2.add h1).pow 2
  rw [zero_add, Real.sq_sqrt hc] at h3
  refine h3.congr fun s => ?_
  rw [sub_add_cancel, div_pow, nrm_sq, Real.sq_sqrt (Nat.cast_nonneg _)]

end freshop

/-! ## The last limit in (23) -/

lemma center_dot_self {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (center x ⬝ᵥ center x) / n = (x ⬝ᵥ x) / n - ((x ⬝ᵥ fun _ => 1) / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : center x ⬝ᵥ x = x ⬝ᵥ x - (x ⬝ᵥ fun _ => 1) ^ 2 / n := by
    simp only [center, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum, mul_one]
    ring
  rw [center_dot_center hn, e]
  field_simp

section sigma

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

/-- **Lemma 3.2(ii)**, last limit in (23): `σ_l → √q_l`. -/
theorem sigma_limit (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    {x0 : ∀ n, Fin n → ℝ} (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => sigma (xs (x0 s.1) s.2.a s.2.B l)) (whp (lawSeq d L))
      (𝓝 (√(q q0 l))) := by
  obtain ⟨i1, i2⟩ := forward_limits hρ hd h1 h2 hl
  have h := (i2.sub (i1.pow 2)).sqrt
  rw [zero_pow two_ne_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_whp_det (eventually_gt_atTop 0)] with s hs
  rw [sigma, center_dot_self hs]

end sigma

/-! ## The exact signals on the draws -/

namespace Draw

variable {n d L : ℕ}

/-- `(W̄^{l,1})ᵀ E^l (W^{l,2})ᵀ v`. -/
noncomputable def opU (ω : Draw n d L) (j : Fin L) (v : Fin n → ℝ) : Fin n → ℝ :=
  (ω.A j)ᵀ *ᵥ gate (ω.a j) ((ω.B j)ᵀ *ᵥ v)

/-- `W^{l,2} E^l W̄^{l,1} v`. -/
noncomputable def opV (ω : Draw n d L) (j : Fin L) (v : Fin n → ℝ) : Fin n → ℝ :=
  ω.B j *ᵥ gate (ω.a j) (ω.A j *ᵥ v)

/-- `W^{l,2} E^l (W^{l,2})ᵀ v`. -/
noncomputable def opR (ω : Draw n d L) (j : Fin L) (v : Fin n → ℝ) : Fin n → ℝ :=
  ω.B j *ᵥ gate (ω.a j) ((ω.B j)ᵀ *ᵥ v)

/-- The exact `Y^{L-j}`: the selected form of (18). -/
noncomputable def Ye (x0 : Fin n → ℝ) (ω : Draw n d L) : ℕ → Fin n → ℝ
  | 0 => J (xs x0 ω.a ω.B L) ω.w
  | j + 1 => if h : j < L then
      Ye x0 ω j + J (xs x0 ω.a ω.B (L - j - 1)) (ω.opU ⟨j, h⟩ (Ye x0 ω j))
    else Ye x0 ω j

/-- The exact `k^l` for `l = L - j`. -/
noncomputable def ke (x0 : Fin n → ℝ) (ω : Draw n d L) (j : Fin L) : Fin d → ℝ :=
  gate (ω.a j) ((ω.B j)ᵀ *ᵥ ω.Ye x0 j)

/-- The exact `z^l`: the selected form of (20). -/
noncomputable def ze (x0 : Fin n → ℝ) (ω : Draw n d L) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => if h : l < L then
      ze x0 ω l + ω.opV (Fin.rev ⟨l, h⟩) (J (xs x0 ω.a ω.B l) (ze x0 ω l))
        + ((relu (ω.a (Fin.rev ⟨l, h⟩)) ⬝ᵥ relu (ω.a (Fin.rev ⟨l, h⟩))) / n)
            • ω.Ye x0 (Fin.rev ⟨l, h⟩ : Fin L)
        + ω.opR (Fin.rev ⟨l, h⟩) (ω.Ye x0 (Fin.rev ⟨l, h⟩ : Fin L))
    else ze x0 ω l

lemma isLinearMap_opU (ω : Draw n d L) (j : Fin L) : IsLinearMap ℝ (ω.opU j) :=
  ⟨fun v w => by simp only [opU, mulVec_add, gate_add],
    fun c v => by simp only [opU, mulVec_smul, gate_smul]⟩

lemma isLinearMap_opV (ω : Draw n d L) (j : Fin L) : IsLinearMap ℝ (ω.opV j) :=
  ⟨fun v w => by simp only [opV, mulVec_add, gate_add],
    fun c v => by simp only [opV, mulVec_smul, gate_smul]⟩

lemma isLinearMap_opR (ω : Draw n d L) (j : Fin L) : IsLinearMap ℝ (ω.opR j) :=
  ⟨fun v w => by simp only [opR, mulVec_add, gate_add],
    fun c v => by simp only [opR, mulVec_smul, gate_smul]⟩

lemma Ye_succ (x0 : Fin n → ℝ) (ω : Draw n d L) (j : Fin L) : ω.Ye x0 (j + 1)
    = ω.Ye x0 j + J (xs x0 ω.a ω.B (L - j - 1)) (ω.opU j (ω.Ye x0 j)) := by
  simp only [Ye, j.2, dite_true, Fin.eta]

/-- The reduced recursion (26) with the same notation. -/
lemma Y_succ' (q0 : ℝ) (ω : Draw n d L) (j : Fin L) :
    ω.Y q0 (j + 1) = ω.Y q0 j + cc q0 L j • ω.opU j (ω.Y q0 j) := ω.Y_succ q0 j

lemma ze_succ (x0 : Fin n → ℝ) (ω : Draw n d L) {l : ℕ} (h : l < L) {j : Fin L}
    (hj : j = Fin.rev ⟨l, h⟩) : ω.ze x0 (l + 1)
      = ω.ze x0 l + ω.opV j (J (xs x0 ω.a ω.B l) (ω.ze x0 l))
        + ((relu (ω.a j) ⬝ᵥ relu (ω.a j)) / n) • ω.Ye x0 j + ω.opR j (ω.Ye x0 j) := by
  subst hj; simp only [ze, h, dite_true]

/-- The reduced recursion (27) with the same notation. -/
lemma z_succ (q0 : ℝ) (ω : Draw n d L) {l : ℕ} (h : l < L) {j : Fin L}
    (hj : j = Fin.rev ⟨l, h⟩) : ω.z q0 (l + 1)
      = ω.z q0 l + ((relu (ω.a j) ⬝ᵥ relu (ω.a j)) / n) • ω.Y q0 j
        + (cc q0 L j • ω.opV j (ω.z q0 l) + ω.opR j (ω.Y q0 j)) := by
  subst hj
  simp only [z, zred, h, dite_true]
  rw [mulVec_add, gate_smul, mulVec_smul]
  rfl

end Draw

section accuracy

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

/-- Replacing the readout. -/
abbrev setw (n : ℕ) (p : Draw n (d n) L × (Fin n → ℝ)) : Draw n (d n) L :=
  ((p.1.1.1, p.2), p.1.2)

lemma fresh_readout : FreshVec (m := fun n => n) (lawSeq d L) (fun s => s.2.w) (fun _ => 1)
    (setw (d := d)) := fresh_w d

/-! ### Every factor is a bounded operator that does not depend on the readout -/

/-- A common bound for all shapes and variances. -/
lemma shape_bounds (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) :
    ∃ κ : ℝ, (∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ κ * n) ∧ (∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ κ * n)
      ∧ (∀ᶠ n : ℕ in atTop, 0 < (d n : ℝ≥0)⁻¹ ∧ (((d n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * n ≤ κ)
      ∧ (∀ᶠ n : ℕ in atTop, 0 < (n : ℝ≥0)⁻¹ ∧ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * n ≤ κ) := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have e1 := hd.eventually (gt_mem_nhds (lt_add_one ρ))
  have e2 := (tendsto_n_div_d hρ hd).eventually (gt_mem_nhds (lt_add_one ρ⁻¹))
  have e3 := (tendsto_d hρ hd).eventually_gt_atTop 0
  have e4 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  refine ⟨ρ + ρ⁻¹ + 1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [e1, e4] with n h1 h4
    have h4' : (0 : ℝ) < n := by exact_mod_cast h4
    rw [div_lt_iff₀ h4'] at h1
    nlinarith
  · filter_upwards with n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · filter_upwards [e2, e3] with n h2 h3
    have h3' : (0 : ℝ) < d n := by exact_mod_cast h3
    refine ⟨inv_pos.2 (by exact_mod_cast h3), ?_⟩
    push_cast
    rw [← div_eq_inv_mul]
    linarith
  · filter_upwards [e4] with n h4
    have h4' : (n : ℝ) ≠ 0 := by exact_mod_cast h4.ne'
    refine ⟨inv_pos.2 (by exact_mod_cast h4), ?_⟩
    push_cast
    rw [inv_mul_cancel₀ h4']
    linarith

variable (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))

include hρ hd

lemma op_A (j : Fin L) : OpBdd (m := d) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => s.2.A j *ᵥ v := by
  obtain ⟨κ, h1, h2, -, h4⟩ := shape_bounds hρ hd
  exact opBdd_mulVec (fun _ _ _ => rfl) (fresh_A d j).meas ((fresh_A d j).opNorm h1 h2 h4)

lemma op_B (j : Fin L) : OpBdd (m := fun n => n) (k := d) (lawSeq d L) (setw (d := d))
    fun s v => s.2.B j *ᵥ v := by
  obtain ⟨κ, h1, h2, h3, -⟩ := shape_bounds hρ hd
  exact opBdd_mulVec (fun _ _ _ => rfl) (fresh_B d j).meas ((fresh_B d j).opNorm h2 h1 h3)

lemma op_AT (j : Fin L) : OpBdd (m := fun n => n) (k := d) (lawSeq d L) (setw (d := d))
    fun s v => (s.2.A j)ᵀ *ᵥ v := by
  obtain ⟨C, hC0, hC⟩ := (op_A hρ hd j).bdd
  exact opBdd_mulVec (fun _ _ _ => rfl) (fresh_A d j).transpose.meas
    ⟨C, hC0, hC.mono fun s hs => nrm_transpose_le hC0 hs⟩

lemma op_BT (j : Fin L) : OpBdd (m := d) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => (s.2.B j)ᵀ *ᵥ v := by
  obtain ⟨C, hC0, hC⟩ := (op_B hρ hd j).bdd
  exact opBdd_mulVec (fun _ _ _ => rfl) (fresh_B d j).transpose.meas
    ⟨C, hC0, hC.mono fun s hs => nrm_transpose_le hC0 hs⟩

omit hρ hd in
lemma op_gate (j : Fin L) : OpBdd (m := d) (k := d) (lawSeq d L) (setw (d := d))
    fun s v => gate (s.2.a j) v := opBdd_gate (fun _ _ _ => rfl) (measV_a j)

/-- `k^l` as a function of `Y^l`. -/
lemma op_K (j : Fin L) : OpBdd (m := d) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => gate (s.2.a j) ((s.2.B j)ᵀ *ᵥ v) := (op_gate j).comp (op_BT hρ hd j)

lemma op_U (j : Fin L) : OpBdd (m := fun n => n) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => s.2.opU j v := (op_AT hρ hd j).comp (op_K hρ hd j)

lemma op_V (j : Fin L) : OpBdd (m := fun n => n) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => s.2.opV j v := (op_B hρ hd j).comp ((op_gate j).comp (op_A hρ hd j))

lemma op_R (j : Fin L) : OpBdd (m := fun n => n) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => s.2.opR j v := (op_B hρ hd j).comp (op_K hρ hd j)

/-- The scalar `‖p^l‖² / n`. -/
lemma op_p (j : Fin L) : OpBdd (m := fun n => n) (k := fun n => n) (lawSeq d L) (setw (d := d))
    fun s v => ((relu (s.2.a j) ⬝ᵥ relu (s.2.a j)) / (s.1 : ℝ)) • v :=
  opBdd_smul (fun _ _ _ => rfl)
    (fun n => (measurable_dot (measV_relu j n) (measV_relu j n)).div_const (n : ℝ))
    (gate_limits hρ hd j).2

variable (hq : 0 < q0) {x0 : ∀ n, Fin n → ℝ}
  (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
  (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0))

include hq h1 h2

lemma op_J {l : ℕ} (hl : l ≤ L) : OpBdd (m := fun n => n) (k := fun n => n) (lawSeq d L)
    (setw (d := d)) fun s v => J (xs (x0 s.1) s.2.a s.2.B l) v :=
  opBdd_jacobian (fun _ _ _ => rfl) (measV_xs x0 l) (Real.sqrt_pos.2 (q_pos hq l))
    (sigma_limit hρ hd h1 h2 hl)

/-- The exact Jacobian may be replaced by `1 / √q_l` on bounded linear functions of the readout. -/
lemma small_J {l : ℕ} (hl : l ≤ L) {y : ∀ s : Σ n, Draw n (d n) L, Fin s.1 → ℝ}
    (hy : LinBdd (m := fun n => n) (lawSeq d L) (setw (d := d)) y) :
    Small (m := fun n => n) (lawSeq d L)
      fun s => J (xs (x0 s.1) s.2.a s.2.B l) (y s) - (√(q q0 l))⁻¹ • y s :=
  small_jacobian fresh_readout (fun _ => rfl) (fun _ _ _ => rfl) (measV_xs x0 l)
    (Real.sqrt_pos.2 (q_pos hq l)) (sigma_limit hρ hd h1 h2 hl) hy

/-! ### The exact signals are bounded linear functions of the readout -/

lemma linBdd_Ye {j : ℕ} (hj : j ≤ L) : LinBdd (m := fun n => n) (lawSeq d L) (setw (d := d))
    fun s => s.2.Ye (x0 s.1) j := by
  induction j with
  | zero => exact (op_J hρ hd hq h1 h2 le_rfl).apply (linBdd_readout fresh_readout)
  | succ j ih =>
    have ih := ih (by omega)
    have h := ih.add ((op_J hρ hd hq h1 h2 (show L - j - 1 ≤ L by omega)).apply
      ((op_U hρ hd ⟨j, by omega⟩).apply ih))
    have e : (fun s : Σ n, Draw n (d n) L => s.2.Ye (x0 s.1) (j + 1))
        = fun s : Σ n, Draw n (d n) L => s.2.Ye (x0 s.1) j + J (xs (x0 s.1) s.2.a s.2.B (L - j - 1))
            (s.2.opU ⟨j, by omega⟩ (s.2.Ye (x0 s.1) j)) :=
      funext fun s => s.2.Ye_succ (x0 s.1) ⟨j, by omega⟩
    rw [e]; exact h

lemma linBdd_ze {l : ℕ} (hl : l ≤ L) : LinBdd (m := fun n => n) (lawSeq d L) (setw (d := d))
    fun s => s.2.ze (x0 s.1) l := by
  induction l with
  | zero => exact linBdd_zero
  | succ l ih =>
    have ih := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨l, by omega⟩ := ⟨_, rfl⟩
    have hY := linBdd_Ye hρ hd hq h1 h2 j.2.le
    have h := ((ih.add ((op_V hρ hd j).apply ((op_J hρ hd hq h1 h2 (show l ≤ L by omega)).apply
      ih))).add ((op_p hρ hd j).apply hY)).add ((op_R hρ hd j).apply hY)
    have e : (fun s : Σ n, Draw n (d n) L => s.2.ze (x0 s.1) (l + 1))
        = fun s : Σ n, Draw n (d n) L => s.2.ze (x0 s.1) l + s.2.opV j (J (xs (x0 s.1) s.2.a s.2.B l) (s.2.ze (x0 s.1) l))
          + ((relu (s.2.a j) ⬝ᵥ relu (s.2.a j)) / s.1) • s.2.Ye (x0 s.1) j
          + s.2.opR j (s.2.Ye (x0 s.1) j) :=
      funext fun s => s.2.ze_succ (x0 s.1) (by omega) hj
    rw [e]; exact h

/-! ### Lemma 3.5 -/

/-- **Lemma 3.5** for the backward pass: `‖Y^l - Ỹ^l‖₂ / √n → 0`. -/
theorem small_Y {j : ℕ} (hj : j ≤ L) : Small (m := fun n => n) (lawSeq d L)
    fun s => s.2.Ye (x0 s.1) j - s.2.Y q0 j := by
  induction j with
  | zero => exact small_J hρ hd hq h1 h2 le_rfl (linBdd_readout fresh_readout)
  | succ j ih =>
    have ih := ih (by omega)
    have hY := linBdd_Ye hρ hd hq h1 h2 (show j ≤ L by omega)
    have hjL : j < L := by omega
    have t1 := small_J hρ hd hq h1 h2 (show L - j - 1 ≤ L by omega)
      ((op_U hρ hd ⟨j, hjL⟩).apply hY)
    have t2 := (op_U hρ hd ⟨j, hjL⟩).small ih
    have t3 := (opBdd_smul (m := fun n => n) (P := lawSeq d L) (S := setw (d := d))
      (c := fun _ => cc q0 L j) (fun _ _ _ => rfl) (fun _ => measurable_const)
      tendsto_const_nhds).small t2
    have h := (ih.add t1).add t3
    have e : (fun s : Σ n, Draw n (d n) L => s.2.Ye (x0 s.1) (j + 1) - s.2.Y q0 (j + 1))
        = fun s : Σ n, Draw n (d n) L => s.2.Ye (x0 s.1) j - s.2.Y q0 j
          + (J (xs (x0 s.1) s.2.a s.2.B (L - j - 1)) (s.2.opU ⟨j, hjL⟩ (s.2.Ye (x0 s.1) j))
            - (√(q q0 (L - j - 1)))⁻¹ • s.2.opU ⟨j, hjL⟩ (s.2.Ye (x0 s.1) j))
          + cc q0 L j • s.2.opU ⟨j, hjL⟩ (s.2.Ye (x0 s.1) j - s.2.Y q0 j) := by
      funext s
      rw [s.2.Ye_succ (x0 s.1) ⟨j, hjL⟩, s.2.Y_succ' q0 ⟨j, hjL⟩,
        (s.2.isLinearMap_opU ⟨j, hjL⟩).map_sub, cc]
      module
    rw [e]; exact h

/-- **Lemma 3.5** for `k^l`. -/
theorem small_k (j : Fin L) : Small (m := d) (lawSeq d L)
    fun s => s.2.ke (x0 s.1) j - s.2.b q0 j := by
  have h := (op_K hρ hd j).small (small_Y hρ hd hq h1 h2 j.2.le)
  have e : (fun s : Σ n, Draw n (d n) L => s.2.ke (x0 s.1) j - s.2.b q0 j)
      = fun s : Σ n, Draw n (d n) L => gate (s.2.a j) ((s.2.B j)ᵀ *ᵥ (s.2.Ye (x0 s.1) j - s.2.Y q0 j)) := by
    funext s
    rw [mulVec_sub, sub_eq_add_neg, sub_eq_add_neg, gate_add, gate_neg]
    rfl
  rw [e]; exact h

/-- **Lemma 3.5** for the response: `‖z^l - z̃^l‖₂ / √n → 0`. -/
theorem small_z {l : ℕ} (hl : l ≤ L) : Small (m := fun n => n) (lawSeq d L)
    fun s => s.2.ze (x0 s.1) l - s.2.z q0 l := by
  induction l with
  | zero =>
    have e : (fun s : Σ n, Draw n (d n) L => s.2.ze (x0 s.1) 0 - s.2.z q0 0) = fun _ => 0 :=
      funext fun s => sub_self _
    rw [e]; exact small_zero
  | succ l ih =>
    have ih := ih (by omega)
    have hlL : l < L := by omega
    obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨l, hlL⟩ := ⟨_, rfl⟩
    have hjv : (j : ℕ) + (l + 1) = L := by rw [hj]; exact rev_add hlL
    have hdY := small_Y hρ hd hq h1 h2 j.2.le
    have hz := linBdd_ze hρ hd hq h1 h2 (show l ≤ L by omega)
    have t1 := (op_V hρ hd j).small (small_J hρ hd hq h1 h2 (show l ≤ L by omega) hz)
    have t2 := (opBdd_smul (m := fun n => n) (P := lawSeq d L) (S := setw (d := d))
      (c := fun _ => cc q0 L j) (fun _ _ _ => rfl) (fun _ => measurable_const)
      tendsto_const_nhds).small ((op_V hρ hd j).small ih)
    have t3 := (op_p hρ hd j).small hdY
    have t4 := (op_R hρ hd j).small hdY
    have h := (((ih.add t1).add t2).add t3).add t4
    have e : (fun s : Σ n, Draw n (d n) L => s.2.ze (x0 s.1) (l + 1) - s.2.z q0 (l + 1))
        = fun s : Σ n, Draw n (d n) L => s.2.ze (x0 s.1) l - s.2.z q0 l
          + s.2.opV j (J (xs (x0 s.1) s.2.a s.2.B l) (s.2.ze (x0 s.1) l)
            - (√(q q0 l))⁻¹ • s.2.ze (x0 s.1) l)
          + cc q0 L j • s.2.opV j (s.2.ze (x0 s.1) l - s.2.z q0 l)
          + ((relu (s.2.a j) ⬝ᵥ relu (s.2.a j)) / s.1) • (s.2.Ye (x0 s.1) j - s.2.Y q0 j)
          + s.2.opR j (s.2.Ye (x0 s.1) j - s.2.Y q0 j) := by
      funext s
      rw [s.2.ze_succ (x0 s.1) hlL hj, s.2.z_succ q0 hlL hj, (s.2.isLinearMap_opV j).map_sub,
        (s.2.isLinearMap_opV j).map_sub, (s.2.isLinearMap_opV j).map_smul,
        (s.2.isLinearMap_opR j).map_sub, cc, show L - (j : ℕ) - 1 = l by omega]
      module
    rw [e]; exact h

end accuracy

/-! ## Limits of the exact signals -/

section exact

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

lemma measurable_Draw_z {n d : ℕ} (q0 : ℝ) (l : ℕ) : Measurable fun ω : Draw n d L => ω.z q0 l :=
  measurable_zred _ (fun j => (measurable_pi_apply j).comp Draw.measurable_a)
    (fun j => measurable_Yred Draw.measurable_a (measurable_top.comp Draw.measurable_w)
      Draw.measurable_B Draw.measurable_A j)
    (fun j => measurable_bred Draw.measurable_a (measurable_top.comp Draw.measurable_w)
      Draw.measurable_B Draw.measurable_A j)
    (fun j => (measurable_pi_apply j).comp Draw.measurable_B)
    (fun j => (measurable_pi_apply j).comp Draw.measurable_A) l

/-- Proposition 4.2 on the draws themselves. -/
theorem reduced_response (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.z q0 l ⬝ᵥ s.2.z q0 l) / s.1) (whp (lawSeq d L))
      (𝓝 (T q0 ρ l)) := by
  refine tendsto_whp_of_map (P := extSeq d L) (Q := lawSeq d L) (φ := fun _ => Ext.hat q0)
    (Eventually.of_forall fun n => measurePreserving_extHat q0)
    (fun n => (measurable_dot (measurable_Draw_z q0 l) (measurable_Draw_z q0 l)).div_const (n : ℝ)) ?_
  refine (response_limits hq hρ hd hl).1.congr fun s => ?_
  rw [Ext.hat_z]

variable (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
  (hq : 0 < q0) {x0 : ∀ n, Fin n → ℝ}
  (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
  (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0))

include hq hρ hd h1 h2

/-- `‖z^l‖² / n → T_l` for the exact response, on the draws. -/
theorem exact_response {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.ze (x0 s.1) l ⬝ᵥ s.2.ze (x0 s.1) l) / s.1)
      (whp (lawSeq d L)) (𝓝 (T q0 ρ l)) :=
  (small_z hρ hd hq h1 h2 hl).transfer (T_nonneg hq hρ l) (reduced_response hq hρ hd hl)

/-- **Lemma 3.6(iii)**: `‖Y^l‖² / n → 1 / q_l`, on the draws. -/
theorem exact_Y {j : ℕ} (hj : j ≤ L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.Ye (x0 s.1) j ⬝ᵥ s.2.Ye (x0 s.1) j) / s.1)
      (whp (lawSeq d L)) (𝓝 (1 / q q0 (L - j))) :=
  (small_Y hρ hd hq h1 h2 hj).transfer (by have := q_pos hq (L - j); positivity)
    (backward_limits hq hρ hd hj j le_rfl)

/-- **Lemma 3.6(iii)**: `‖k^l‖² / n → 1 / (2 q_l)`, on the draws. -/
theorem exact_k (j : Fin L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.ke (x0 s.1) j ⬝ᵥ s.2.ke (x0 s.1) j) / s.1)
      (whp (lawSeq d L)) (𝓝 (1 / q q0 (L - j) / 2)) :=
  (small_k hρ hd hq h1 h2 j).transfer (by have := q_pos hq (L - j); positivity)
    (b_limit hq hρ hd j)

end exact

end NeuronStat
