import NeuronStat.Fresh
import NeuronStat.Backward
import NeuronStat.Depth

/-!
# Limits at initialization (Lemmas 3.2 and 3.6)

By Lemma 3.3 the preactivations `a`, the readout `w = √n V`, the second matrices `B` and the fresh
first matrices `A` can all be drawn independently and in advance. `Draw` is the space of these
draws. As in `Backward.lean`, index `j` stands for block `L - j`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## The sample drawn in advance -/

/-- Preactivations, readout, second matrices, first matrices. -/
abbrev Draw (n d L : ℕ) : Type :=
  ((Fin L → Fin d → ℝ) × (Fin n → ℝ))
    × ((Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin n) ℝ))

/-- All entries are independent, with variances `1, 1, 1/d, 1/n`. -/
noncomputable def drawLaw (n d L : ℕ) : Measure (Draw n d L) :=
  ((Measure.pi fun _ => gaussVec d 1).prod (gaussVec n 1)).prod
    (weightLaw n d L (d : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹)

instance (n d L : ℕ) : IsProbabilityMeasure (drawLaw n d L) := by unfold drawLaw; infer_instance

namespace Draw

variable {n d L : ℕ}

/-- The preactivations. -/
def a (ω : Draw n d L) : Fin L → Fin d → ℝ := ω.1.1
/-- The readout `w = √n V`. -/
def w (ω : Draw n d L) : Fin n → ℝ := ω.1.2
/-- The second matrices `W^{l,2}`. -/
def B (ω : Draw n d L) : Fin L → Matrix (Fin n) (Fin d) ℝ := ω.2.1
/-- The fresh first matrices `W̄^{l,1}`. -/
def A (ω : Draw n d L) : Fin L → Matrix (Fin d) (Fin n) ℝ := ω.2.2

lemma measurable_a : Measurable (a : Draw n d L → _) := measurable_fst.comp measurable_fst
lemma measurable_w : Measurable (w : Draw n d L → _) := measurable_snd.comp measurable_fst
lemma measurable_B : Measurable (B : Draw n d L → _) := measurable_fst.comp measurable_snd
lemma measurable_A : Measurable (A : Draw n d L → _) := measurable_snd.comp measurable_snd

end Draw

section fresh

variable (d : ℕ → ℕ) (L : ℕ)

/-- The laws along a sequence of widths `n`, `d n`. -/
noncomputable abbrev lawSeq (n : ℕ) : Measure (Draw n (d n) L) := drawLaw n (d n) L

variable {L}

lemma fresh_a (j : Fin L) : FreshVec (m := d) (lawSeq d L) (fun s => s.2.a j) (fun _ => 1)
    (fun _ p => ((update p.1.1.1 j p.2, p.1.1.2), p.1.2)) where
  pres n := resample_fst (resample_fst (resample_pi (fun _ => gaussVec (d n) 1) j))
  get n ω g := by simp [Draw.a]
  meas n := (measurable_pi_apply j).comp Draw.measurable_a

lemma fresh_w : FreshVec (m := fun n => n) (lawSeq d L) (fun s => s.2.w) (fun _ => 1)
    (fun _ p => ((p.1.1.1, p.2), p.1.2)) where
  pres _ := resample_fst (resample_snd resample_self)
  get _ _ _ := rfl
  meas _ := Draw.measurable_w

lemma fresh_B (j : Fin L) : Fresh (m := fun n => n) (k := d) (lawSeq d L) (fun s => s.2.B j)
    (fun n => (d n : ℝ≥0)⁻¹) (fun _ p => (p.1.1, (update p.1.2.1 j p.2, p.1.2.2))) where
  pres n := resample_snd (resample_fst (resample_pi (fun _ => gaussMat n (d n) (d n : ℝ≥0)⁻¹) j))
  get n ω g := by simp [Draw.B]
  meas n := (measurable_pi_apply j).comp Draw.measurable_B

lemma fresh_A (j : Fin L) : Fresh (m := d) (k := fun n => n) (lawSeq d L) (fun s => s.2.A j)
    (fun n => (n : ℝ≥0)⁻¹) (fun _ p => (p.1.1, (p.1.2.1, update p.1.2.2 j p.2))) where
  pres n := resample_snd (resample_snd (resample_pi (fun _ => gaussMat (d n) n (n : ℝ≥0)⁻¹) j))
  get n ω g := by simp [Draw.A]
  meas n := (measurable_pi_apply j).comp Draw.measurable_A

end fresh

/-! ## The aspect ratio `d / n → ρ` -/

section ratio

variable {d : ℕ → ℕ} {ρ : ℝ}

lemma tendsto_d (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) :
    Tendsto d atTop atTop := by
  have h : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop := by
    refine (hd.pos_mul_atTop hρ tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact tendsto_natCast_atTop_iff.1 h

lemma tendsto_n_div_d (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => (n : ℝ) / d n) atTop (𝓝 ρ⁻¹) :=
  (hd.inv₀ hρ.ne').congr fun _ => inv_div _ _

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {X : (Σ n, Ω n) → ℝ} {c : ℝ}

/-- From normalization by `n` to the factor `1/d`. -/
lemma tendsto_inv_d_mul (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    (h : Tendsto (fun s => X s / s.1) (whp P) (𝓝 c)) :
    Tendsto (fun s => (((d s.1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * X s) (whp P) (𝓝 (c * ρ⁻¹)) := by
  refine (h.mul (tendsto_whp_det (tendsto_n_div_d hρ hd))).congr' ?_
  filter_upwards [eventually_whp_det (eventually_gt_atTop 0)] with s hs
  have : (s.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp

/-- From normalization by `d` to normalization by `n`. -/
lemma tendsto_div_n (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    (h : Tendsto (fun s => X s / d s.1) (whp P) (𝓝 c)) :
    Tendsto (fun s => X s / s.1) (whp P) (𝓝 (c * ρ)) := by
  refine (h.mul (tendsto_whp_det hd)).congr' ?_
  filter_upwards [eventually_whp_det ((tendsto_d hρ hd).eventually_gt_atTop 0)] with s hs
  have : (d s.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

lemma tendsto_inv_n_mul (h : Tendsto (fun s => X s / s.1) (whp P) (𝓝 c)) :
    Tendsto (fun s => (((s.1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * X s) (whp P) (𝓝 c) :=
  h.congr fun s => by push_cast; ring

end ratio

/-! ## Lemma 3.2 -/

section forward

variable {n L : ℕ} {d : ℕ}

/-- The state after `l` blocks, as a function of the draws: `x^{l+1} = x^l + W^{l+1,2} ReLU(a^{l+1})`.
Block `l + 1` has index `L - 1 - l`, which is `Fin.rev l`. -/
noncomputable def xs (x0 : Fin n → ℝ) (a : Fin L → Fin d → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | l + 1 => if h : l < L then
      xs x0 a B l + B (Fin.rev ⟨l, h⟩) *ᵥ relu (a (Fin.rev ⟨l, h⟩))
    else xs x0 a B l

lemma xs_congr {x0 : Fin n → ℝ} {a a' : Fin L → Fin d → ℝ}
    {B B' : Fin L → Matrix (Fin n) (Fin d) ℝ} {l : ℕ}
    (ha : ∀ i : Fin L, L ≤ i + l → a' i = a i) (hB : ∀ i : Fin L, L ≤ i + l → B' i = B i) :
    xs x0 a' B' l = xs x0 a B l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have ih' := ih (fun i hi => ha i (by omega)) (fun i hi => hB i (by omega))
    simp only [xs]
    split_ifs with h
    · have hr : L ≤ (Fin.rev ⟨l, h⟩ : Fin L) + (l + 1) := by rw [Fin.val_rev]; simp only; omega
      rw [ih', ha _ hr, hB _ hr]
    · exact ih'

lemma measurable_relu {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin d → ℝ} (hf : Measurable f) :
    Measurable fun ω => relu (f ω) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp hf).max measurable_const

lemma measurable_xs {Ω : Type*} [MeasurableSpace Ω] (x0 : Fin n → ℝ)
    {fa : Ω → Fin L → Fin d → ℝ} {fB : Ω → Fin L → Matrix (Fin n) (Fin d) ℝ}
    (ha : Measurable fa) (hB : Measurable fB) (l : ℕ) :
    Measurable fun ω => xs x0 (fa ω) (fB ω) l := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    simp only [xs]
    split_ifs with h
    · exact ih.add (measurable_mulVec ((measurable_pi_apply _).comp hB)
        (measurable_relu ((measurable_pi_apply _).comp ha)))
    · exact ih

end forward

section limits

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

/-- The limits in (22), normalized by the width `n`. -/
lemma gate_limits (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) (j : Fin L) :
    Tendsto (fun s => cnt (s.2.a j) / s.1) (whp (lawSeq d L)) (𝓝 (ρ / 2))
      ∧ Tendsto (fun s => (relu (s.2.a j) ⬝ᵥ relu (s.2.a j)) / s.1) (whp (lawSeq d L)) (𝓝 (ρ / 2))
      := by
  obtain ⟨h1, h2, -⟩ := (fresh_a d j).limits (tendsto_d hρ hd)
  have e : (1 / 2 : ℝ) * ρ = ρ / 2 := by ring
  exact ⟨e ▸ tendsto_div_n hρ hd h1, e ▸ tendsto_div_n hρ hd h2⟩

/-- Replacing the second matrix of index `j`. -/
abbrev setB (j : Fin L) (n : ℕ) (p : Draw n (d n) L × Matrix (Fin n) (Fin (d n)) ℝ) :
    Draw n (d n) L := (p.1.1, (update p.1.2.1 j p.2, p.1.2.2))

/-- Replacing the first matrix of index `j`. -/
abbrev setA (j : Fin L) (n : ℕ) (p : Draw n (d n) L × Matrix (Fin (d n)) (Fin n) ℝ) :
    Draw n (d n) L := (p.1.1, (p.1.2.1, update p.1.2.2 j p.2))

/-- `‖1‖² / n → 1`. -/
lemma ones_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) :
    Tendsto (fun s : Σ n, Ω n => ((fun _ : Fin s.1 => (1 : ℝ)) ⬝ᵥ fun _ => 1) / (s.1 : ℝ))
      (whp P) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_whp_det (eventually_gt_atTop 0)] with s hs
  have : (s.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [dotProduct, this]

lemma self_ratio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma measV_a (j : Fin L) : MeasV (m := d) fun s : Σ n, Draw n (d n) L => s.2.a j :=
  fun _ => (measurable_pi_apply j).comp Draw.measurable_a

lemma measV_relu (j : Fin L) : MeasV (m := d) fun s : Σ n, Draw n (d n) L => relu (s.2.a j) :=
  fun _ => measurable_relu ((measurable_pi_apply j).comp Draw.measurable_a)

lemma measV_xs (x0 : ∀ n, Fin n → ℝ) (l : ℕ) :
    MeasV (m := fun n => n) fun s : Σ n, Draw n (d n) L => xs (x0 s.1) s.2.a s.2.B l :=
  fun n => measurable_xs (x0 n) Draw.measurable_a Draw.measurable_B l

lemma measV_ones {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] :
    MeasV (m := fun n => n) fun s : Σ n, Ω n => fun _ : Fin s.1 => (1 : ℝ) :=
  fun n => (measurable_const : Measurable fun _ : Ω n => fun _ : Fin n => (1 : ℝ))

/-- The state after `l` blocks does not depend on the matrices of later blocks. -/
lemma known_xs (x0 : ∀ n, Fin n → ℝ) {l : ℕ} {j : Fin L} (h : j + l < L) :
    Known (m := fun n => n) (setB (d := d) j) fun s => xs (x0 s.1) s.2.a s.2.B l := fun _ _ _ =>
  xs_congr (fun _ _ => rfl) fun i hi => update_of_ne (fun hij => by rw [hij] at hi; omega) _ _

lemma rev_add {l : ℕ} (h : l < L) : ((Fin.rev ⟨l, h⟩ : Fin L) : ℕ) + (l + 1) = L := by
  rw [Fin.val_rev]; simp only; omega

/-- One step of the induction for Lemma 3.2(ii). -/
lemma forward_step (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    {x0 : ∀ n, Fin n → ℝ} {l : ℕ} (h : l < L) {c : ℝ}
    (i2 : Tendsto (fun s : Σ n, Draw n (d n) L =>
      (xs (x0 s.1) s.2.a s.2.B l ⬝ᵥ xs (x0 s.1) s.2.a s.2.B l) / s.1) (whp (lawSeq d L)) (𝓝 c)) :
    Tendsto (fun s : Σ n, Draw n (d n) L => ((s.2.B (Fin.rev ⟨l, h⟩) *ᵥ relu (s.2.a (Fin.rev ⟨l, h⟩)))
        ⬝ᵥ fun _ => 1) / s.1) (whp (lawSeq d L)) (𝓝 0)
      ∧ Tendsto (fun s : Σ n, Draw n (d n) L => ((s.2.B (Fin.rev ⟨l, h⟩) *ᵥ relu (s.2.a (Fin.rev ⟨l, h⟩)))
        ⬝ᵥ xs (x0 s.1) s.2.a s.2.B l) / s.1) (whp (lawSeq d L)) (𝓝 0)
      ∧ Tendsto (fun s : Σ n, Draw n (d n) L => ((s.2.B (Fin.rev ⟨l, h⟩) *ᵥ relu (s.2.a (Fin.rev ⟨l, h⟩)))
        ⬝ᵥ (s.2.B (Fin.rev ⟨l, h⟩) *ᵥ relu (s.2.a (Fin.rev ⟨l, h⟩)))) / s.1) (whp (lawSeq d L))
          (𝓝 (1 / 2 * 1)) := by
  have hjv := rev_add h
  generalize (Fin.rev ⟨l, h⟩ : Fin L) = j at hjv ⊢
  have hp : Tendsto (fun s : Σ n, Draw n (d n) L => (((d s.1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)
      * (relu (s.2.a j) ⬝ᵥ relu (s.2.a j))) (whp (lawSeq d L)) (𝓝 (1 / 2)) :=
    ((fresh_a d j).limits (tendsto_d hρ hd)).2.1.congr fun s => by push_cast; ring
  have hk : Known (m := d) (setB (d := d) j) fun s => relu (s.2.a j) := fun _ _ _ => rfl
  exact ⟨(fresh_B d j).inner hk (fun _ _ _ => rfl) (measV_relu j) measV_ones hp (ones_limit _),
    (fresh_B d j).inner hk (known_xs x0 (by omega)) (measV_relu j) (measV_xs x0 l) hp i2,
    (fresh_B d j).normSq_full hk (measV_relu j) hp self_ratio⟩

/-- **Lemma 3.2(ii)**: the first two limits in (23). -/
theorem forward_limits (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    {x0 : ∀ n, Fin n → ℝ} (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (xs (x0 s.1) s.2.a s.2.B l ⬝ᵥ fun _ => 1) / s.1)
        (whp (lawSeq d L)) (𝓝 0)
      ∧ Tendsto (fun s : Σ n, Draw n (d n) L =>
          (xs (x0 s.1) s.2.a s.2.B l ⬝ᵥ xs (x0 s.1) s.2.a s.2.B l) / s.1)
          (whp (lawSeq d L)) (𝓝 (q q0 l)) := by
  induction l with
  | zero => exact ⟨h1.comp tendsto_fst_whp, h2.comp tendsto_fst_whp⟩
  | succ l ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h : l < L := by omega
    obtain ⟨c1, c2, c3⟩ := forward_step hρ hd h i2
    constructor
    · have := i1.add c1
      rw [add_zero] at this
      refine this.congr fun s => ?_
      simp only [xs, h, dite_true, add_dotProduct]
      ring
    · have := (i2.add (c2.const_mul 2)).add c3
      rw [show q q0 l + 2 * 0 + 1 / 2 * 1 = q q0 (l + 1) by simp [q]] at this
      refine this.congr fun s => ?_
      have e := dot_add_smul_self (xs (x0 s.1) s.2.a s.2.B l)
        (s.2.B (Fin.rev ⟨l, h⟩) *ᵥ relu (s.2.a (Fin.rev ⟨l, h⟩))) 1
      rw [one_smul] at e
      simp only [xs, h, dite_true]
      rw [e]; ring

/-! ## Lemma 3.6, parts (i) and (ii) -/

/-- The scalar `1 / √q_{l-1}` that replaces `J^{l-1}` in block `l = L - j`. -/
noncomputable def cc (q0 : ℝ) (L j : ℕ) : ℝ := (√(q q0 (L - j - 1)))⁻¹

/-- The top vector `w / √q_L`. -/
noncomputable def top (q0 : ℝ) (L : ℕ) {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ := (√(q q0 L))⁻¹ • w

/-- `Ỹ^{L-j}`. -/
noncomputable def Draw.Y {n d : ℕ} (q0 : ℝ) (ω : Draw n d L) (j : ℕ) : Fin n → ℝ :=
  Yred (cc q0 L) ω.a (top q0 L ω.w) ω.B ω.A j

/-- `b_l` for `l = L - j`. -/
noncomputable def Draw.b {n d : ℕ} (q0 : ℝ) (ω : Draw n d L) (j : Fin L) : Fin d → ℝ :=
  bred (cc q0 L) ω.a (top q0 L ω.w) ω.B ω.A j

lemma Draw.Y_succ {n d : ℕ} (q0 : ℝ) (ω : Draw n d L) (j : Fin L) :
    ω.Y q0 (j + 1) = ω.Y q0 j + cc q0 L j • ((ω.A j)ᵀ *ᵥ ω.b q0 j) := by
  simp only [Draw.Y, Draw.b, Yred, bred, j.2, dite_true, Fin.eta]

lemma measurable_top {n : ℕ} : Measurable (top q0 L : (Fin n → ℝ) → Fin n → ℝ) :=
  measurable_const_smul (√(q q0 L))⁻¹

lemma measV_Y (q0 : ℝ) (j : ℕ) :
    MeasV (m := fun n => n) fun s : Σ n, Draw n (d n) L => s.2.Y q0 j := fun _ =>
  measurable_Yred Draw.measurable_a (measurable_top.comp Draw.measurable_w) Draw.measurable_B
    Draw.measurable_A j

lemma measV_b (q0 : ℝ) (j : Fin L) :
    MeasV (m := d) fun s : Σ n, Draw n (d n) L => s.2.b q0 j := fun _ =>
  measurable_bred Draw.measurable_a (measurable_top.comp Draw.measurable_w) Draw.measurable_B
    Draw.measurable_A j

/-- When the backward pass arrives at block `j`, both matrices of that block are fresh. -/
lemma known_Y_setB (q0 : ℝ) {i : ℕ} {j : Fin L} (h : i ≤ j) :
    Known (m := fun n => n) (setB (d := d) j) fun s => s.2.Y q0 i := fun _ ω G =>
  Yred_congr (fun i' hi' => by
    change (update ω.2.1 j G i')ᵀ *ᵥ _ = _
    rw [update_of_ne (Fin.ne_of_val_ne (by omega))]; rfl) (fun _ _ => rfl)

lemma known_Y_setA (q0 : ℝ) {i : ℕ} {j : Fin L} (h : i ≤ j) :
    Known (m := fun n => n) (setA (d := d) j) fun s => s.2.Y q0 i := fun _ ω G =>
  Yred_congr (fun _ _ => rfl) (fun i' hi' => by
    change (update ω.2.2 j G i')ᵀ *ᵥ _ = _
    rw [update_of_ne (Fin.ne_of_val_ne (by omega))]; rfl)

lemma known_b_setA (q0 : ℝ) (j : Fin L) :
    Known (m := d) (setA (d := d) j) fun s => s.2.b q0 j := fun _ ω G =>
  bred_congr (fun _ _ => rfl) (fun i' hi' => by
    change (update ω.2.2 j G i')ᵀ *ᵥ _ = _
    rw [update_of_ne (Fin.ne_of_val_ne (by omega))]; rfl)

/-- Steps 1 and 2 of the proof: one block of the backward pass. -/
lemma backward_step (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) (j : Fin L)
    {g : ℝ} (hY : Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.Y q0 j ⬝ᵥ s.2.Y q0 j) / s.1)
      (whp (lawSeq d L)) (𝓝 g)) :
    Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.b q0 j ⬝ᵥ s.2.b q0 j) / s.1)
        (whp (lawSeq d L)) (𝓝 (g / 2))
      ∧ Tendsto (fun s : Σ n, Draw n (d n) L =>
          (((s.2.A j)ᵀ *ᵥ s.2.b q0 j) ⬝ᵥ ((s.2.A j)ᵀ *ᵥ s.2.b q0 j)) / s.1)
          (whp (lawSeq d L)) (𝓝 (g / 2))
      ∧ ∀ i ≤ (j : ℕ), ∀ c, Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.Y q0 i ⬝ᵥ s.2.Y q0 i) / s.1)
          (whp (lawSeq d L)) (𝓝 c) →
          Tendsto (fun s : Σ n, Draw n (d n) L => (((s.2.A j)ᵀ *ᵥ s.2.b q0 j) ⬝ᵥ s.2.Y q0 i) / s.1)
            (whp (lawSeq d L)) (𝓝 0) := by
  have hak : Known (m := d) (setB (d := d) j) fun s => s.2.a j := fun _ _ _ => rfl
  have h1 := (fresh_B d j).transpose.normSq (known_Y_setB q0 le_rfl).transpose hak.transpose
    (measV_Y q0 j) (measV_a j) (tendsto_inv_d_mul hρ hd hY) (gate_limits hρ hd j).1
  rw [show g * ρ⁻¹ * (ρ / 2) = g / 2 by field_simp] at h1
  have h1' : Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.b q0 j ⬝ᵥ s.2.b q0 j) / s.1)
    (whp (lawSeq d L)) (𝓝 (g / 2)) := h1
  have h2 := tendsto_inv_n_mul h1'
  refine ⟨h1', ?_, fun i hi c hc => ?_⟩
  · have := (fresh_A d j).transpose.normSq_full (known_b_setA q0 j).transpose
      (measV_b q0 j) h2 self_ratio
    rwa [mul_one] at this
  · exact (fresh_A d j).transpose.inner (known_b_setA q0 j).transpose
      (known_Y_setA q0 hi).transpose (measV_b q0 j) (measV_Y q0 i) h2 hc

/-- **Lemma 3.6(i), (ii)**, written with inner products: `⟨Ỹ^l, Ỹ^m⟩ₙ → 1 / q_l` for `l ≥ m`. -/
theorem backward_limits (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {j : ℕ} (hj : j ≤ L) :
    ∀ i ≤ j, Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.Y q0 i ⬝ᵥ s.2.Y q0 j) / s.1)
      (whp (lawSeq d L)) (𝓝 (1 / q q0 (L - i))) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · intro i hi
    obtain rfl : i = 0 := by omega
    have h := ((fresh_w (L := L) d).limits tendsto_id).2.2.const_mul (1 / q q0 L)
    rw [mul_one] at h
    refine h.congr fun s => ?_
    have hs : (√(q q0 L))⁻¹ * (√(q q0 L))⁻¹ = 1 / q q0 L := by
      rw [← mul_inv, Real.mul_self_sqrt (q_pos hq L).le, one_div]
    change _ = ((top q0 L s.2.w) ⬝ᵥ (top q0 L s.2.w)) / (s.1 : ℝ)
    rw [top, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs,
      mul_div_assoc]
  · obtain ⟨j, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    have hjL : j < L := by omega
    have ih := IH j (by omega) (by omega)
    obtain ⟨-, h2, h3⟩ := backward_step hρ hd ⟨j, hjL⟩ (ih j le_rfl)
    have hdiag : ∀ i ≤ j, Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.Y q0 i ⬝ᵥ s.2.Y q0 i) / s.1)
        (whp (lawSeq d L)) (𝓝 (1 / q q0 (L - i))) := fun i hi =>
      IH i (by omega) (by omega) i le_rfl
    have hstep : ∀ s : Σ n, Draw n (d n) L, s.2.Y q0 (j + 1)
        = s.2.Y q0 j + cc q0 L j • ((s.2.A ⟨j, hjL⟩)ᵀ *ᵥ s.2.b q0 ⟨j, hjL⟩) :=
      fun s => s.2.Y_succ q0 ⟨j, hjL⟩
    intro i hi
    rcases Nat.lt_or_ge j i with hij | hij
    · obtain rfl : i = j + 1 := by omega
      have hq1 := q_pos hq (L - j - 1)
      have hq2 := q_pos hq (L - j)
      have hqq : q q0 (L - j) = q q0 (L - j - 1) + 1 / 2 := by
        obtain ⟨r, hr⟩ : ∃ r, L - j = r + 1 := ⟨L - j - 1, by omega⟩
        rw [hr, Nat.add_sub_cancel]; rfl
      have hc : cc q0 L j ^ 2 = 1 / q q0 (L - j - 1) := by
        rw [cc, inv_pow, Real.sq_sqrt hq1.le, one_div]
      have := ((ih j le_rfl).add ((h3 j le_rfl _ (hdiag j le_rfl)).const_mul (2 * cc q0 L j))).add
        (h2.const_mul (cc q0 L j ^ 2))
      rw [show 1 / q q0 (L - j) + 2 * cc q0 L j * 0 + cc q0 L j ^ 2 * (1 / q q0 (L - j) / 2)
          = 1 / q q0 (L - (j + 1)) by
        rw [hc, ← Nat.sub_sub, hqq]
        rw [hqq] at hq2
        field_simp
        ring] at this
      refine this.congr fun s => ?_
      rw [hstep, dot_add_smul_self]
      ring
    · have := (ih i hij).add ((h3 i hij _ (hdiag i hij)).const_mul (cc q0 L j))
      rw [mul_zero, add_zero] at this
      refine this.congr fun s => ?_
      rw [hstep, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm _ (s.2.Y q0 i)]
      ring

/-- The limit of `‖b_l‖² / n` in Lemma 3.6(i). -/
theorem b_limit (hq : 0 < q0) (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ))
    (j : Fin L) : Tendsto (fun s : Σ n, Draw n (d n) L => (s.2.b q0 j ⬝ᵥ s.2.b q0 j) / s.1)
      (whp (lawSeq d L)) (𝓝 (1 / q q0 (L - j) / 2)) :=
  (backward_step hρ hd j (backward_limits hq hρ hd j.2.le j le_rfl)).1

end limits

end NeuronStat
