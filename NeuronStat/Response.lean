import NeuronStat.Draw

/-!
# Proposition 4.2: the reduced response

The proof runs on an extended sample that also carries the residual matrices `G_B, G_A` of (30). By
Lemma 4.1(b) the resampled weights have the law of the original ones and produce the same backward
vectors, so it is enough to follow the response driven by the resampled weights. At block `l` the
residual matrices of that block are still fresh.

The induction keeps two facts about `z̃^l`, its squared length and its inner products with the
backward states `Ỹ^m`, `m ≥ l`:

`‖z̃^l‖²/n → T_l` and `⟨z̃^l, Ỹ^m⟩ₙ → M_l / q_m`.

The second one contains (33).
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## Linear algebra and limits for one block -/

/-- A resampled matrix applied to a vector: the remembered component and the fresh one. -/
lemma resample_mulVec {m k : ℕ} (y : Fin m → ℝ) (B G : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ) :
    resample y B G *ᵥ x
      = ((y ⬝ᵥ y)⁻¹ * ((Bᵀ *ᵥ y) ⬝ᵥ x - (G *ᵥ x) ⬝ᵥ y)) • y + G *ᵥ x := by
  rw [resample, add_mulVec, smul_mulVec, vecMulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec,
    proj_mulVec, dotProduct_comm y (G *ᵥ x)]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  ring

section analysis

variable {ι : Type*} {F : Filter ι} {N : ι → ℝ}

/-- Step 3 of the proof, (34)–(37): the vector `w_l` that enters the second matrix. Here `g` is the
fresh matrix applied to the response, `vz = v_lᵀ z̃^{l-1}`, and `c = 1 / √q_{l-1}`. -/
lemma first_matrix_limits {D : ι → ℕ} {a b g : ∀ s, Fin (D s) → ℝ} (hab : ∀ s, gate (a s) (b s) = b s)
    {vz : ι → ℝ} {c β μ δ : ℝ} (hβ : β ≠ 0) (hN : ∀ᶠ s in F, N s ≠ 0)
    (h1 : Tendsto (fun s => (b s ⬝ᵥ b s) / N s) F (𝓝 β))
    (h2 : Tendsto (fun s => c * vz s / N s) F (𝓝 μ))
    (h3 : Tendsto (fun s => (g s ⬝ᵥ b s) / N s) F (𝓝 0))
    (h4 : Tendsto (fun s => (gate (a s) (g s) ⬝ᵥ gate (a s) (g s)) / N s) F (𝓝 δ))
    {u : ∀ s, Fin (D s) → ℝ}
    (hu : ∀ s, u s = gate (a s) (c • (((b s ⬝ᵥ b s)⁻¹ * (vz s - g s ⬝ᵥ b s)) • b s + g s)) + b s) :
    Tendsto (fun s => (u s ⬝ᵥ u s) / N s) F (𝓝 ((μ / β + 1) ^ 2 * β + c ^ 2 * δ))
      ∧ Tendsto (fun s => (b s ⬝ᵥ u s) / N s) F (𝓝 ((μ / β + 1) * β)) := by
  -- the coefficient `α_l` of (34)
  set α : ι → ℝ := fun s => c * ((b s ⬝ᵥ b s)⁻¹ * (vz s - g s ⬝ᵥ b s)) with hα
  have hαlim : Tendsto α F (𝓝 (μ / β)) := by
    have h := (h2.sub (h3.const_mul c)).div h1 hβ
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hN] with s hs
    simp only [hα, Pi.div_apply]
    rcases eq_or_ne (b s ⬝ᵥ b s) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hu' : ∀ s, u s = (α s + 1) • b s + c • gate (a s) (g s) := fun s => by
    rw [hu, smul_add, gate_add, smul_smul]
    have e : ∀ (r : ℝ) (x : Fin (D s) → ℝ), gate (a s) (r • x) = r • gate (a s) x := fun r x => by
      ext i; simp only [gate, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [e, e, hab, add_smul, one_smul]
    abel
  have hbg : ∀ s, gate (a s) (g s) ⬝ᵥ b s = g s ⬝ᵥ b s := fun s => by
    rw [gate_dot, hab]
  have hbg' : ∀ s, b s ⬝ᵥ gate (a s) (g s) = g s ⬝ᵥ b s := fun s => by
    rw [dotProduct_comm, hbg]
  have hα1 := hαlim.add_const 1
  constructor
  · have h := (((hα1.pow 2).mul h1).add (((hα1.mul_const (2 * c)).mul h3))).add (h4.const_mul (c ^ 2))
    rw [mul_zero, add_zero] at h
    refine h.congr fun s => ?_
    rw [hu']
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hbg,
      hbg']
    ring
  · have h := (hα1.mul h1).add (h3.const_mul c)
    rw [mul_zero, add_zero] at h
    refine h.congr fun s => ?_
    rw [hu']
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hbg']
    ring

/-- Steps 4 and 5 of the proof: the response after the block. Here `f` is the fresh second matrix
applied to `w_l`, `r = ‖p^l‖²/n` and `bw = b_lᵀ w_l`. -/
lemma second_matrix_limits {m : ι → ℕ} {z Y f z' : ∀ s, Fin (m s) → ℝ} {r bw : ι → ℝ}
    {t y η ω r0 p : ℝ} (hy : y ≠ 0) (hN : ∀ᶠ s in F, N s ≠ 0)
    (hz' : ∀ s, z' s = z s + r s • Y s
      + (((Y s ⬝ᵥ Y s)⁻¹ * (bw s - f s ⬝ᵥ Y s)) • Y s + f s))
    (h1 : Tendsto (fun s => (z s ⬝ᵥ z s) / N s) F (𝓝 t))
    (h2 : Tendsto (fun s => (Y s ⬝ᵥ Y s) / N s) F (𝓝 y))
    (h3 : Tendsto (fun s => bw s / N s) F (𝓝 η))
    (h4 : Tendsto (fun s => (f s ⬝ᵥ Y s) / N s) F (𝓝 0))
    (h5 : Tendsto (fun s => (f s ⬝ᵥ z s) / N s) F (𝓝 0))
    (h6 : Tendsto (fun s => (f s ⬝ᵥ f s) / N s) F (𝓝 ω))
    (h7 : Tendsto r F (𝓝 r0))
    (h8 : Tendsto (fun s => (z s ⬝ᵥ Y s) / N s) F (𝓝 p)) :
    Tendsto (fun s => (z' s ⬝ᵥ z' s) / N s) F
        (𝓝 (t + 2 * (r0 + η / y) * p + (r0 + η / y) ^ 2 * y + ω))
      ∧ ∀ (X : ∀ s, Fin (m s) → ℝ) (p' y' : ℝ),
          Tendsto (fun s => (z s ⬝ᵥ X s) / N s) F (𝓝 p') →
          Tendsto (fun s => (Y s ⬝ᵥ X s) / N s) F (𝓝 y') →
          Tendsto (fun s => (f s ⬝ᵥ X s) / N s) F (𝓝 0) →
          Tendsto (fun s => (z' s ⬝ᵥ X s) / N s) F (𝓝 (p' + (r0 + η / y) * y')) := by
  -- the coefficient of `Ỹ^l`, which tends to `ΔM_l`
  set κ : ι → ℝ := fun s => r s + (Y s ⬝ᵥ Y s)⁻¹ * (bw s - f s ⬝ᵥ Y s) with hκ
  have hκlim : Tendsto κ F (𝓝 (r0 + η / y)) := by
    have h := h7.add ((h3.sub h4).div h2 hy)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hN] with s hs
    simp only [hκ, Pi.div_apply]
    congr 1
    rcases eq_or_ne (Y s ⬝ᵥ Y s) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hz'' : ∀ s, z' s = z s + κ s • Y s + f s := fun s => by
    rw [hz']; simp only [hκ, add_smul]; abel
  constructor
  · have h := ((((h1.add ((hκlim.const_mul 2).mul h8)).add ((hκlim.pow 2).mul h2)).add h6).add
      (h5.const_mul 2)).add ((hκlim.const_mul 2).mul h4)
    rw [mul_zero, mul_zero, add_zero, add_zero] at h
    refine h.congr fun s => ?_
    rw [hz'']
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (z s) (f s), dotProduct_comm (Y s) (f s), dotProduct_comm (Y s) (z s)]
    ring
  · intro X p' y' i1 i2 i3
    have h := (i1.add (hκlim.mul i2)).add i3
    rw [add_zero] at h
    refine h.congr fun s => ?_
    rw [hz'']
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

end analysis

/-! ## The reduced response (27) -/

section defs

variable {n d L : ℕ}

/-- `z̃^l` of (27), for given backward vectors `Y, b` and weights `B, A`. -/
noncomputable def zred (c : ℕ → ℝ) (a : Fin L → Fin d → ℝ) (Y : ℕ → Fin n → ℝ) (b : Fin L → Fin d → ℝ)
    (B : Fin L → Matrix (Fin n) (Fin d) ℝ) (A : Fin L → Matrix (Fin d) (Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => if h : l < L then
      zred c a Y b B A l
        + ((relu (a (Fin.rev ⟨l, h⟩)) ⬝ᵥ relu (a (Fin.rev ⟨l, h⟩))) / n) • Y (Fin.rev ⟨l, h⟩ : Fin L)
        + B (Fin.rev ⟨l, h⟩) *ᵥ (gate (a (Fin.rev ⟨l, h⟩))
            (c (Fin.rev ⟨l, h⟩ : Fin L) • (A (Fin.rev ⟨l, h⟩) *ᵥ zred c a Y b B A l))
          + b (Fin.rev ⟨l, h⟩))
    else zred c a Y b B A l

lemma zred_congr {c : ℕ → ℝ} {a : Fin L → Fin d → ℝ} {Y : ℕ → Fin n → ℝ} {b : Fin L → Fin d → ℝ}
    {B B' : Fin L → Matrix (Fin n) (Fin d) ℝ} {A A' : Fin L → Matrix (Fin d) (Fin n) ℝ} {l : ℕ}
    (hB : ∀ i : Fin L, L ≤ i + l → B' i = B i) (hA : ∀ i : Fin L, L ≤ i + l → A' i = A i) :
    zred c a Y b B' A' l = zred c a Y b B A l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have ih' := ih (fun i hi => hB i (by omega)) (fun i hi => hA i (by omega))
    simp only [zred]
    split_ifs with h
    · have hr : L ≤ (Fin.rev ⟨l, h⟩ : Fin L) + (l + 1) := (rev_add h).ge
      rw [ih', hB _ hr, hA _ hr]
    · exact ih'

lemma measurable_zred {Ω : Type*} [MeasurableSpace Ω] (c : ℕ → ℝ) {a : Ω → Fin L → Fin d → ℝ}
    {Y : Ω → ℕ → Fin n → ℝ} {b : Ω → Fin L → Fin d → ℝ}
    {B : Ω → Fin L → Matrix (Fin n) (Fin d) ℝ} {A : Ω → Fin L → Matrix (Fin d) (Fin n) ℝ}
    (ha : ∀ j, Measurable fun ω => a ω j) (hY : ∀ j, Measurable fun ω => Y ω j)
    (hb : ∀ j, Measurable fun ω => b ω j) (hB : ∀ j, Measurable fun ω => B ω j)
    (hA : ∀ j, Measurable fun ω => A ω j) (l : ℕ) :
    Measurable fun ω => zred c (a ω) (Y ω) (b ω) (B ω) (A ω) l := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    simp only [zred]
    split_ifs with h
    · refine (ih.add (measurable_smul_vec ?_ (hY _))).add (measurable_mulVec (hB _) ?_)
      · exact (measurable_dot (measurable_relu (ha _)) (measurable_relu (ha _))).div_const _
      · exact (measurable_gate (ha _) (measurable_smul_vec measurable_const (measurable_mulVec (hA _) ih))).add
          (hb _)
    · exact ih

/-- `z̃^l` on the sample drawn in advance. -/
noncomputable def Draw.z (q0 : ℝ) (ω : Draw n d L) (l : ℕ) : Fin n → ℝ :=
  zred (cc q0 L) ω.a (ω.Y q0) (ω.b q0) ω.B ω.A l

/-! ## The extended sample -/

/-- The draws together with the residual matrices `G_B, G_A` of (30). -/
abbrev Ext (n d L : ℕ) : Type :=
  Draw n d L × ((Fin L → Matrix (Fin n) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin n) ℝ))

/-- The residual matrices are independent of the draws and have the law of the weights. -/
noncomputable def extLaw (n d L : ℕ) : Measure (Ext n d L) :=
  (drawLaw n d L).prod (weightLaw n d L (d : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹)

instance : IsProbabilityMeasure (extLaw n d L) := by unfold extLaw; infer_instance

/-- The draws with both families of weights resampled as in (30). -/
noncomputable def Ext.hat (q0 : ℝ) (e : Ext n d L) : Draw n d L :=
  (e.1.1, (Bhat (cc q0 L) e.1.a (top q0 L e.1.w) e.1.B e.1.A e.2.1,
    Ahat (cc q0 L) e.1.a (top q0 L e.1.w) e.1.B e.1.A e.2.2))

/-- Regrouping a product of four factors. -/
lemma measurePreserving_regroup {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun w : (α × β) × (γ × δ) => ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving (fun w : β × (γ × δ) => (w.2.1, (w.1, w.2.2)))
      (μb.prod (μc.prod μd)) (μc.prod (μb.prod μd)) := by
    have e1 := (measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc
    have e2 := (Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd)
    exact (measurePreserving_prodAssoc μc μb μd).comp (e2.comp e1)
  have h3 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  exact h3.comp (((MeasurePreserving.id μa).prod h2).comp h1)

/-- **Lemma 4.1(b)** in the form used here: resampling preserves the law of the draws. -/
theorem measurePreserving_extHat (q0 : ℝ) :
    MeasurePreserving (Ext.hat q0 : Ext n d L → Draw n d L) (extLaw n d L) (drawLaw n d L) := by
  have h := backward_conditioning (L := L) (n := n) (d := d)
    ((Measure.pi fun _ : Fin L => gaussVec d 1).prod (gaussVec n 1)) (cc q0 L)
    (a := fun h => h.1) (y₀ := fun h => top q0 L h.2) measurable_fst
    (measurable_top.comp measurable_snd) (d : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹
  have e1 := measurePreserving_prodAssoc ((Measure.pi fun _ : Fin L => gaussVec d 1).prod (gaussVec n 1))
    (weightLaw n d L (d : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹) (weightLaw n d L (d : ℝ≥0)⁻¹ (n : ℝ≥0)⁻¹)
  have e2 := measurePreserving_regroup (Measure.pi fun _ : Fin L => gaussMat n d (d : ℝ≥0)⁻¹)
    (Measure.pi fun _ : Fin L => gaussMat d n (n : ℝ≥0)⁻¹)
    (Measure.pi fun _ : Fin L => gaussMat n d (d : ℝ≥0)⁻¹)
    (Measure.pi fun _ : Fin L => gaussMat d n (n : ℝ≥0)⁻¹)
  have e3 := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin L)
    (fun _ => gaussMat n d (d : ℝ≥0)⁻¹) (fun _ => gaussMat n d (d : ℝ≥0)⁻¹)).symm _
  have e4 := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin L)
    (fun _ => gaussMat d n (n : ℝ≥0)⁻¹) (fun _ => gaussMat d n (n : ℝ≥0)⁻¹)).symm _
  exact h.comp (((MeasurePreserving.id _).prod ((e3.prod e4).comp e2)).comp e1)

/-- The response driven by the resampled weights. -/
noncomputable def Ext.z (q0 : ℝ) (e : Ext n d L) (l : ℕ) : Fin n → ℝ :=
  zred (cc q0 L) e.1.a (e.1.Y q0) (e.1.b q0) (e.hat q0).B (e.hat q0).A l

/-- The backward vectors do not change, so this is the response of the resampled draws. -/
lemma Ext.hat_z (q0 : ℝ) (e : Ext n d L) (l : ℕ) : (e.hat q0).z q0 l = e.z q0 l := by
  have h1 : (e.hat q0).Y q0 = e.1.Y q0 := funext fun j => Yred_hat _ _ j
  have h2 : (e.hat q0).b q0 = e.1.b q0 := funext fun j => bred_hat _ _ j
  rw [Draw.z, h1, h2]; rfl

end defs

/-! ## The induction over the blocks -/

section induction

variable {d : ℕ → ℕ} {L : ℕ} {q0 ρ : ℝ}

/-- The extended laws along a sequence of widths `n`, `d n`. -/
noncomputable abbrev extSeq (d : ℕ → ℕ) (L n : ℕ) : Measure (Ext n (d n) L) := extLaw n (d n) L

/-- Replacing the residual matrix `G_B` of index `j`. -/
abbrev setGB (j : Fin L) (n : ℕ) (p : Ext n (d n) L × Matrix (Fin n) (Fin (d n)) ℝ) :
    Ext n (d n) L := (p.1.1, (update p.1.2.1 j p.2, p.1.2.2))

/-- Replacing the residual matrix `G_A` of index `j`. -/
abbrev setGA (j : Fin L) (n : ℕ) (p : Ext n (d n) L × Matrix (Fin (d n)) (Fin n) ℝ) :
    Ext n (d n) L := (p.1.1, (p.1.2.1, update p.1.2.2 j p.2))

lemma fresh_GB (j : Fin L) : Fresh (m := fun n => n) (k := d) (extSeq d L) (fun s => s.2.2.1 j)
    (fun n => (d n : ℝ≥0)⁻¹) (setGB j) where
  pres n := resample_snd (resample_fst (resample_pi (fun _ => gaussMat n (d n) (d n : ℝ≥0)⁻¹) j))
  get n ω g := by simp [setGB]
  meas n := (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)

lemma fresh_GA (j : Fin L) : Fresh (m := d) (k := fun n => n) (extSeq d L) (fun s => s.2.2.2 j)
    (fun n => (n : ℝ≥0)⁻¹) (setGA j) where
  pres n := resample_snd (resample_snd (resample_pi (fun _ => gaussMat (d n) n (n : ℝ≥0)⁻¹) j))
  get n ω g := by simp [setGA]
  meas n := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

/-- Limits for the draws hold on the extended sample. -/
lemma tendsto_ext {X : (Σ n, Draw n (d n) L) → ℝ} {c : ℝ}
    (h : Tendsto X (whp (lawSeq d L)) (𝓝 c)) :
    Tendsto (fun s : Σ n, Ext n (d n) L => X ⟨s.1, s.2.1⟩) (whp (extSeq d L)) (𝓝 c) :=
  h.comp (tendsto_map_whp fun _ => measurePreserving_fst)

lemma Bhat_update {n d : ℕ} {c : ℕ → ℝ} {a : Fin L → Fin d → ℝ} {y₀ : Fin n → ℝ}
    {B : Fin L → Matrix (Fin n) (Fin d) ℝ} {A : Fin L → Matrix (Fin d) (Fin n) ℝ}
    {G : Fin L → Matrix (Fin n) (Fin d) ℝ} {i j : Fin L} (h : i ≠ j) (G' : Matrix (Fin n) (Fin d) ℝ) :
    Bhat c a y₀ B A (update G j G') i = Bhat c a y₀ B A G i := by
  simp only [Bhat, update_of_ne h]

lemma Ahat_update {n d : ℕ} {c : ℕ → ℝ} {a : Fin L → Fin d → ℝ} {y₀ : Fin n → ℝ}
    {B : Fin L → Matrix (Fin n) (Fin d) ℝ} {A : Fin L → Matrix (Fin d) (Fin n) ℝ}
    {G : Fin L → Matrix (Fin d) (Fin n) ℝ} {i j : Fin L} (h : i ≠ j) (G' : Matrix (Fin d) (Fin n) ℝ) :
    Ahat c a y₀ B A (update G j G') i = Ahat c a y₀ B A G i := by
  simp only [Ahat, update_of_ne h]

/-- The response after `l` blocks does not depend on the residual matrices of later blocks. -/
lemma known_z_setGB (q0 : ℝ) {l : ℕ} {j : Fin L} (h : j + l < L) :
    Known (m := fun n => n) (setGB (d := d) j) fun s => s.2.z q0 l := fun _ _ _ =>
  zred_congr (fun i hi => Bhat_update (fun hij => by rw [hij] at hi; omega) _) (fun _ _ => rfl)

lemma known_z_setGA (q0 : ℝ) {l : ℕ} {j : Fin L} (h : j + l < L) :
    Known (m := fun n => n) (setGA (d := d) j) fun s => s.2.z q0 l := fun _ _ _ =>
  zred_congr (fun _ _ => rfl) (fun i hi => Ahat_update (fun hij => by rw [hij] at hi; omega) _)

/-- The vector `w_l` of (27), which enters the second matrix of the block. -/
noncomputable def Ext.u {n d : ℕ} (q0 : ℝ) (e : Ext n d L) (l : ℕ) (j : Fin L) : Fin d → ℝ :=
  gate (e.1.a j) (cc q0 L j • ((e.hat q0).A j *ᵥ e.z q0 l)) + e.1.b q0 j

lemma known_u_setGB (q0 : ℝ) {l : ℕ} {j : Fin L} (h : j + l < L) :
    Known (m := d) (setGB (d := d) j) fun s => s.2.u q0 l j := fun n ω G => by
  have hz := known_z_setGB (d := d) q0 h n ω G
  simp only at hz
  simp only [Ext.u, hz]
  rfl

lemma measV_extz (q0 : ℝ) (l : ℕ) :
    MeasV (m := fun n => n) fun s : Σ n, Ext n (d n) L => s.2.z q0 l := fun n => by
  have hh := (measurePreserving_extHat (n := n) (d := d n) (L := L) q0).measurable
  exact measurable_zred _ (fun j => (measV_a j n).comp measurable_fst)
    (fun j => (measV_Y q0 j n).comp measurable_fst) (fun j => (measV_b q0 j n).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp (Draw.measurable_B.comp hh))
    (fun j => (measurable_pi_apply j).comp (Draw.measurable_A.comp hh)) l

lemma measV_u (q0 : ℝ) (l : ℕ) (j : Fin L) :
    MeasV (m := d) fun s : Σ n, Ext n (d n) L => s.2.u q0 l j := fun n => by
  have hh := (measurePreserving_extHat (n := n) (d := d n) (L := L) q0).measurable
  exact (measurable_gate ((measV_a j n).comp measurable_fst) (measurable_smul_vec measurable_const
    (measurable_mulVec ((measurable_pi_apply j).comp (Draw.measurable_A.comp hh))
      (measV_extz q0 l n)))).add ((measV_b q0 j n).comp measurable_fst)

lemma measV_ext_a (j : Fin L) : MeasV (m := d) fun s : Σ n, Ext n (d n) L => s.2.1.a j :=
  fun n => (measV_a j n).comp measurable_fst

lemma measV_ext_b (q0 : ℝ) (j : Fin L) :
    MeasV (m := d) fun s : Σ n, Ext n (d n) L => s.2.1.b q0 j :=
  fun n => (measV_b q0 j n).comp measurable_fst

lemma measV_ext_Y (q0 : ℝ) (j : ℕ) :
    MeasV (m := fun n => n) fun s : Σ n, Ext n (d n) L => s.2.1.Y q0 j :=
  fun n => (measV_Y q0 j n).comp measurable_fst

lemma known_ext_a (i j : Fin L) : Known (m := d) (setGA (d := d) j) fun s => s.2.1.a i :=
  fun _ _ _ => rfl

lemma known_ext_b (q0 : ℝ) (i j : Fin L) :
    Known (m := d) (setGA (d := d) j) fun s => s.2.1.b q0 i := fun _ _ _ => rfl

lemma known_ext_Y (q0 : ℝ) (i : ℕ) (j : Fin L) :
    Known (m := fun n => n) (setGB (d := d) j) fun s => s.2.1.Y q0 i := fun _ _ _ => rfl

/-- (34): the first matrix of the block, resampled and applied to the response. -/
lemma Ext.u_eq {n d : ℕ} (q0 : ℝ) (e : Ext n d L) (l : ℕ) (j : Fin L) :
    e.u q0 l j = gate (e.1.a j) (cc q0 L j •
      (((e.1.b q0 j ⬝ᵥ e.1.b q0 j)⁻¹ * (((e.1.A j)ᵀ *ᵥ e.1.b q0 j) ⬝ᵥ e.z q0 l
        - (e.2.2 j *ᵥ e.z q0 l) ⬝ᵥ e.1.b q0 j)) • e.1.b q0 j + e.2.2 j *ᵥ e.z q0 l)) + e.1.b q0 j := by
  have h : (e.hat q0).A j = resample (e.1.b q0 j) (e.1.A j) (e.2.2 j) := rfl
  rw [Ext.u, h, resample_mulVec]

lemma gate_b {n d : ℕ} (q0 : ℝ) (ω : Draw n d L) (j : Fin L) : gate (ω.a j) (ω.b q0 j) = ω.b q0 j :=
  gate_gate _ _

/-- (38): the second matrix of the block, resampled and applied to `w_l`. -/
lemma Ext.z_succ {n d : ℕ} (q0 : ℝ) (e : Ext n d L) {l : ℕ} (h : l < L) :
    e.z q0 (l + 1) = e.z q0 l
      + ((relu (e.1.a (Fin.rev ⟨l, h⟩)) ⬝ᵥ relu (e.1.a (Fin.rev ⟨l, h⟩))) / n)
          • e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L)
      + (((e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L) ⬝ᵥ e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L))⁻¹
            * (e.1.b q0 (Fin.rev ⟨l, h⟩) ⬝ᵥ e.u q0 l (Fin.rev ⟨l, h⟩)
              - (e.2.1 (Fin.rev ⟨l, h⟩) *ᵥ e.u q0 l (Fin.rev ⟨l, h⟩))
                  ⬝ᵥ e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L))) • e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L)
          + e.2.1 (Fin.rev ⟨l, h⟩) *ᵥ e.u q0 l (Fin.rev ⟨l, h⟩)) := by
  have e1 : e.z q0 (l + 1) = e.z q0 l
      + ((relu (e.1.a (Fin.rev ⟨l, h⟩)) ⬝ᵥ relu (e.1.a (Fin.rev ⟨l, h⟩))) / n)
          • e.1.Y q0 (Fin.rev ⟨l, h⟩ : Fin L)
      + (e.hat q0).B (Fin.rev ⟨l, h⟩) *ᵥ e.u q0 l (Fin.rev ⟨l, h⟩) := by
    simp only [Ext.z, zred, h, dite_true, Ext.u]
  rw [e1]
  generalize (Fin.rev ⟨l, h⟩ : Fin L) = j
  have hB : (e.hat q0).B j = resample (e.1.Y q0 j) (e.1.B j) (e.2.1 j) := rfl
  have hg : gate (e.1.a j) (e.u q0 l j) = e.u q0 l j := by
    rw [Ext.u, gate_add, gate_gate, gate_b]
  have hbw : ((e.1.B j)ᵀ *ᵥ e.1.Y q0 j) ⬝ᵥ e.u q0 l j = e.1.b q0 j ⬝ᵥ e.u q0 l j := by
    conv_lhs => rw [← hg]
    rw [← gate_dot]; rfl
  rw [hB, resample_mulVec, hbw]

/-- (22) on the extended sample. -/
lemma gate_limits_ext (hρ : 0 < ρ) (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) (j : Fin L) :
    Tendsto (fun s : Σ n, Ext n (d n) L => cnt (s.2.1.a j) / s.1) (whp (extSeq d L)) (𝓝 (ρ / 2))
      ∧ Tendsto (fun s : Σ n, Ext n (d n) L => (relu (s.2.1.a j) ⬝ᵥ relu (s.2.1.a j)) / s.1)
          (whp (extSeq d L)) (𝓝 (ρ / 2)) :=
  ⟨tendsto_ext (X := fun s => cnt (s.2.a j) / s.1) (gate_limits hρ hd j).1,
    tendsto_ext (X := fun s => (relu (s.2.a j) ⬝ᵥ relu (s.2.a j)) / s.1) (gate_limits hρ hd j).2⟩

/-- Lemma 3.6(i), (ii) on the extended sample. -/
lemma backward_limits_ext (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {i j : ℕ} (hj : j ≤ L) (hi : i ≤ j) :
    Tendsto (fun s : Σ n, Ext n (d n) L => (s.2.1.Y q0 j ⬝ᵥ s.2.1.Y q0 i) / s.1)
      (whp (extSeq d L)) (𝓝 (1 / q q0 (L - i))) :=
  (tendsto_ext (X := fun s => (s.2.Y q0 i ⬝ᵥ s.2.Y q0 j) / s.1)
    (backward_limits hq hρ hd hj i hi)).congr fun s => by rw [dotProduct_comm]

lemma b_limit_ext (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) (j : Fin L) :
    Tendsto (fun s : Σ n, Ext n (d n) L => (s.2.1.b q0 j ⬝ᵥ s.2.1.b q0 j) / s.1)
      (whp (extSeq d L)) (𝓝 (1 / q q0 (L - j) / 2)) :=
  tendsto_ext (X := fun s => (s.2.b q0 j ⬝ᵥ s.2.b q0 j) / s.1) (b_limit hq hρ hd j)

/-- **Proposition 4.2**: the squared length of the reduced response tends to `T_l`, and its inner
products with the backward states are those of `∑_{i ≤ l} ΔM_i Ỹ^i`. -/
theorem response_limits (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Ext n (d n) L => (s.2.z q0 l ⬝ᵥ s.2.z q0 l) / s.1) (whp (extSeq d L))
        (𝓝 (T q0 ρ l))
      ∧ ∀ i ≤ L - l, Tendsto (fun s : Σ n, Ext n (d n) L => (s.2.z q0 l ⬝ᵥ s.2.1.Y q0 i) / s.1)
          (whp (extSeq d L)) (𝓝 (M q0 ρ l / q q0 (L - i))) := by
  induction l with
  | zero =>
    refine ⟨?_, fun i _ => ?_⟩
    · refine tendsto_const_nhds.congr fun s => ?_
      simp [Ext.z, zred, T]
    · refine tendsto_const_nhds.congr fun s => ?_
      simp [Ext.z, zred, M, tau]
  | succ l ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h : l < L := by omega
    have hjv := rev_add h
    have hzs := fun s : Σ n, Ext n (d n) L => s.2.z_succ q0 h
    generalize (Fin.rev ⟨l, h⟩ : Fin L) = j at hjv hzs
    have hjl : (j : ℕ) + l < L := by omega
    have hN : ∀ᶠ s : Σ n, Ext n (d n) L in whp (extSeq d L), (s.1 : ℝ) ≠ 0 := by
      filter_upwards [eventually_whp_det (eventually_gt_atTop 0)] with s hs
      exact_mod_cast hs.ne'
    have hLj : L - j = l + 1 := by omega
    have hLj' : L - (j + 1) = l := by omega
    have hq1 := q_pos hq l
    have hq2 := q_pos hq (l + 1)
    have hqq : q q0 (l + 1) = q q0 l + 1 / 2 := rfl
    have hc : cc q0 L j ^ 2 = 1 / q q0 l := by
      rw [cc, show L - (j : ℕ) - 1 = l by omega, inv_pow, Real.sq_sqrt hq1.le, one_div]
    -- backward limits on the extended sample
    have hb := b_limit_ext hq hρ hd j
    have hYY := backward_limits_ext hq hρ hd j.2.le (le_refl (j : ℕ))
    rw [hLj] at hb hYY
    -- (33), first limit: `⟨z, G^l⟩ₙ`
    have hvz : Tendsto (fun s : Σ n, Ext n (d n) L =>
        cc q0 L j * (((s.2.1.A j)ᵀ *ᵥ s.2.1.b q0 j) ⬝ᵥ s.2.z q0 l) / s.1) (whp (extSeq d L))
        (𝓝 (M q0 ρ l / q q0 l - M q0 ρ l / q q0 (l + 1))) := by
      have h1 := (i2 (j + 1) (by omega)).sub (i2 j (by omega))
      rw [hLj, hLj'] at h1
      refine h1.congr fun s => ?_
      rw [Draw.Y_succ, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (s.2.z q0 l) ((s.2.1.A j)ᵀ *ᵥ _)]
      ring
    -- the fresh first matrix
    have hz2 := tendsto_inv_n_mul i1
    have hgb := (fresh_GA j).inner (known_z_setGA q0 hjl) (known_ext_b q0 j j) (measV_extz q0 l)
      (measV_ext_b q0 j) hz2 hb
    have hgg := (fresh_GA j).normSq (known_z_setGA q0 hjl) (known_ext_a j j) (measV_extz q0 l)
      (measV_ext_a j) hz2 (gate_limits_ext hρ hd j).1
    obtain ⟨huu, hbu⟩ := first_matrix_limits (D := fun s : Σ n, Ext n (d n) L => d s.1)
      (N := fun s => (s.1 : ℝ)) (a := fun s => s.2.1.a j) (b := fun s => s.2.1.b q0 j)
      (g := fun s => s.2.2.2 j *ᵥ s.2.z q0 l) (u := fun s => s.2.u q0 l j)
      (vz := fun s => ((s.2.1.A j)ᵀ *ᵥ s.2.1.b q0 j) ⬝ᵥ s.2.z q0 l) (c := cc q0 L j)
      (fun s => gate_b q0 s.2.1 j) (by positivity) hN hb hvz hgb hgg (fun s => s.2.u_eq q0 l j)
    -- the fresh second matrix
    have hu2 := tendsto_inv_d_mul hρ hd huu
    have hfz := (fresh_GB j).inner (known_u_setGB q0 hjl) (known_z_setGB q0 hjl) (measV_u q0 l j)
      (measV_extz q0 l) hu2 i1
    have hff := (fresh_GB j).normSq_full (known_u_setGB q0 hjl) (measV_u q0 l j) hu2 self_ratio
    have hfY : ∀ i ≤ (j : ℕ), Tendsto (fun s : Σ n, Ext n (d n) L =>
        ((s.2.2.1 j *ᵥ s.2.u q0 l j) ⬝ᵥ s.2.1.Y q0 i) / s.1) (whp (extSeq d L)) (𝓝 0) := fun i hi =>
      (fresh_GB j).inner (known_u_setGB q0 hjl) (known_ext_Y q0 i j) (measV_u q0 l j)
        (measV_ext_Y q0 i) hu2 (backward_limits_ext hq hρ hd (by omega) (le_refl i))
    have hzY := i2 j (by omega)
    rw [hLj] at hzY
    obtain ⟨f1, f2⟩ := second_matrix_limits (m := fun s : Σ n, Ext n (d n) L => s.1)
      (N := fun s => (s.1 : ℝ)) (z := fun s => s.2.z q0 l) (Y := fun s => s.2.1.Y q0 j)
      (f := fun s => s.2.2.1 j *ᵥ s.2.u q0 l j) (z' := fun s => s.2.z q0 (l + 1))
      (r := fun s => (relu (s.2.1.a j) ⬝ᵥ relu (s.2.1.a j)) / s.1)
      (bw := fun s => s.2.1.b q0 j ⬝ᵥ s.2.u q0 l j) (by positivity) hN hzs i1 hYY hbu
      (hfY j le_rfl) hfz hff (gate_limits_ext hρ hd j).2 hzY
    -- the limiting scalars
    have hTM : M q0 ρ l = q q0 l * tau q0 ρ l := rfl
    have hTM' : M q0 ρ (l + 1) = q q0 (l + 1) * tau q0 ρ (l + 1) := rfl
    have htau : tau q0 ρ (l + 1) = tau q0 ρ l + lam ρ / q q0 (l + 1) := rfl
    have hT : T q0 ρ (l + 1) = T q0 ρ l + (M q0 ρ (l + 1) ^ 2 - M q0 ρ l ^ 2) / q q0 (l + 1)
      + (T q0 ρ l / (2 * q q0 l) + (1 + tau q0 ρ l) ^ 2 / (2 * ρ * q q0 (l + 1))) := rfl
    refine ⟨?_, fun i hi => ?_⟩
    · convert f1 using 2
      rw [hT, hTM', hTM, htau, hc, lam, hqq]
      rw [hqq] at hq2
      field_simp
      ring
    · have hij : i ≤ (j : ℕ) := by omega
      have := f2 (fun s => s.2.1.Y q0 i) _ _ (i2 i (by omega))
        (backward_limits_ext hq hρ hd j.2.le hij) (hfY i hij)
      convert this using 2
      have hqi := q_pos hq (L - i)
      rw [hTM', hTM, htau, lam, hqq]
      rw [hqq] at hq2
      field_simp
      ring

end induction

end NeuronStat
