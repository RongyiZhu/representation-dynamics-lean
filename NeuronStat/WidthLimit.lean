import NeuronStat.Coupling

/-!
# Theorem 1(i): the width limit

The last step transfers the limits from the draws to the network with Gaussian weights. Two things
are needed: the weights built from the draws have the law (4) (`measurePreserving_weights`), and the
quantities in the theorem are measurable functions of the weights.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Function
open scoped NNReal ENNReal Topology

namespace NeuronStat

/-! ## Measurability of the signals -/

section measurable

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A random network whose input, weights and readout are measurable. -/
structure MeasNet (N : Ω → Net n d) : Prop where
  x0 : Measurable fun ω => (N ω).x0
  W1 : ∀ l, Measurable fun ω => (N ω).W1 l
  W2 : ∀ l, Measurable fun ω => (N ω).W2 l
  V : Measurable fun ω => (N ω).V

variable {N : Ω → Net n d} (h : MeasNet N)

include h

lemma MeasNet.x (l : ℕ) : Measurable fun ω => (N ω).x l := by
  induction l with
  | zero => exact h.x0
  | succ l ih => exact ih.add (measurable_mulVec (h.W2 _) (measurable_relu
      (measurable_mulVec (h.W1 _) (measurable_LN ih))))

lemma MeasNet.u (l : ℕ) : Measurable fun ω => (N ω).u l := measurable_LN (h.x l)

lemma MeasNet.a (l : ℕ) : Measurable fun ω => (N ω).a l := measurable_mulVec (h.W1 l) (h.u _)

lemma MeasNet.p (l : ℕ) : Measurable fun ω => (N ω).p l := measurable_relu (h.a l)

lemma MeasNet.kOf (l : ℕ) {Y : Ω → Fin n → ℝ} (hY : Measurable Y) :
    Measurable fun ω => (N ω).kOf l (Y ω) :=
  measurable_gate (h.a l) (measurable_transpose_mulVec (h.W2 l) hY)

lemma MeasNet.Yback (L j : ℕ) : Measurable fun ω => (N ω).Yback L j := by
  induction j with
  | zero => exact measurable_J (h.x L) (measurable_smul_vec measurable_const h.V)
  | succ j ih => exact ih.add (measurable_J (h.x _)
      (measurable_transpose_mulVec (h.W1 _) (h.kOf _ ih)))

lemma MeasNet.Y (L l : ℕ) : Measurable fun ω => (N ω).Y L l := h.Yback L (L - l)

lemma MeasNet.k (L l : ℕ) : Measurable fun ω => (N ω).k L l := h.kOf l (h.Y L l)

lemma MeasNet.z (L l : ℕ) : Measurable fun ω => (N ω).z L l := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    refine ((ih.add ?_).add ?_).add ?_
    · exact measurable_mulVec (h.W2 _) (measurable_gate (h.a _)
        (measurable_mulVec (h.W1 _) (measurable_J (h.x _) ih)))
    · exact measurable_smul_vec ((measurable_dot (h.p _) (h.p _)).div_const _) (h.Y L _)
    · exact measurable_mulVec (h.W2 _) (measurable_gate (h.a _)
        (measurable_transpose_mulVec (h.W2 _) (h.Y L _)))

omit h in
lemma measurable_frob {m k : ℕ} {a : Ω → Fin m → ℝ} {b : Ω → Fin k → ℝ} (ha : Measurable a)
    (hb : Measurable b) (c : ℝ) : Measurable fun ω =>
      frob (c • vecMulVec (a ω) (b ω)) (c • vecMulVec (a ω) (b ω)) := by
  have e : ∀ i j, Measurable fun ω => (c • vecMulVec (a ω) (b ω)) i j := fun i j => by
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact (((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply j).comp hb)).const_mul c
  unfold frob
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (e i j).mul (e i j)

lemma MeasNet.tauHat (L l : ℕ) : Measurable fun ω => (N ω).tauHat L l :=
  (Finset.measurable_sum _ fun _ _ => (measurable_frob (h.k L _) (h.u _) _).add
    (measurable_frob (h.Y L _) (h.p _) _)).div_const _

lemma MeasNet.regular (L : ℕ) : MeasurableSet {ω | (N ω).Regular L} := by
  have e : {ω | (N ω).Regular L} = (⋂ l ∈ {l | l ≤ L}, {ω | 0 < sigma ((N ω).x l)})
      ∩ ⋂ l ∈ {l | 1 ≤ l ∧ l ≤ L}, ⋂ i, {ω | (N ω).a l i ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun r => ⟨r.sigma_pos, fun l hl => r.no_kink l hl.1 hl.2⟩,
      fun r => ⟨r.1, fun l h1 h2 => r.2 l ⟨h1, h2⟩⟩⟩
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter (Set.to_countable _) fun l _ =>
      measurableSet_lt measurable_const (measurable_sigma (h.x l))
  · refine MeasurableSet.biInter (Set.to_countable _) fun l _ => MeasurableSet.iInter fun i => ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp (h.a l)) measurable_const).compl

omit h in
/-- The network is a measurable function of its weights. -/
lemma measNet_mkNet {L : ℕ} (x0 : Fin n → ℝ) : MeasNet (mkNet x0 : Weights n d L → Net n d) where
  x0 := measurable_const
  W1 l := by
    cases l with
    | zero => exact measurable_const
    | succ l =>
      by_cases hl : l < L
      · simp only [mkNet, hl, dite_true]
        exact (measurable_pi_apply (⟨l, hl⟩ : Fin L)).comp measurable_fst
      · simp only [mkNet, hl, dite_false]
        exact measurable_const
  W2 l := by
    cases l with
    | zero => exact measurable_const
    | succ l =>
      by_cases hl : l < L
      · simp only [mkNet, hl, dite_true]
        exact (measurable_pi_apply (⟨l, hl⟩ : Fin L)).comp (measurable_fst.comp measurable_snd)
      · simp only [mkNet, hl, dite_false]
        exact measurable_const
  V := measurable_snd.comp measurable_snd

end measurable

/-! ## Regularity -/

section regular

variable {d : ℕ → ℕ} {L : ℕ}

/-- **Lemma 3.2(iii)**: almost surely no preactivation is at the kink. -/
lemma draw_no_kink (n d L : ℕ) : ∀ᵐ ω : Draw n d L ∂drawLaw n d L, ∀ j i, ω.a j i ≠ 0 := by
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro i
  have h : MeasurePreserving (fun ω : Draw n d L => ω.a j i) (drawLaw n d L) (gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp
      (measurePreserving_eval (fun _ : Fin L => gaussVec d 1) j)).comp
      (measurePreserving_fst.comp measurePreserving_fst)
  have h0 : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]
    simp
  exact h.quasiMeasurePreserving.ae h0

/-- All LayerNorm denominators are positive with probability tending to one. -/
lemma sigma_pos_whp {q0 ρ : ℝ} (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) :
    ∀ᶠ s : Σ n, Draw n (d n) L in whp (lawSeq d L),
      ∀ l ≤ L, 0 < sigma (xs (x0 s.1) s.2.a s.2.B l) := by
  have h : ∀ l ∈ range (L + 1), ∀ᶠ s : Σ n, Draw n (d n) L in whp (lawSeq d L),
      0 < sigma (xs (x0 s.1) s.2.a s.2.B l) := fun l hl =>
    (sigma_limit hρ hd h1 h2 (by have := mem_range.1 hl; omega)).eventually
      (lt_mem_nhds (Real.sqrt_pos.2 (q_pos hq l)))
  filter_upwards [(eventually_all_finset (range (L + 1))).2 h] with s hs l hl
  exact hs l (mem_range.2 (by omega))

end regular

/-! ## Theorem 1(i) -/

section main

variable {d : ℕ → ℕ} {q0 ρ : ℝ}

/-- `τ_L` as the sum of the contributions of the blocks. -/
lemma tau_eq_sum (q0 ρ : ℝ) (l : ℕ) : tau q0 ρ l = ∑ m ∈ range l, lam ρ / q q0 (m + 1) := by
  induction l with
  | zero => simp [tau]
  | succ l ih => rw [tau, ih, sum_range_succ]

/-- The law (4) is the image of the law of the draws, as soon as `n > 0`. -/
lemma eventually_weights (d : ℕ → ℕ) (L : ℕ) (x0 : ∀ n, Fin n → ℝ) :
    ∀ᶠ n in atTop, MeasurePreserving (Draw.weights (x0 n) : Draw n (d n) L → _)
      (lawSeq d L n) (initLaw n (d n) L) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact measurePreserving_weights hn (x0 n)

/-- **Lemma 3.6(iii)**: `τ̂_l → τ_l` in probability, for every `l ≤ L`. -/
theorem tauHat_limit (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0)) {L l : ℕ} (hl : l ≤ L) :
    Tendsto (fun s : Σ n, Weights n (d n) L => (mkNet (x0 s.1) s.2).tauHat L l)
      (whp fun n => initLaw n (d n) L) (𝓝 (tau q0 ρ l)) := by
  have hpos := sigma_pos_whp (L := L) hq hρ hd h1 h2
  refine tendsto_whp_of_map (eventually_weights d L x0)
    (fun n => (measNet_mkNet (x0 n)).tauHat L l) ?_
  have hterm : ∀ m ∈ range l, Tendsto (fun s : Σ n, Draw n (d n) L =>
      ((mkNet (x0 s.1) (s.2.weights (x0 s.1))).k L (m + 1)
          ⬝ᵥ (mkNet (x0 s.1) (s.2.weights (x0 s.1))).k L (m + 1)) / s.1
        + ((mkNet (x0 s.1) (s.2.weights (x0 s.1))).p (m + 1)
            ⬝ᵥ (mkNet (x0 s.1) (s.2.weights (x0 s.1))).p (m + 1)) / s.1
          * (((mkNet (x0 s.1) (s.2.weights (x0 s.1))).Y L (m + 1)
            ⬝ᵥ (mkNet (x0 s.1) (s.2.weights (x0 s.1))).Y L (m + 1)) / s.1))
      (whp (lawSeq d L)) (𝓝 (lam ρ / q q0 (m + 1))) := fun m hm => by
    have h : m < L := (mem_range.1 hm).trans_le hl
    obtain ⟨j, hj⟩ : ∃ j : Fin L, j = Fin.rev ⟨m, h⟩ := ⟨_, rfl⟩
    have hjv : (j : ℕ) + (m + 1) = L := by rw [hj]; exact rev_add h
    have l1 := exact_k hρ hd hq h1 h2 j
    have l2 := exact_Y hρ hd hq h1 h2 j.2.le
    rw [show L - (j : ℕ) = m + 1 by omega] at l1 l2
    have l3 := l1.add ((gate_limits hρ hd j).2.mul l2)
    rw [show 1 / q q0 (m + 1) / 2 + ρ / 2 * (1 / q q0 (m + 1)) = lam ρ / q q0 (m + 1) by
      rw [lam]; ring] at l3
    refine l3.congr' ?_
    filter_upwards [hpos] with s hs
    rw [mkNet_k hs h hj, mkNet_Y hs h hj, Net.p, mkNet_a hs h hj]
  have hsum := tendsto_finsetSum (range l) hterm
  rw [← tau_eq_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [hpos] with s hs
  rw [Net.tauHat_eq _ (fun l hl => by rw [mkNet_x hs hl]; exact hs l hl) hl]

/-- **Theorem 1(i), width limit.** Let `n → ∞` with `d / n → ρ ∈ (0, ∞)` at fixed depth `L`, and let
the deterministic input states satisfy `⟨1, x⁰⟩ₙ → 0` and `‖x⁰‖² / n → q₀ > 0`. Under the law (4) of
the weights, in probability,

* `‖z^l‖² / n → T_l` for every `l ≤ L`;
* `‖∇_θ f₀‖² / n → τ_L`.

With probability tending to one the network is also differentiable in its weights, so that by
`Net.hasDerivAt_response` the vector `z^l` is the initial response (7), and by `Net.hasDerivAt_f` the
matrices in `tauHat` are the gradients of the prediction. -/
theorem width_limit (hq : 0 < q0) (hρ : 0 < ρ)
    (hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ρ)) {x0 : ∀ n, Fin n → ℝ}
    (h1 : Tendsto (fun n => (∑ i, x0 n i) / n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (∑ i, x0 n i ^ 2) / n) atTop (𝓝 q0)) (L : ℕ) :
    (∀ l ≤ L, ∀ δ : ℝ, 0 < δ → Tendsto (fun n => initLaw n (d n) L
        {W | δ ≤ |(∑ i, (mkNet (x0 n) W).z L l i ^ 2) / n - T q0 ρ l|}) atTop (𝓝 0))
      ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n => initLaw n (d n) L
        {W | δ ≤ |(∑ m ∈ range L, (frob ((mkNet (x0 n) W).grad1 L (m + 1))
              ((mkNet (x0 n) W).grad1 L (m + 1))
            + frob ((mkNet (x0 n) W).grad2 L (m + 1)) ((mkNet (x0 n) W).grad2 L (m + 1)))) / n
            - tau q0 ρ L|}) atTop (𝓝 0))
      ∧ Tendsto (fun n => initLaw n (d n) L {W | ¬ (mkNet (x0 n) W).Regular L}) atTop (𝓝 0) := by
  have h1' : Tendsto (fun n => (x0 n ⬝ᵥ fun _ => 1) / n) atTop (𝓝 0) :=
    h1.congr fun n => by simp [dotProduct]
  have h2' : Tendsto (fun n => (x0 n ⬝ᵥ x0 n) / n) atTop (𝓝 q0) :=
    h2.congr fun n => by simp [dotProduct, sq]
  have hmap := eventually_weights d L x0
  have hpos := sigma_pos_whp (L := L) hq hρ hd h1' h2'
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · -- the response
    refine (tendsto_whp_iff (P := fun n => initLaw n (d n) L)
      (X := fun s => (∑ i, (mkNet (x0 s.1) s.2).z L l i ^ 2) / s.1)).1 ?_
    have hm : ∀ n, Measurable fun W : Weights n (d n) L => (∑ i, (mkNet (x0 n) W).z L l i ^ 2) / (n : ℝ) :=
      fun n => (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp ((measNet_mkNet (x0 n)).z L l)).pow_const 2).div_const _
    refine tendsto_whp_of_map hmap hm ?_
    refine (exact_response hρ hd hq h1' h2' hl).congr' ?_
    filter_upwards [hpos] with s hs
    rw [mkNet_z hs hl]
    simp only [dotProduct, sq]
  · -- the squared gradient
    exact (tendsto_whp_iff (P := fun n => initLaw n (d n) L)
      (X := fun s => (mkNet (x0 s.1) s.2).tauHat L L)).1 (tauHat_limit hq hρ hd h1' h2' le_rfl)
  · -- differentiability
    refine (eventually_whp (P := fun n => initLaw n (d n) L)
      (p := fun s => (mkNet (x0 s.1) s.2).Regular L)).1 ?_
    refine eventually_whp_of_map hmap (fun n => (measNet_mkNet (x0 n)).regular L) ?_
    have hk : ∀ᶠ s : Σ n, Draw n (d n) L in whp (lawSeq d L), ∀ j i, s.2.a j i ≠ 0 := by
      rw [eventually_whp]
      refine tendsto_const_nhds.congr fun n => ?_
      exact (ae_iff.1 (draw_no_kink n (d n) L)).symm
    filter_upwards [hpos, hk] with s hs hks
    refine ⟨fun l hl => by rw [mkNet_x hs hl]; exact hs l hl, fun l hl1 hl2 i => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [mkNet_a hs (by omega) rfl]
    exact hks _ i

end main

end NeuronStat
