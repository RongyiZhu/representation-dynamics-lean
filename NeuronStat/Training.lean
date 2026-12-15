import NeuronStat.Order
import NeuronStat.Identities

/-!
# SGD for a fixed number of steps (Section 5 and Appendix B)

`Start` lists what is needed of the network at initialization, and `Near` says that the weights of
another network differ from the initial ones by `O_p(1/√n)`. Everything here is stated along an
arbitrary filter `F`; `TrainingLimit.lean` applies it with `F = whp P`.

The post bounds the Jacobians on a ball and integrates them along the SGD steps. Here two networks
near the initial one are compared directly, by finite differences (`Step.response`). No integral is
needed, and a step may cross any number of ReLU kinks.
-/

open Matrix Finset Filter Topology

namespace NeuronStat

/-! ## SGD -/

namespace Net

variable {n d : ℕ}

/-- One SGD step (5) at rate `η` on the loss `(f - y)² / 2`: `θ ↦ θ - η (f - y) ∇_θ f`. The input and
the readout stay fixed. -/
noncomputable def sgd (L : ℕ) (η y : ℝ) (N : Net n d) : Net n d where
  x0 := N.x0
  W1 l := N.W1 l - (η * (N.f L - y)) • N.grad1 L l
  W2 l := N.W2 l - (η * (N.f L - y)) • N.grad2 L l
  V := N.V

lemma x_succ (N : Net n d) (l : ℕ) : N.x (l + 1) = N.x l + N.W2 (l + 1) *ᵥ N.p (l + 1) := rfl

lemma a_succ (N : Net n d) (l : ℕ) : N.a (l + 1) = N.W1 (l + 1) *ᵥ N.u l := rfl

lemma nrm_u_le (N : Net n d) (l : ℕ) : nrm (N.u l) ≤ √(n : ℝ) := nrm_LN_le _

lemma nrm_p_le (N : Net n d) (l : ℕ) : nrm (N.p l) ≤ nrm (N.a l) := by
  refine nrm_le_of_abs_le fun i => ?_
  simp only [p, relu]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma nrm_p_succ_le (N : Net n d) (l : ℕ) : nrm (N.p (l + 1)) ≤ opn (N.W1 (l + 1)) * √(n : ℝ) :=
  (N.nrm_p_le _).trans ((nrm_mulVec_le _ _).trans
    (mul_le_mul_of_nonneg_left (N.nrm_u_le l) (opn_nonneg _)))

end Net

section training

variable {α : Type*} {F : Filter α} {n d : α → ℕ} {L : ℕ}

/-- What the analysis needs of the network at initialization. The last two lines bound the fourth
moments of the two vectors in Lemma B.4: `(W^{l,2})ᵀ Y^l`, and the response of the preactivation
`√n (D_θ a^l) v_* = k^l + W^{l,1} J^{l-1} z^{l-1}`. -/
structure Start (F : Filter α) (L : ℕ) (N : ∀ s, Net (n s) (d s)) : Prop where
  width : Vn F fun s => (√(n s : ℝ))⁻¹
  pos : ∀ᶠ s in F, 0 < n s
  sigma : ∀ l ≤ L, ∃ c : ℝ, 0 < c ∧ Tendsto (fun s => sigma ((N s).x l)) F (𝓝 c)
  W1 : ∀ l < L, Bd F fun s => opn ((N s).W1 (l + 1))
  W2 : ∀ l < L, Bd F fun s => opn ((N s).W2 (l + 1))
  V : Bd F fun s => nrm (N s).V
  z : ∀ l ≤ L, Bd F fun s => nrm ((N s).z L l) / √(n s : ℝ)
  gates : ∃ δ : α → ℝ, (∀ᶠ s in F, 0 < δ s) ∧ (Vn F fun s => (n s * δ s ^ 2)⁻¹) ∧
    ∀ l < L, Vn F fun s => smallCount (δ s) ((N s).a (l + 1)) / n s
  nu4 : ∀ l < L, Bd F fun s => (∑ i, (((N s).W2 (l + 1))ᵀ *ᵥ (N s).Y L (l + 1)) i ^ 4) / n s
  da4 : ∀ l < L, Bd F fun s => (∑ i, ((N s).k L (l + 1)
    + (N s).W1 (l + 1) *ᵥ J ((N s).x l) ((N s).z L l)) i ^ 4) / n s

/-- `N'` has the input and the readout of `N`, and its weights differ by `O_p(1/√n)` in operator
norm. -/
structure Near (F : Filter α) (L : ℕ) (N N' : ∀ s, Net (n s) (d s)) : Prop where
  x0 : ∀ s, (N' s).x0 = (N s).x0
  V : ∀ s, (N' s).V = (N s).V
  W1 : ∀ l < L, Bd F fun s => √(n s : ℝ) * opn ((N' s).W1 (l + 1) - (N s).W1 (l + 1))
  W2 : ∀ l < L, Bd F fun s => √(n s : ℝ) * opn ((N' s).W2 (l + 1) - (N s).W2 (l + 1))

variable {N N' : ∀ s, Net (n s) (d s)}

/-- Bounds for norms. -/
lemma bd_nrm {m : α → ℕ} {v : ∀ s, Fin (m s) → ℝ} {Y : α → ℝ} (h : Bd F Y)
    (hle : ∀ᶠ s in F, nrm (v s) ≤ Y s) : Bd F fun s => nrm (v s) :=
  h.mono (hle.mono fun s hs => by rwa [abs_of_nonneg (nrm_nonneg _)])

lemma vn_nrm {m : α → ℕ} {v : ∀ s, Fin (m s) → ℝ} {Y : α → ℝ} (h : Vn F Y)
    (hle : ∀ᶠ s in F, nrm (v s) ≤ Y s) : Vn F fun s => nrm (v s) :=
  h.mono (hle.mono fun s hs => by rwa [abs_of_nonneg (nrm_nonneg _)])

/-- Bounds for the RMS `‖v‖₂ / √n`. -/
lemma bd_rms {m : α → ℕ} {v : ∀ s, Fin (m s) → ℝ} {Y : α → ℝ} (h : Bd F Y)
    (hle : ∀ᶠ s in F, nrm (v s) / √(n s : ℝ) ≤ Y s) : Bd F fun s => nrm (v s) / √(n s : ℝ) :=
  h.mono (hle.mono fun s hs => by
    rwa [abs_of_nonneg (div_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _))])

lemma vn_rms {m : α → ℕ} {v : ∀ s, Fin (m s) → ℝ} {Y : α → ℝ} (h : Vn F Y)
    (hle : ∀ᶠ s in F, nrm (v s) / √(n s : ℝ) ≤ Y s) : Vn F fun s => nrm (v s) / √(n s : ℝ) :=
  h.mono (hle.mono fun s hs => by
    rwa [abs_of_nonneg (div_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _))])

namespace Start

variable (S : Start F L N)

include S

lemma sqrt_pos : ∀ᶠ s in F, 0 < √(n s : ℝ) :=
  S.pos.mono fun s hs => Real.sqrt_pos.2 (by exact_mod_cast hs)

lemma sigma_pos {l : ℕ} (hl : l ≤ L) : ∀ᶠ s in F, 0 < NeuronStat.sigma ((N s).x l) := by
  obtain ⟨c, hc, h⟩ := S.sigma l hl
  exact h.eventually (lt_mem_nhds hc)

lemma sigma_inv {l : ℕ} (hl : l ≤ L) : Bd F fun s => (NeuronStat.sigma ((N s).x l))⁻¹ := by
  obtain ⟨c, hc, h⟩ := S.sigma l hl
  exact .of_tendsto (h.inv₀ hc.ne')

/-- The backward states have bounded RMS. -/
lemma Yback {j : ℕ} (hj : j ≤ L) : Bd F fun s => nrm ((N s).Yback L j) / √(n s : ℝ) := by
  induction j with
  | zero =>
    have h1 := S.sigma_inv le_rfl
    have h2 := S.V
    refine bd_rms (Y := fun s => (NeuronStat.sigma ((N s).x L))⁻¹ * nrm (N s).V) (by bd_tac) ?_
    filter_upwards [S.sigma_pos le_rfl, S.sqrt_pos] with s hs hn
    rw [div_le_iff₀ hn]
    refine (nrm_J_le hs _).trans (le_of_eq ?_)
    rw [nrm_smul, abs_of_pos hn]
    ring
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨l, hl⟩ : ∃ l, L - j = l + 1 := ⟨L - j - 1, by omega⟩
    have h1 := S.sigma_inv (show l ≤ L by omega)
    have h2 := S.W1 l (by omega)
    have h3 := S.W2 l (by omega)
    refine bd_rms (Y := fun s => nrm ((N s).Yback L j) / √(n s : ℝ)
      + (NeuronStat.sigma ((N s).x l))⁻¹ * (opn ((N s).W1 (l + 1)) * (opn ((N s).W2 (l + 1))
        * (nrm ((N s).Yback L j) / √(n s : ℝ))))) (by bd_tac) ?_
    filter_upwards [S.sigma_pos (show l ≤ L by omega), S.sqrt_pos] with s hs hn
    rw [div_le_iff₀ hn, Net.Yback, hl, Nat.add_sub_cancel]
    refine (nrm_add_le _ _).trans ?_
    have e1 := nrm_J_le hs (((N s).W1 (l + 1))ᵀ *ᵥ (N s).kOf (l + 1) ((N s).Yback L j))
    have e2 := nrm_transpose_mulVec_le ((N s).W1 (l + 1)) ((N s).kOf (l + 1) ((N s).Yback L j))
    have e3 : nrm ((N s).kOf (l + 1) ((N s).Yback L j))
        ≤ opn ((N s).W2 (l + 1)) * nrm ((N s).Yback L j) :=
      (nrm_gate_le _ _).trans (nrm_transpose_mulVec_le _ _)
    have e4 := e1.trans (mul_le_mul_of_nonneg_left
      (e2.trans (mul_le_mul_of_nonneg_left e3 (opn_nonneg _))) (inv_pos.2 hs).le)
    refine (add_le_add le_rfl e4).trans (le_of_eq ?_)
    field_simp

lemma Y {l : ℕ} : Bd F fun s => nrm ((N s).Y L l) / √(n s : ℝ) := S.Yback (Nat.sub_le L l)

lemma k {l : ℕ} (hl : l < L) : Bd F fun s => nrm ((N s).k L (l + 1)) / √(n s : ℝ) := by
  have h1 := S.W2 l hl
  have h2 : Bd F fun s => nrm ((N s).Y L (l + 1)) / √(n s : ℝ) := S.Y
  refine bd_rms (Y := fun s => opn ((N s).W2 (l + 1)) * (nrm ((N s).Y L (l + 1)) / √(n s : ℝ)))
    (by bd_tac) (Eventually.of_forall fun s => ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((nrm_gate_le _ _).trans (nrm_transpose_mulVec_le _ _))
    (Real.sqrt_nonneg _)

/-- A difference of order `1/√n` vanishes. -/
lemma vn_of_scaled {X : α → ℝ} (h : Bd F fun s => √(n s : ℝ) * X s) : Vn F X := by
  have hw := S.width
  refine (show Vn F fun s => (√(n s : ℝ))⁻¹ * (√(n s : ℝ) * X s) by vn_tac).congr' ?_
  filter_upwards [S.sqrt_pos] with s hs
  field_simp

end Start

/-! ## Lemma B.1: the states of a nearby network -/

namespace Near

variable (S : Start F L N) (H : Near F L N N')

include S H

lemma opW1 {l : ℕ} (hl : l < L) : Bd F fun s => opn ((N' s).W1 (l + 1)) := by
  have h1 := S.W1 l hl
  have h2 := S.vn_of_scaled (H.W1 l hl)
  refine Bd.mono (Y := fun s => opn ((N s).W1 (l + 1))
    + opn ((N' s).W1 (l + 1) - (N s).W1 (l + 1))) (by bd_tac) (Eventually.of_forall fun s => ?_)
  rw [abs_of_nonneg (opn_nonneg _)]
  simpa using opn_add_le ((N s).W1 (l + 1)) ((N' s).W1 (l + 1) - (N s).W1 (l + 1))

lemma opW2 {l : ℕ} (hl : l < L) : Bd F fun s => opn ((N' s).W2 (l + 1)) := by
  have h1 := S.W2 l hl
  have h2 := S.vn_of_scaled (H.W2 l hl)
  refine Bd.mono (Y := fun s => opn ((N s).W2 (l + 1))
    + opn ((N' s).W2 (l + 1) - (N s).W2 (l + 1))) (by bd_tac) (Eventually.of_forall fun s => ?_)
  rw [abs_of_nonneg (opn_nonneg _)]
  simpa using opn_add_le ((N s).W2 (l + 1)) ((N' s).W2 (l + 1) - (N s).W2 (l + 1))

omit H in
lemma du_of {l : ℕ} (hl : l ≤ L) (h : Bd F fun s => nrm ((N' s).x l - (N s).x l)) :
    Bd F fun s => nrm ((N' s).u l - (N s).u l) := by
  have h1 := S.sigma_inv hl
  refine bd_nrm (Y := fun s => 2 * (sigma ((N s).x l))⁻¹ * nrm ((N' s).x l - (N s).x l))
    (by bd_tac) ?_
  filter_upwards [S.sigma_pos hl] with s hs
  exact (nrm_LN_sub_le hs _).trans_eq (by rw [div_eq_mul_inv])

lemma da_of {l : ℕ} (hl : l < L) (h : Bd F fun s => nrm ((N' s).x l - (N s).x l)) :
    Bd F fun s => nrm ((N' s).a (l + 1) - (N s).a (l + 1)) := by
  have h1 := du_of S hl.le h
  have h2 := H.opW1 S hl
  have h3 := H.W1 l hl
  refine bd_nrm (Y := fun s => √(n s : ℝ) * opn ((N' s).W1 (l + 1) - (N s).W1 (l + 1))
    + opn ((N' s).W1 (l + 1)) * nrm ((N' s).u l - (N s).u l)) (by bd_tac)
    (Eventually.of_forall fun s => ?_)
  have e : (N' s).a (l + 1) - (N s).a (l + 1) = ((N' s).W1 (l + 1) - (N s).W1 (l + 1)) *ᵥ (N s).u l
      + (N' s).W1 (l + 1) *ᵥ ((N' s).u l - (N s).u l) := by
    rw [Net.a_succ, Net.a_succ, sub_mulVec, mulVec_sub]; abel
  rw [e]
  refine (nrm_add_le _ _).trans (add_le_add ?_ (nrm_mulVec_le _ _))
  rw [mul_comm]
  exact (nrm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left (Net.nrm_u_le _ _) (opn_nonneg _))

/-- **Lemma B.1**: the states move by `O_p(1)` in Euclidean norm. -/
theorem dx {l : ℕ} (hl : l ≤ L) : Bd F fun s => nrm ((N' s).x l - (N s).x l) := by
  induction l with
  | zero =>
    refine bd_nrm (Bd.const 0) (Eventually.of_forall fun s => ?_)
    rw [show (N' s).x 0 = (N s).x 0 from H.x0 s, sub_self, nrm_zero]
  | succ l ih =>
    have hl' : l < L := by omega
    have ih := ih (by omega)
    have h1 := H.da_of S hl' ih
    have h2 := H.opW2 S hl'
    have h3 := H.W2 l hl'
    have h4 := S.W1 l hl'
    refine bd_nrm (Y := fun s => nrm ((N' s).x l - (N s).x l)
      + (√(n s : ℝ) * opn ((N' s).W2 (l + 1) - (N s).W2 (l + 1))) * opn ((N s).W1 (l + 1))
      + opn ((N' s).W2 (l + 1)) * nrm ((N' s).a (l + 1) - (N s).a (l + 1))) (by bd_tac)
      (Eventually.of_forall fun s => ?_)
    have e : (N' s).x (l + 1) - (N s).x (l + 1) = ((N' s).x l - (N s).x l)
        + ((N' s).W2 (l + 1) - (N s).W2 (l + 1)) *ᵥ (N s).p (l + 1)
        + (N' s).W2 (l + 1) *ᵥ ((N' s).p (l + 1) - (N s).p (l + 1)) := by
      rw [Net.x_succ, Net.x_succ, sub_mulVec, mulVec_sub]; abel
    rw [e]
    refine (nrm_add_le _ _).trans (add_le_add ((nrm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · calc _ ≤ _ := nrm_mulVec_le _ _
        _ ≤ opn ((N' s).W2 (l + 1) - (N s).W2 (l + 1)) * (opn ((N s).W1 (l + 1)) * √(n s : ℝ)) :=
          mul_le_mul_of_nonneg_left (Net.nrm_p_succ_le _ _) (opn_nonneg _)
        _ = _ := by ring
    · exact (nrm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (nrm_relu_sub_le _ _) (opn_nonneg _))

theorem du {l : ℕ} (hl : l ≤ L) : Bd F fun s => nrm ((N' s).u l - (N s).u l) :=
  du_of S hl (H.dx S hl)

theorem da {l : ℕ} (hl : l < L) : Bd F fun s => nrm ((N' s).a (l + 1) - (N s).a (l + 1)) :=
  H.da_of S hl (H.dx S hl.le)

theorem dp {l : ℕ} (hl : l < L) : Bd F fun s => nrm ((N' s).p (l + 1) - (N s).p (l + 1)) :=
  bd_nrm (H.da S hl) (Eventually.of_forall fun _ => nrm_relu_sub_le _ _)

/-- The LayerNorm denominators keep their limits. -/
theorem sigma_tendsto {l : ℕ} (hl : l ≤ L) {c : ℝ}
    (h : Tendsto (fun s => sigma ((N s).x l)) F (𝓝 c)) :
    Tendsto (fun s => sigma ((N' s).x l)) F (𝓝 c) := by
  have h1 := H.dx S hl
  have hw := S.width
  have h2 : Vn F fun s => sigma ((N' s).x l) - sigma ((N s).x l) :=
    (show Vn F fun s => nrm ((N' s).x l - (N s).x l) * (√(n s : ℝ))⁻¹ by vn_tac).mono
      (Eventually.of_forall fun s => abs_sigma_sub_le _ _)
  have h3 := Tendsto.add h2 h
  rw [zero_add] at h3
  exact h3.congr fun s => sub_add_cancel _ _

lemma sigma_pos {l : ℕ} (hl : l ≤ L) : ∀ᶠ s in F, 0 < sigma ((N' s).x l) := by
  obtain ⟨c, hc, h⟩ := S.sigma l hl
  exact (H.sigma_tendsto S hl h).eventually (lt_mem_nhds hc)

lemma sigma_inv {l : ℕ} (hl : l ≤ L) : Bd F fun s => (sigma ((N' s).x l))⁻¹ := by
  obtain ⟨c, hc, h⟩ := S.sigma l hl
  exact .of_tendsto ((H.sigma_tendsto S hl h).inv₀ hc.ne')

/-! ## Lemmas B.3 and B.4: switched gates -/

/-- **Lemmas B.3 and B.4**: a vector with bounded fourth moment has vanishing mass on the coordinates
whose gate differs from the initial one. The vector and the switched set may depend on each other. -/
theorem gate_mass {l : ℕ} (hl : l < L) {b : ∀ s, Fin (d s) → ℝ}
    (hb : Bd F fun s => (∑ i, b s i ^ 4) / n s) :
    Vn F fun s => nrm (gate ((N' s).a (l + 1)) (b s) - gate ((N s).a (l + 1)) (b s))
      / √(n s : ℝ) := by
  obtain ⟨δ, hδ, hδ2, hc⟩ := S.gates
  have h1 := hc l hl
  have h2 := H.da S hl
  have h3 : Vn F fun s => √(smallCount (δ s) ((N s).a (l + 1)) / n s
      + nrm ((N' s).a (l + 1) - (N s).a (l + 1)) * nrm ((N' s).a (l + 1) - (N s).a (l + 1))
        * (n s * δ s ^ 2)⁻¹) := Vn.sqrt (by vn_tac)
  have h4 := hb.sqrt
  refine vn_rms (Vn.sqrt (h3.mul_bd h4)) ?_
  filter_upwards [hδ, S.sqrt_pos, S.pos] with s hs hn hn0
  have hn' : (0 : ℝ) < n s := by exact_mod_cast hn0
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt hn'.le]
  have key := nrm_gate_sub_sq_le ((N s).a (l + 1)) ((N' s).a (l + 1)) (b s) hs
  have e1 : smallCount (δ s) ((N s).a (l + 1)) / n s
      + nrm ((N' s).a (l + 1) - (N s).a (l + 1)) * nrm ((N' s).a (l + 1) - (N s).a (l + 1))
        * (n s * δ s ^ 2)⁻¹ = (smallCount (δ s) ((N s).a (l + 1))
          + nrm ((N' s).a (l + 1) - (N s).a (l + 1)) ^ 2 / δ s ^ 2) / n s := by
    field_simp
  rw [e1, Real.sqrt_div' _ hn'.le, Real.sqrt_div' _ hn'.le, div_mul_div_comm,
    Real.mul_self_sqrt hn'.le]
  exact div_le_div_of_nonneg_right key hn'.le

/-! ## Lemma B.2 and the output gradient (41) -/

/-- **Lemma B.2**: the LayerNorm Jacobian moves by `o_p(1)` in operator norm. -/
theorem dJ {l : ℕ} (hl : l ≤ L) : ∃ K : α → ℝ, Vn F K ∧ ∀ᶠ s in F, 0 ≤ K s ∧
    ∀ v, nrm (J ((N' s).x l) v - J ((N s).x l) v) ≤ K s * nrm v := by
  have h1 := S.sigma_inv hl
  have h2 := H.sigma_inv S hl
  have h3 := H.dx S hl
  have hw := S.width
  refine ⟨fun s => ((sigma ((N s).x l))⁻¹ * (sigma ((N' s).x l))⁻¹
    + 4 * ((sigma ((N s).x l))⁻¹ * (sigma ((N s).x l))⁻¹))
      * (nrm ((N' s).x l - (N s).x l) * (√(n s : ℝ))⁻¹), by vn_tac, ?_⟩
  filter_upwards [S.sigma_pos hl, H.sigma_pos S hl] with s hs hs'
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (nrm_nonneg _) (by positivity)), fun v => ?_⟩
  refine (nrm_J_diff_le hs hs' v).trans_eq ?_
  rw [mul_inv]
  ring

/-- The change of `k^l` as a function of the change of `Y^l`. -/
lemma dkOf {l : ℕ} (hl : l < L) {Y Y' : ∀ s, Fin (n s) → ℝ}
    (hb : Bd F fun s => nrm (Y s) / √(n s : ℝ))
    (h4 : Bd F fun s => (∑ i, (((N s).W2 (l + 1))ᵀ *ᵥ Y s) i ^ 4) / n s)
    (h : Vn F fun s => nrm (Y' s - Y s) / √(n s : ℝ)) :
    Vn F fun s => nrm ((N' s).kOf (l + 1) (Y' s) - (N s).kOf (l + 1) (Y s)) / √(n s : ℝ) := by
  have h1 := S.vn_of_scaled (H.W2 l hl)
  have h2 := H.opW2 S hl
  have h3 := H.gate_mass S hl h4
  refine vn_rms (Y := fun s => opn ((N' s).W2 (l + 1) - (N s).W2 (l + 1))
      * (nrm (Y s) / √(n s : ℝ)) + opn ((N' s).W2 (l + 1)) * (nrm (Y' s - Y s) / √(n s : ℝ))
      + nrm (gate ((N' s).a (l + 1)) (((N s).W2 (l + 1))ᵀ *ᵥ Y s)
          - gate ((N s).a (l + 1)) (((N s).W2 (l + 1))ᵀ *ᵥ Y s)) / √(n s : ℝ)) (by vn_tac)
    (Eventually.of_forall fun s => ?_)
  have e : (N' s).kOf (l + 1) (Y' s) - (N s).kOf (l + 1) (Y s)
      = gate ((N' s).a (l + 1)) (((N' s).W2 (l + 1) - (N s).W2 (l + 1))ᵀ *ᵥ Y s
          + ((N' s).W2 (l + 1))ᵀ *ᵥ (Y' s - Y s))
        + (gate ((N' s).a (l + 1)) (((N s).W2 (l + 1))ᵀ *ᵥ Y s)
          - gate ((N s).a (l + 1)) (((N s).W2 (l + 1))ᵀ *ᵥ Y s)) := by
    have e1 : ((N' s).W2 (l + 1))ᵀ *ᵥ Y' s = (((N' s).W2 (l + 1) - (N s).W2 (l + 1))ᵀ *ᵥ Y s
          + ((N' s).W2 (l + 1))ᵀ *ᵥ (Y' s - Y s)) + ((N s).W2 (l + 1))ᵀ *ᵥ Y s := by
      rw [transpose_sub, sub_mulVec, mulVec_sub]; abel
    rw [Net.kOf, Net.kOf, e1, gate_add]
    abel
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((nrm_add_le _ _).trans (add_le_add ?_ le_rfl))
    (Real.sqrt_nonneg _)
  exact (nrm_gate_le _ _).trans ((nrm_add_le _ _).trans
    (add_le_add (nrm_transpose_mulVec_le _ _) (nrm_transpose_mulVec_le _ _)))

/-- The backward states move by `o_p(√n)`. -/
theorem dYback {j : ℕ} (hj : j ≤ L) :
    Vn F fun s => nrm ((N' s).Yback L j - (N s).Yback L j) / √(n s : ℝ) := by
  induction j with
  | zero =>
    obtain ⟨K, hK, hK'⟩ := H.dJ S le_rfl
    have hV := S.V
    refine vn_rms (Y := fun s => K s * nrm (N s).V) (by vn_tac) ?_
    filter_upwards [hK', S.sqrt_pos] with s hs hn
    rw [div_le_iff₀ hn, Net.Yback, Net.Yback, H.V s]
    refine (hs.2 _).trans_eq ?_
    rw [nrm_smul, abs_of_pos hn]
    ring
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨l, hl⟩ : ∃ l, L - j = l + 1 := ⟨L - j - 1, by omega⟩
    have hlL : l < L := by omega
    have hjl : L - (l + 1) = j := by omega
    have hYb := S.Yback (show j ≤ L by omega)
    have h4 := S.nu4 l hlL
    simp only [Net.Y, hjl] at h4
    have hk := H.dkOf S hlL hYb h4 ih
    have hkb : Bd F fun s => nrm ((N s).kOf (l + 1) ((N s).Yback L j)) / √(n s : ℝ) := by
      have := S.k hlL
      simp only [Net.k, Net.Y, hjl] at this
      exact this
    obtain ⟨K, hK, hK'⟩ := H.dJ S hlL.le
    have h1 := S.W1 l hlL
    have h2 := H.opW1 S hlL
    have h3 := S.vn_of_scaled (H.W1 l hlL)
    have h5 := H.sigma_inv S hlL.le
    refine vn_rms (Y := fun s => nrm ((N' s).Yback L j - (N s).Yback L j) / √(n s : ℝ)
      + (K s * (opn ((N s).W1 (l + 1))
          * (nrm ((N s).kOf (l + 1) ((N s).Yback L j)) / √(n s : ℝ)))
        + (sigma ((N' s).x l))⁻¹ * (opn ((N' s).W1 (l + 1) - (N s).W1 (l + 1))
            * (nrm ((N s).kOf (l + 1) ((N s).Yback L j)) / √(n s : ℝ))
          + opn ((N' s).W1 (l + 1)) * (nrm ((N' s).kOf (l + 1) ((N' s).Yback L j)
              - (N s).kOf (l + 1) ((N s).Yback L j)) / √(n s : ℝ))))) (by vn_tac) ?_
    filter_upwards [hK', S.sqrt_pos, H.sigma_pos S hlL.le] with s hs hn hσ
    rw [div_le_iff₀ hn, Net.Yback, Net.Yback, hl, Nat.add_sub_cancel]
    set k := (N s).kOf (l + 1) ((N s).Yback L j)
    set k' := (N' s).kOf (l + 1) ((N' s).Yback L j)
    set G := (N s).W1 (l + 1)
    set G' := (N' s).W1 (l + 1)
    have e : (N' s).Yback L j + J ((N' s).x l) (G'ᵀ *ᵥ k') - ((N s).Yback L j + J ((N s).x l) (Gᵀ *ᵥ k))
        = ((N' s).Yback L j - (N s).Yback L j)
          + ((J ((N' s).x l) (Gᵀ *ᵥ k) - J ((N s).x l) (Gᵀ *ᵥ k))
            + J ((N' s).x l) ((G' - G)ᵀ *ᵥ k + G'ᵀ *ᵥ (k' - k))) := by
      have e1 : (G' - G)ᵀ *ᵥ k + G'ᵀ *ᵥ (k' - k) = G'ᵀ *ᵥ k' - Gᵀ *ᵥ k := by
        rw [transpose_sub, sub_mulVec, mulVec_sub]; abel
      rw [e1, J_sub]; abel
    rw [e]
    have b1 := (hs.2 (Gᵀ *ᵥ k)).trans
      (mul_le_mul_of_nonneg_left (nrm_transpose_mulVec_le G k) hs.1)
    have b2 := (nrm_J_le hσ ((G' - G)ᵀ *ᵥ k + G'ᵀ *ᵥ (k' - k))).trans
      (mul_le_mul_of_nonneg_left ((nrm_add_le _ _).trans (add_le_add
        (nrm_transpose_mulVec_le (G' - G) k) (nrm_transpose_mulVec_le G' (k' - k))))
        (inv_pos.2 hσ).le)
    refine ((nrm_add_le _ _).trans (add_le_add le_rfl ((nrm_add_le _ _).trans
      (add_le_add b1 b2)))).trans (le_of_eq ?_)
    field_simp

theorem dY (l : ℕ) : Vn F fun s => nrm ((N' s).Y L l - (N s).Y L l) / √(n s : ℝ) :=
  H.dYback S (Nat.sub_le L l)

theorem dk {l : ℕ} (hl : l < L) :
    Vn F fun s => nrm ((N' s).k L (l + 1) - (N s).k L (l + 1)) / √(n s : ℝ) :=
  H.dkOf S hl S.Y (S.nu4 l hl) (H.dY S (l + 1))

end Near

/-! ## Two networks near the initial one -/

/-- (44): the weights move from `A` to `B` by `-c v_*` with `v_* = ∇_θ f₀ / n`, up to an error
`o_p(1/√n)` in operator norm. -/
structure Step (F : Filter α) (L : ℕ) (N A B : ∀ s, Net (n s) (d s)) (c : α → ℝ) : Prop where
  x0 : ∀ s, (B s).x0 = (A s).x0
  V : ∀ s, (B s).V = (A s).V
  bd : Bd F c
  W1 : ∀ l < L, Vn F fun s => √(n s : ℝ) * opn ((B s).W1 (l + 1) - (A s).W1 (l + 1)
    + (c s / n s) • (N s).grad1 L (l + 1))
  W2 : ∀ l < L, Vn F fun s => √(n s : ℝ) * opn ((B s).W2 (l + 1) - (A s).W2 (l + 1)
    + (c s / n s) • (N s).grad2 L (l + 1))

/-! ### The identities behind one step -/

section identities

variable {n d : ℕ} (N A B : Net n d) (L l : ℕ) (c : ℝ)

/-- The response of the preactivation, `√n (D_θ a^l) v_*`. -/
noncomputable def Net.da : Fin d → ℝ :=
  N.k L (l + 1) + N.W1 (l + 1) *ᵥ J (N.x l) (N.z L l)

lemma Net.grad1_mulVec (v : Fin n → ℝ) : ((c / n) • N.grad1 L (l + 1)) *ᵥ v
    = (c * (√(n : ℝ))⁻¹ * ((N.u l ⬝ᵥ v) / n)) • N.k L (l + 1) := by
  rw [Net.grad1, smul_smul, smul_mulVec, vecMulVec_mulVec', smul_smul, Nat.add_sub_cancel]
  congr 1
  ring

lemma Net.grad2_mulVec (v : Fin d → ℝ) : ((c / n) • N.grad2 L (l + 1)) *ᵥ v
    = (c * (√(n : ℝ))⁻¹ * ((N.p (l + 1) ⬝ᵥ v) / n)) • N.Y L (l + 1) := by
  rw [Net.grad2, smul_smul, smul_mulVec, vecMulVec_mulVec', smul_smul]
  congr 1
  ring

/-- The change of the preactivation is `-c √n⁻¹` times its initial response, up to five terms that
vanish. -/
lemma step_a_eq (hs : 0 < sigma (N.x l)) :
    B.a (l + 1) - A.a (l + 1) + (c * (√(n : ℝ))⁻¹) • N.da L l
      = (B.W1 (l + 1) - A.W1 (l + 1) + (c / n) • N.grad1 L (l + 1)) *ᵥ B.u l
        - (c * (√(n : ℝ))⁻¹ * ((N.u l ⬝ᵥ (B.u l - N.u l)) / n)) • N.k L (l + 1)
        + (A.W1 (l + 1) - N.W1 (l + 1)) *ᵥ (B.u l - A.u l)
        + N.W1 (l + 1) *ᵥ (B.u l - A.u l - J (N.x l) (B.x l - A.x l))
        + N.W1 (l + 1) *ᵥ J (N.x l) (B.x l - A.x l + (c * (√(n : ℝ))⁻¹) • N.z L l) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (width_pos hs).ne'
  have huu : (N.u l ⬝ᵥ (B.u l - N.u l)) / n = (N.u l ⬝ᵥ B.u l) / n - 1 := by
    rw [dotProduct_sub, sub_div, show N.u l ⬝ᵥ N.u l = n from LN_dot_self hs, div_self hn]
  rw [huu, add_mulVec, N.grad1_mulVec, Net.a_succ, Net.a_succ, J_add, J_smul, Net.da]
  simp only [sub_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  module

/-- The change of the state. -/
lemma step_x_eq : B.x (l + 1) - A.x (l + 1) + (c * (√(n : ℝ))⁻¹) • N.z L (l + 1)
      = (B.W2 (l + 1) - A.W2 (l + 1) + (c / n) • N.grad2 L (l + 1)) *ᵥ B.p (l + 1)
        - (c * (√(n : ℝ))⁻¹ * ((N.p (l + 1) ⬝ᵥ (B.p (l + 1) - N.p (l + 1))) / n)) • N.Y L (l + 1)
        + (A.W2 (l + 1) - N.W2 (l + 1)) *ᵥ (B.p (l + 1) - A.p (l + 1))
        + N.W2 (l + 1) *ᵥ (B.p (l + 1) - A.p (l + 1)
            + (c * (√(n : ℝ))⁻¹) • gate (N.a (l + 1)) (N.da L l))
        + (B.x l - A.x l + (c * (√(n : ℝ))⁻¹) • N.z L l) := by
  have hz : N.z L (l + 1) = N.z L l + N.W2 (l + 1) *ᵥ gate (N.a (l + 1)) (N.da L l)
      + ((N.p (l + 1) ⬝ᵥ N.p (l + 1)) / n) • N.Y L (l + 1) := by
    have hk : gate (N.a (l + 1)) (N.k L (l + 1)) = N.k L (l + 1) := gate_gate _ _
    rw [Net.da, gate_add, hk, mulVec_add, Net.z]
    change _ + _ + _ + N.W2 (l + 1) *ᵥ N.k L (l + 1) = _
    abel
  rw [hz, add_mulVec, N.grad2_mulVec, Net.x_succ, Net.x_succ, dotProduct_sub, sub_div]
  simp only [sub_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  module

/-- The change of the prediction. The main term is `-c τ̂_L`, by (21). -/
lemma step_f_eq (hs : ∀ l ≤ L, 0 < sigma (N.x l)) (hA : A.V = N.V) (hB : B.V = N.V) :
    B.f L - A.f L + c * N.tauHat L L
      = N.V ⬝ᵥ (B.u L - A.u L - J (N.x L) (B.x L - A.x L))
        + N.V ⬝ᵥ J (N.x L) (B.x L - A.x L + (c * (√(n : ℝ))⁻¹) • N.z L L) := by
  have hsL := hs L le_rfl
  have hn : (0 : ℝ) < n := by exact_mod_cast width_pos hsL
  have h1 : N.tauHat L L = (√(n : ℝ))⁻¹ * (N.V ⬝ᵥ J (N.x L) (N.z L L)) := by
    rw [← N.z_dot_Y hs le_rfl, N.Y_top, J_smul, dotProduct_smul, smul_eq_mul, ← J_symm hsL,
      dotProduct_comm (J _ _), mul_div_right_comm, Real.sqrt_div_self', one_div]
  rw [h1, Net.f, Net.f, hA, hB, J_add, J_smul]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  change N.V ⬝ᵥ B.u L - N.V ⬝ᵥ A.u L + _ = _
  ring

/-- The change of ReLU when the preactivation changes by `-r b`, up to a small error. -/
lemma step_p_le {d : ℕ} (a a' a'' b : Fin d → ℝ) (r : ℝ) :
    nrm (relu a'' - relu a' + r • gate a b)
      ≤ |r| * (nrm (gate a' b - gate a b) + nrm (gate a'' b - gate a b))
        + 5 * nrm (a'' - a' + r • b) := by
  set ρ := a'' - a' + r • b with hρ
  have hδ : a'' - a' = ρ - r • b := by rw [hρ]; abel
  clear_value ρ
  have e : relu a'' - relu a' + r • gate a b
      = (relu a'' - relu a' - gate a (a'' - a')) + gate a ρ := by
    rw [hδ, sub_eq_add_neg ρ, gate_add, gate_neg, gate_smul]; abel
  have hg : ∀ g : Fin d → ℝ, nrm (gate g (a'' - a') - gate a (a'' - a'))
      ≤ 2 * nrm ρ + |r| * nrm (gate g b - gate a b) := fun g => by
    have e1 : gate g (a'' - a') - gate a (a'' - a')
        = (gate g ρ + (-1 : ℝ) • gate a ρ) + (-r) • (gate g b - gate a b) := by
      rw [hδ, sub_eq_add_neg ρ, gate_add, gate_add, gate_neg, gate_neg, gate_smul, gate_smul]
      module
    rw [e1]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_smul (-r), abs_neg]
    refine add_le_add ((nrm_add_le _ _).trans ?_) le_rfl
    rw [nrm_smul, abs_neg, abs_one, one_mul]
    linarith [nrm_gate_le g ρ, nrm_gate_le a ρ]
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  have h1 := nrm_relu_taylor a a' a''
  have h2 := hg a'
  have h3 := hg a''
  have h4 := nrm_gate_le a ρ
  linarith

end identities

end training

end NeuronStat
