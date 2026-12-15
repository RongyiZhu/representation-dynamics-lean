import NeuronStat.Training

/-!
# Induction over the SGD steps (Section 5)

`Step.response` and `Step.prediction` compare two networks near the initial one. `sgd_step` says that
an SGD step is of this kind, and `Start.train` iterates a fixed number of steps.
-/

open Matrix Finset Filter Topology

namespace NeuronStat

/-! ## Norms of the terms of one step -/

section norms

variable {n d m j : ℕ}

lemma nrm_five (a b c d e : Fin m → ℝ) :
    nrm (a - b + c + d + e) ≤ nrm a + nrm b + nrm c + nrm d + nrm e := by
  have h1 := nrm_add_le (a - b + c + d) e
  have h2 := nrm_add_le (a - b + c) d
  have h3 := nrm_add_le (a - b) c
  have h4 := nrm_add_le a (-b)
  rw [← sub_eq_add_neg, show nrm (-b) = nrm b by rw [← neg_one_smul ℝ b, nrm_smul]; simp] at h4
  linarith

/-- The terms in which the change of `u` or `p` meets the gradient at initialization. -/
lemma nrm_cross_le (hn : 0 < √(n : ℝ)) (c : ℝ) {C : ℝ} {u : Fin m → ℝ} (w : Fin m → ℝ)
    (k : Fin j → ℝ) (hu : nrm u ≤ C * √(n : ℝ)) :
    nrm ((c * (√(n : ℝ))⁻¹ * ((u ⬝ᵥ w) / n)) • k)
      ≤ |c| * (√(n : ℝ))⁻¹ * (C * nrm w) * (nrm k / √(n : ℝ)) := by
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : |u ⬝ᵥ w| ≤ C * √(n : ℝ) * nrm w :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hu (nrm_nonneg _))
  rw [nrm_smul, abs_mul, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (inv_pos.2 hn)]
  calc |c| * (√(n : ℝ))⁻¹ * (|u ⬝ᵥ w| / n) * nrm k
      ≤ |c| * (√(n : ℝ))⁻¹ * (C * √(n : ℝ) * nrm w / n) * nrm k := by
        have := nrm_nonneg k
        gcongr
    _ = |c| * (√(n : ℝ))⁻¹ * (C * nrm w) * (nrm k / √(n : ℝ)) := by
        rw [← hnn, Real.sqrt_mul_self hn.le]
        field_simp

lemma scaled_grad1_le (hn : 0 < √(n : ℝ)) (c : ℝ) (N : Net n d) (L l : ℕ) :
    √(n : ℝ) * opn ((c / n) • N.grad1 L (l + 1)) ≤ |c| * (nrm (N.k L (l + 1)) / √(n : ℝ)) := by
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : opn (vecMulVec (N.k L (l + 1)) (N.u l)) ≤ nrm (N.k L (l + 1)) * √(n : ℝ) :=
    (opn_vecMulVec_le _ _).trans (mul_le_mul_of_nonneg_left (N.nrm_u_le l) (nrm_nonneg _))
  rw [Net.grad1, Nat.add_sub_cancel, opn_smul, opn_smul, abs_div, Nat.abs_cast,
    abs_of_pos (inv_pos.2 hn)]
  calc √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹ * opn (vecMulVec (N.k L (l + 1)) (N.u l))))
      ≤ √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹ * (nrm (N.k L (l + 1)) * √(n : ℝ)))) := by gcongr
    _ = |c| * (nrm (N.k L (l + 1)) / √(n : ℝ)) := by
        rw [← hnn, Real.sqrt_mul_self hn.le]
        field_simp

lemma scaled_grad2_le (hn : 0 < √(n : ℝ)) (c : ℝ) (N : Net n d) (L l : ℕ) :
    √(n : ℝ) * opn ((c / n) • N.grad2 L (l + 1))
      ≤ |c| * (nrm (N.Y L (l + 1)) / √(n : ℝ) * opn (N.W1 (l + 1))) := by
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : opn (vecMulVec (N.Y L (l + 1)) (N.p (l + 1)))
      ≤ nrm (N.Y L (l + 1)) * (opn (N.W1 (l + 1)) * √(n : ℝ)) :=
    (opn_vecMulVec_le _ _).trans (mul_le_mul_of_nonneg_left (N.nrm_p_succ_le l) (nrm_nonneg _))
  rw [Net.grad2, opn_smul, opn_smul, abs_div, Nat.abs_cast, abs_of_pos (inv_pos.2 hn)]
  calc √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹ * opn (vecMulVec (N.Y L (l + 1)) (N.p (l + 1)))))
      ≤ √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹
          * (nrm (N.Y L (l + 1)) * (opn (N.W1 (l + 1)) * √(n : ℝ))))) := by gcongr
    _ = |c| * (nrm (N.Y L (l + 1)) / √(n : ℝ) * opn (N.W1 (l + 1))) := by
        rw [← hnn, Real.sqrt_mul_self hn.le]
        field_simp

/-- The change of the gradient blocks (19), in the normalization of one SGD step. -/
lemma scaled_grad1_sub_le (hn : 0 < √(n : ℝ)) (c : ℝ) (N A : Net n d) (L l : ℕ) :
    √(n : ℝ) * opn ((c / n) • (N.grad1 L (l + 1) - A.grad1 L (l + 1)))
      ≤ |c| * (nrm (A.k L (l + 1) - N.k L (l + 1)) / √(n : ℝ)
        + nrm (N.k L (l + 1)) / √(n : ℝ) * (nrm (A.u l - N.u l) * (√(n : ℝ))⁻¹)) := by
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : opn (vecMulVec (N.k L (l + 1)) (N.u l) - vecMulVec (A.k L (l + 1)) (A.u l))
      ≤ nrm (A.k L (l + 1) - N.k L (l + 1)) * √(n : ℝ)
        + nrm (N.k L (l + 1)) * nrm (A.u l - N.u l) := by
    refine (opn_vecMulVec_sub_le _ _ _ _).trans ?_
    rw [nrm_sub_comm (N.k L (l + 1)), nrm_sub_comm (N.u l)]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.nrm_u_le l) (nrm_nonneg _)) le_rfl
  rw [Net.grad1, Net.grad1, Nat.add_sub_cancel, ← smul_sub, opn_smul, opn_smul, abs_div,
    Nat.abs_cast, abs_of_pos (inv_pos.2 hn)]
  calc √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹
        * opn (vecMulVec (N.k L (l + 1)) (N.u l) - vecMulVec (A.k L (l + 1)) (A.u l))))
      ≤ √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹ * (nrm (A.k L (l + 1) - N.k L (l + 1)) * √(n : ℝ)
        + nrm (N.k L (l + 1)) * nrm (A.u l - N.u l)))) := by gcongr
    _ = _ := by
        rw [← hnn, Real.sqrt_mul_self hn.le]
        field_simp

lemma scaled_grad2_sub_le (hn : 0 < √(n : ℝ)) (c : ℝ) (N A : Net n d) (L l : ℕ) :
    √(n : ℝ) * opn ((c / n) • (N.grad2 L (l + 1) - A.grad2 L (l + 1)))
      ≤ |c| * (nrm (A.Y L (l + 1) - N.Y L (l + 1)) / √(n : ℝ) * opn (A.W1 (l + 1))
        + nrm (N.Y L (l + 1)) / √(n : ℝ) * (nrm (A.p (l + 1) - N.p (l + 1)) * (√(n : ℝ))⁻¹)) := by
  have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : opn (vecMulVec (N.Y L (l + 1)) (N.p (l + 1)) - vecMulVec (A.Y L (l + 1)) (A.p (l + 1)))
      ≤ nrm (A.Y L (l + 1) - N.Y L (l + 1)) * (opn (A.W1 (l + 1)) * √(n : ℝ))
        + nrm (N.Y L (l + 1)) * nrm (A.p (l + 1) - N.p (l + 1)) := by
    refine (opn_vecMulVec_sub_le _ _ _ _).trans ?_
    rw [nrm_sub_comm (N.Y L (l + 1)), nrm_sub_comm (N.p (l + 1))]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.nrm_p_succ_le l) (nrm_nonneg _)) le_rfl
  rw [Net.grad2, Net.grad2, ← smul_sub, opn_smul, opn_smul, abs_div, Nat.abs_cast,
    abs_of_pos (inv_pos.2 hn)]
  calc √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹
        * opn (vecMulVec (N.Y L (l + 1)) (N.p (l + 1)) - vecMulVec (A.Y L (l + 1)) (A.p (l + 1)))))
      ≤ √(n : ℝ) * (|c| / n * ((√(n : ℝ))⁻¹
        * (nrm (A.Y L (l + 1) - N.Y L (l + 1)) * (opn (A.W1 (l + 1)) * √(n : ℝ))
          + nrm (N.Y L (l + 1)) * nrm (A.p (l + 1) - N.p (l + 1))))) := by gcongr
    _ = _ := by
        rw [← hnn, Real.sqrt_mul_self hn.le]
        field_simp

end norms

/-! ## One step -/

section steps

variable {α : Type*} {F : Filter α} {n d : α → ℕ} {L : ℕ} {N A B : ∀ s, Net (n s) (d s)}
  {c : α → ℝ}

/-- Two vectors close to a third one are close to each other. -/
lemma bd_sub {m : α → ℕ} {v v' w : ∀ s, Fin (m s) → ℝ} (h : Bd F fun s => nrm (v s - w s))
    (h' : Bd F fun s => nrm (v' s - w s)) : Bd F fun s => nrm (v' s - v s) := by
  refine bd_nrm (Y := fun s => nrm (v' s - w s) + nrm (v s - w s)) (by bd_tac)
    (Eventually.of_forall fun s => ?_)
  have e : v' s - v s = (v' s - w s) + (w s - v s) := by abel
  rw [nrm_sub_comm (v s), e]
  exact nrm_add_le _ _

variable (S : Start F L N) (HA : Near F L N A)

include S HA

/-- A network reached by one step is again near the initial one. -/
lemma Step.near (h : Step F L N A B c) : Near F L N B where
  x0 s := (h.x0 s).trans (HA.x0 s)
  V s := (h.V s).trans (HA.V s)
  W1 l hl := by
    have h1 := HA.W1 l hl
    have h2 := h.W1 l hl
    have h3 := h.bd
    have h4 := S.k hl
    refine Bd.mono (Y := fun s => √(n s : ℝ) * opn ((A s).W1 (l + 1) - (N s).W1 (l + 1))
      + √(n s : ℝ) * opn ((B s).W1 (l + 1) - (A s).W1 (l + 1) + (c s / n s) • (N s).grad1 L (l + 1))
      + |c s| * (nrm ((N s).k L (l + 1)) / √(n s : ℝ))) (by bd_tac) ?_
    filter_upwards [S.sqrt_pos] with s hs
    rw [abs_of_nonneg (mul_nonneg hs.le (opn_nonneg _))]
    have e : (B s).W1 (l + 1) - (N s).W1 (l + 1) = ((A s).W1 (l + 1) - (N s).W1 (l + 1))
        + ((B s).W1 (l + 1) - (A s).W1 (l + 1) + (c s / n s) • (N s).grad1 L (l + 1))
        + (-1 : ℝ) • ((c s / n s) • (N s).grad1 L (l + 1)) := by module
    have g := scaled_grad1_le hs (c s) (N s) L l
    have o := (opn_add_le _ _).trans (add_le_add (opn_add_le ((A s).W1 (l + 1) - (N s).W1 (l + 1))
      ((B s).W1 (l + 1) - (A s).W1 (l + 1) + (c s / n s) • (N s).grad1 L (l + 1)))
      (opn_smul (-1) ((c s / n s) • (N s).grad1 L (l + 1))).le)
    rw [← e, abs_neg, abs_one, one_mul] at o
    have := mul_le_mul_of_nonneg_left o hs.le
    rw [mul_add, mul_add] at this
    linarith
  W2 l hl := by
    have h1 := HA.W2 l hl
    have h2 := h.W2 l hl
    have h3 := h.bd
    have h4 : Bd F fun s => nrm ((N s).Y L (l + 1)) / √(n s : ℝ) := S.Y
    have h5 := S.W1 l hl
    refine Bd.mono (Y := fun s => √(n s : ℝ) * opn ((A s).W2 (l + 1) - (N s).W2 (l + 1))
      + √(n s : ℝ) * opn ((B s).W2 (l + 1) - (A s).W2 (l + 1) + (c s / n s) • (N s).grad2 L (l + 1))
      + |c s| * (nrm ((N s).Y L (l + 1)) / √(n s : ℝ) * opn ((N s).W1 (l + 1)))) (by bd_tac) ?_
    filter_upwards [S.sqrt_pos] with s hs
    rw [abs_of_nonneg (mul_nonneg hs.le (opn_nonneg _))]
    have e : (B s).W2 (l + 1) - (N s).W2 (l + 1) = ((A s).W2 (l + 1) - (N s).W2 (l + 1))
        + ((B s).W2 (l + 1) - (A s).W2 (l + 1) + (c s / n s) • (N s).grad2 L (l + 1))
        + (-1 : ℝ) • ((c s / n s) • (N s).grad2 L (l + 1)) := by module
    have g := scaled_grad2_le hs (c s) (N s) L l
    have o := (opn_add_le _ _).trans (add_le_add (opn_add_le ((A s).W2 (l + 1) - (N s).W2 (l + 1))
      ((B s).W2 (l + 1) - (A s).W2 (l + 1) + (c s / n s) • (N s).grad2 L (l + 1)))
      (opn_smul (-1) ((c s / n s) • (N s).grad2 L (l + 1))).le)
    rw [← e, abs_neg, abs_one, one_mul] at o
    have := mul_le_mul_of_nonneg_left o hs.le
    rw [mul_add, mul_add] at this
    linarith

/-- Between two networks near the initial one, the normalized state changes by the initial Jacobian
applied to the change of the state, up to `o_p(1)`. -/
lemma lin_u (HB : Near F L N B) {l : ℕ} (hl : l ≤ L) : Vn F fun s =>
    nrm ((B s).u l - (A s).u l - J ((N s).x l) ((B s).x l - (A s).x l)) := by
  obtain ⟨K, hK, hK'⟩ := HA.dJ S hl
  have h1 : Bd F fun s => nrm ((B s).x l - (A s).x l) := bd_sub (HA.dx S hl) (HB.dx S hl)
  have h2 := HA.sigma_inv S hl
  have hw := S.width
  refine vn_nrm (Y := fun s => 3 * ((sigma ((A s).x l))⁻¹ * (sigma ((A s).x l))⁻¹)
      * (nrm ((B s).x l - (A s).x l) * nrm ((B s).x l - (A s).x l) * (√(n s : ℝ))⁻¹)
    + K s * nrm ((B s).x l - (A s).x l)) (by vn_tac) ?_
  filter_upwards [hK', HA.sigma_pos S hl] with s hs hσ
  have e : (B s).u l - (A s).u l - J ((N s).x l) ((B s).x l - (A s).x l)
      = ((B s).u l - (A s).u l - J ((A s).x l) ((B s).x l - (A s).x l))
        + (J ((A s).x l) ((B s).x l - (A s).x l) - J ((N s).x l) ((B s).x l - (A s).x l)) := by abel
  rw [e]
  refine (nrm_add_le _ _).trans (add_le_add ((nrm_LN_taylor hσ _).trans_eq ?_) (hs.2 _))
  ring

/-- **The response of the state to one step**: `x^l[B] - x^l[A] = -c z^l / √n + o_p(1)`. -/
theorem Step.response (h : Step F L N A B c) {l : ℕ} (hl : l ≤ L) :
    Vn F fun s => nrm ((B s).x l - (A s).x l + (c s * (√(n s : ℝ))⁻¹) • (N s).z L l) := by
  have HB := h.near S HA
  have hc := h.bd
  have hw := S.width
  induction l with
  | zero =>
    refine vn_nrm Vn.zero (Eventually.of_forall fun s => le_of_eq ?_)
    have e : (B s).x 0 = (A s).x 0 := h.x0 s
    rw [e, sub_self, zero_add, Net.z, smul_zero, nrm_zero]
  | succ l ih =>
    have hl' : l < L := by omega
    have ih := ih (by omega)
    -- the preactivation
    have ha : Vn F fun s => nrm ((B s).a (l + 1) - (A s).a (l + 1)
        + (c s * (√(n s : ℝ))⁻¹) • (N s).da L l) := by
      have t1 := h.W1 l hl'
      have t2 := HB.du S hl'.le
      have t3 := S.k hl'
      have t4 := S.vn_of_scaled (HA.W1 l hl')
      have t5 : Bd F fun s => nrm ((B s).u l - (A s).u l) :=
        bd_sub (HA.du S hl'.le) (HB.du S hl'.le)
      have t6 := lin_u S HA HB hl'.le
      have t7 := S.W1 l hl'
      have t8 := S.sigma_inv hl'.le
      refine vn_nrm (Y := fun s => √(n s : ℝ) * opn ((B s).W1 (l + 1) - (A s).W1 (l + 1)
            + (c s / n s) • (N s).grad1 L (l + 1))
          + |c s| * (√(n s : ℝ))⁻¹ * (1 * nrm ((B s).u l - (N s).u l))
            * (nrm ((N s).k L (l + 1)) / √(n s : ℝ))
          + opn ((A s).W1 (l + 1) - (N s).W1 (l + 1)) * nrm ((B s).u l - (A s).u l)
          + opn ((N s).W1 (l + 1))
            * nrm ((B s).u l - (A s).u l - J ((N s).x l) ((B s).x l - (A s).x l))
          + opn ((N s).W1 (l + 1)) * ((sigma ((N s).x l))⁻¹
            * nrm ((B s).x l - (A s).x l + (c s * (√(n s : ℝ))⁻¹) • (N s).z L l)))
        (by vn_tac) ?_
      filter_upwards [S.sigma_pos hl'.le, S.sqrt_pos] with s hs hn
      rw [step_a_eq (N s) (A s) (B s) L l (c s) hs]
      refine (nrm_five _ _ _ _ _).trans ?_
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) (nrm_mulVec_le _ _))
        (nrm_mulVec_le _ _)) ((nrm_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_left (nrm_J_le hs _) (opn_nonneg _)))
      · rw [mul_comm]
        exact (nrm_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_left (Net.nrm_u_le _ _) (opn_nonneg _))
      · exact nrm_cross_le hn (c s) _ _ (by rw [one_mul]; exact Net.nrm_u_le _ _)
    -- the activation
    have hp : Vn F fun s => nrm ((B s).p (l + 1) - (A s).p (l + 1)
        + (c s * (√(n s : ℝ))⁻¹) • gate ((N s).a (l + 1)) ((N s).da L l)) := by
      have g1 := HA.gate_mass S hl' (b := fun s => (N s).da L l) (S.da4 l hl')
      have g2 := HB.gate_mass S hl' (b := fun s => (N s).da L l) (S.da4 l hl')
      refine vn_nrm (Y := fun s => |c s|
          * (nrm (gate ((A s).a (l + 1)) ((N s).da L l) - gate ((N s).a (l + 1)) ((N s).da L l))
              / √(n s : ℝ)
            + nrm (gate ((B s).a (l + 1)) ((N s).da L l) - gate ((N s).a (l + 1)) ((N s).da L l))
              / √(n s : ℝ))
          + 5 * nrm ((B s).a (l + 1) - (A s).a (l + 1) + (c s * (√(n s : ℝ))⁻¹) • (N s).da L l))
        (by vn_tac) ?_
      filter_upwards [S.sqrt_pos] with s hn
      refine (step_p_le _ _ _ _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
      ring
    -- the state
    have t1 := h.W2 l hl'
    have t2 := HB.dp S hl'
    have t3 : Bd F fun s => nrm ((N s).Y L (l + 1)) / √(n s : ℝ) := S.Y
    have t4 := S.vn_of_scaled (HA.W2 l hl')
    have t5 : Bd F fun s => nrm ((B s).p (l + 1) - (A s).p (l + 1)) :=
      bd_sub (HA.dp S hl') (HB.dp S hl')
    have t6 := S.W2 l hl'
    have t7 := S.W1 l hl'
    have t8 := HB.opW1 S hl'
    refine vn_nrm (Y := fun s => √(n s : ℝ) * opn ((B s).W2 (l + 1) - (A s).W2 (l + 1)
            + (c s / n s) • (N s).grad2 L (l + 1)) * opn ((B s).W1 (l + 1))
          + |c s| * (√(n s : ℝ))⁻¹ * (opn ((N s).W1 (l + 1))
              * nrm ((B s).p (l + 1) - (N s).p (l + 1))) * (nrm ((N s).Y L (l + 1)) / √(n s : ℝ))
          + opn ((A s).W2 (l + 1) - (N s).W2 (l + 1)) * nrm ((B s).p (l + 1) - (A s).p (l + 1))
          + opn ((N s).W2 (l + 1)) * nrm ((B s).p (l + 1) - (A s).p (l + 1)
              + (c s * (√(n s : ℝ))⁻¹) • gate ((N s).a (l + 1)) ((N s).da L l))
          + nrm ((B s).x l - (A s).x l + (c s * (√(n s : ℝ))⁻¹) • (N s).z L l))
        (by vn_tac) ?_
    filter_upwards [S.sqrt_pos] with s hn
    rw [step_x_eq (N s) (A s) (B s) L l (c s)]
    refine (nrm_five _ _ _ _ _).trans ?_
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) (nrm_mulVec_le _ _))
      (nrm_mulVec_le _ _)) le_rfl
    · calc _ ≤ _ := nrm_mulVec_le _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (Net.nrm_p_succ_le _ _) (opn_nonneg _)
        _ = _ := by ring
    · exact nrm_cross_le hn (c s) _ _ (Net.nrm_p_succ_le _ _)

/-- **The response of the prediction to one step**: `f[B] - f[A] = -c τ̂_L + o_p(1)`. -/
theorem Step.prediction (h : Step F L N A B c) :
    Vn F fun s => (B s).f L - (A s).f L + c s * (N s).tauHat L L := by
  have HB := h.near S HA
  have h1 := S.V
  have h2 := lin_u S HA HB le_rfl
  have h3 := h.response S HA le_rfl
  have h4 := S.sigma_inv le_rfl
  have hall : ∀ᶠ s in F, ∀ l ∈ range (L + 1), 0 < sigma ((N s).x l) :=
    (eventually_all_finset _).2 fun l hl => S.sigma_pos (by have := mem_range.1 hl; omega)
  refine Vn.mono (Y := fun s => nrm (N s).V
      * nrm ((B s).u L - (A s).u L - J ((N s).x L) ((B s).x L - (A s).x L))
    + nrm (N s).V * ((sigma ((N s).x L))⁻¹
      * nrm ((B s).x L - (A s).x L + (c s * (√(n s : ℝ))⁻¹) • (N s).z L L))) (by vn_tac) ?_
  filter_upwards [hall] with s hs
  have hs' : ∀ l ≤ L, 0 < sigma ((N s).x l) := fun l hl => hs l (mem_range.2 (by omega))
  rw [step_f_eq (N s) (A s) (B s) L (c s) hs' (HA.V s) (HB.V s)]
  refine (abs_add_le _ _).trans (add_le_add (abs_dot_le _ _) ((abs_dot_le _ _).trans ?_))
  exact mul_le_mul_of_nonneg_left (nrm_J_le (hs' L le_rfl) _) (nrm_nonneg _)

/-- (44): an SGD step moves the weights by `-c v_*` up to `o_p(1/√n)`, where `c / n = η χ`. -/
theorem sgd_step {η : α → ℝ} {y : ℝ} (hc : Bd F c)
    (hη : ∀ s, η s * ((A s).f L - y) = c s / n s) :
    Step F L N A (fun s => (A s).sgd L (η s) y) c where
  x0 _ := rfl
  V _ := rfl
  bd := hc
  W1 l hl := by
    have h1 := HA.dk S hl
    have h2 := S.k hl
    have h3 := HA.du S hl.le
    have hw := S.width
    refine Vn.mono (Y := fun s => |c s| * (nrm ((A s).k L (l + 1) - (N s).k L (l + 1)) / √(n s : ℝ)
        + nrm ((N s).k L (l + 1)) / √(n s : ℝ) * (nrm ((A s).u l - (N s).u l) * (√(n s : ℝ))⁻¹)))
      (by vn_tac) ?_
    filter_upwards [S.sqrt_pos] with s hn
    rw [abs_of_nonneg (mul_nonneg hn.le (opn_nonneg _))]
    have e : ((A s).sgd L (η s) y).W1 (l + 1) - (A s).W1 (l + 1)
        + (c s / n s) • (N s).grad1 L (l + 1)
        = (c s / n s) • ((N s).grad1 L (l + 1) - (A s).grad1 L (l + 1)) := by
      simp only [Net.sgd, hη]
      module
    rw [e]
    exact scaled_grad1_sub_le hn _ _ _ _ _
  W2 l hl := by
    have h1 := HA.dY S (l + 1)
    have h2 : Bd F fun s => nrm ((N s).Y L (l + 1)) / √(n s : ℝ) := S.Y
    have h3 := HA.dp S hl
    have h4 := HA.opW1 S hl
    have hw := S.width
    refine Vn.mono (Y := fun s => |c s| * (nrm ((A s).Y L (l + 1) - (N s).Y L (l + 1)) / √(n s : ℝ)
          * opn ((A s).W1 (l + 1)) + nrm ((N s).Y L (l + 1)) / √(n s : ℝ)
          * (nrm ((A s).p (l + 1) - (N s).p (l + 1)) * (√(n s : ℝ))⁻¹))) (by vn_tac) ?_
    filter_upwards [S.sqrt_pos] with s hn
    rw [abs_of_nonneg (mul_nonneg hn.le (opn_nonneg _))]
    have e : ((A s).sgd L (η s) y).W2 (l + 1) - (A s).W2 (l + 1)
        + (c s / n s) • (N s).grad2 L (l + 1)
        = (c s / n s) • ((N s).grad2 L (l + 1) - (A s).grad2 L (l + 1)) := by
      simp only [Net.sgd, hη]
      module
    rw [e]
    exact scaled_grad2_sub_le hn _ _ _ _ _

end steps

/-! ## A fixed number of steps -/

/-- The network after `t` SGD steps. -/
noncomputable def Net.train {n d : ℕ} (L : ℕ) (η y : ℝ) (t : ℕ) (N : Net n d) : Net n d :=
  (Net.sgd L η y)^[t] N

section train

variable {α : Type*} {F : Filter α} {n d : α → ℕ} {L : ℕ} {N : ∀ s, Net (n s) (d s)}

lemma near_refl : Near F L N N where
  x0 _ := rfl
  V _ := rfl
  W1 l hl := by
    refine (Bd.const 0).mono (Eventually.of_forall fun s => le_of_eq ?_)
    rw [sub_self, ← zero_smul ℝ (0 : Matrix (Fin (d s)) (Fin (n s)) ℝ), opn_smul]
    simp
  W2 l hl := by
    refine (Bd.const 0).mono (Eventually.of_forall fun s => le_of_eq ?_)
    rw [sub_self, ← zero_smul ℝ (0 : Matrix (Fin (n s)) (Fin (d s)) ℝ), opn_smul]
    simp

/-- **Theorem 1(ii) along a filter.** With the rate `η = ζ / (n τ)`, after `t` steps the weights have
moved by `O_p(1/√n)`, the error is `(1-ζ)^t χ₀ + o_p(1)`, and the state has moved by
`-χ₀ (1 - (1-ζ)^t) / (√n τ) z^l + o_p(1)`. -/
theorem Start.train (S : Start F L N) {τ ζ y : ℝ} (hτ : 0 < τ)
    (hlim : Tendsto (fun s => (N s).tauHat L L) F (𝓝 τ)) (hχ : Bd F fun s => (N s).f L - y) (t : ℕ) :
    (Near F L N fun s => (N s).train L (ζ / (n s * τ)) y t)
      ∧ (Vn F fun s => (((N s).train L (ζ / (n s * τ)) y t).f L - y)
          - (1 - ζ) ^ t * ((N s).f L - y))
      ∧ ∀ l ≤ L, Vn F fun s => nrm (((N s).train L (ζ / (n s * τ)) y t).x l - (N s).x l
          + (((N s).f L - y) * (1 - (1 - ζ) ^ t) / (√(n s : ℝ) * τ)) • (N s).z L l) := by
  induction t with
  | zero =>
    refine ⟨near_refl, Vn.zero.congr fun s => ?_, fun l _ => Vn.zero.congr fun s => ?_⟩
    · simp [Net.train]
    · simp [Net.train, nrm_zero]
  | succ t ih =>
    obtain ⟨HA, hA, hx⟩ := ih
    set A := fun s => (N s).train L (ζ / (n s * τ)) y t with hAdef
    have hB : ∀ s, (N s).train L (ζ / (n s * τ)) y (t + 1) = (A s).sgd L (ζ / (n s * τ)) y :=
      fun s => Function.iterate_succ_apply' _ _ _
    simp only [hB]
    -- the error is bounded, so the next step is of the form (44)
    have hχt : Bd F fun s => (A s).f L - y := by
      have h := (hA.bd).add ((Bd.const ((1 - ζ) ^ t)).mul hχ)
      have e : (fun s => (A s).f L - y) = fun s => ((A s).f L - y) - (1 - ζ) ^ t * ((N s).f L - y)
          + (1 - ζ) ^ t * ((N s).f L - y) := funext fun s => by ring
      rw [e]; exact h
    have hc : Bd F fun s => ζ / τ * ((A s).f L - y) := (Bd.const _).mul hχt
    have hstep := sgd_step (y := y) (η := fun s => ζ / (n s * τ)) S HA hc fun s => by ring
    refine ⟨hstep.near S HA, ?_, fun l hl => ?_⟩
    · have h1 := hstep.prediction S HA
      have h2 : Vn F fun s => (N s).tauHat L L - τ := by
        have := hlim.sub_const τ
        rwa [sub_self] at this
      have h3 : Vn F fun s => ((A s).sgd L (ζ / (n s * τ)) y).f L - (A s).f L
            + ζ / τ * ((A s).f L - y) * (N s).tauHat L L
          + -1 * (ζ / τ * ((A s).f L - y)) * ((N s).tauHat L L - τ)
          + (1 - ζ) * (((A s).f L - y) - (1 - ζ) ^ t * ((N s).f L - y)) := by vn_tac
      refine h3.congr fun s => ?_
      field_simp
      ring
    · have h1 := hstep.response S HA hl
      have h2 := hx l hl
      have h3 := S.z l hl
      refine vn_nrm (Y := fun s => nrm (((A s).sgd L (ζ / (n s * τ)) y).x l - (A s).x l
            + (ζ / τ * ((A s).f L - y) * (√(n s : ℝ))⁻¹) • (N s).z L l)
          + nrm ((A s).x l - (N s).x l
            + (((N s).f L - y) * (1 - (1 - ζ) ^ t) / (√(n s : ℝ) * τ)) • (N s).z L l)
          + |ζ / τ| * |((A s).f L - y) - (1 - ζ) ^ t * ((N s).f L - y)|
            * (nrm ((N s).z L l) / √(n s : ℝ))) (by vn_tac) (Eventually.of_forall fun s => ?_)
      have e : ((A s).sgd L (ζ / (n s * τ)) y).x l - (N s).x l
            + (((N s).f L - y) * (1 - (1 - ζ) ^ (t + 1)) / (√(n s : ℝ) * τ)) • (N s).z L l
          = (((A s).sgd L (ζ / (n s * τ)) y).x l - (A s).x l
              + (ζ / τ * ((A s).f L - y) * (√(n s : ℝ))⁻¹) • (N s).z L l)
            + ((A s).x l - (N s).x l
              + (((N s).f L - y) * (1 - (1 - ζ) ^ t) / (√(n s : ℝ) * τ)) • (N s).z L l)
            + (-(ζ / τ * (((A s).f L - y) - (1 - ζ) ^ t * ((N s).f L - y)) * (√(n s : ℝ))⁻¹))
              • (N s).z L l := by
        have e1 : ((N s).f L - y) * (1 - (1 - ζ) ^ (t + 1)) / (√(n s : ℝ) * τ)
            = ζ / τ * ((A s).f L - y) * (√(n s : ℝ))⁻¹
              + ((N s).f L - y) * (1 - (1 - ζ) ^ t) / (√(n s : ℝ) * τ)
              + -(ζ / τ * (((A s).f L - y) - (1 - ζ) ^ t * ((N s).f L - y)) * (√(n s : ℝ))⁻¹) := by
          rw [pow_succ]; ring
        rw [e1]; module
      rw [e]
      refine (nrm_add_le _ _).trans (add_le_add (nrm_add_le _ _) (le_of_eq ?_))
      rw [nrm_smul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      ring

end train

end NeuronStat
