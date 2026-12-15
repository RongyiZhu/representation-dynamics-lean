# Lean 4 check of the representation-dynamics proof

This is a Lean formalization of the main theorem of the post *Neuron Statistics: Representation
Dynamics in Layer-Normalized Residual MLPs*. Equation and lemma numbers refer to the post.
All three parts of Theorem 1 are proved.
It uses Lean 4.36.0 and Mathlib v4.36.0, pinned in `lean-toolchain` and `lakefile.toml`.

## Build

```bash
lake exe cache get
```

```bash
lake build
```

The build fails if a listed theorem depends on `sorry` or a non-standard axiom
(`NeuronStat/AxiomCheck.lean`).

## The main statements

- **Theorem 1(i)** is `width_limit` in `WidthLimit.lean`. The weights have the law (4) (`initLaw`),
  and `mkNet` is the network (1)–(3) with these weights. As `n → ∞` with `d / n → ρ`, in probability,
  `‖z^l‖² / n → T_l` for every `l ≤ L`, and `‖∇f₀‖² / n → τ_L`. With probability tending to one the
  network is differentiable in its weights, so `z^l` is the response (7).
- **Theorem 1(ii)** is `training_limit` in `TrainingLimit.lean`. `Net.train` runs `t` steps of SGD (5)
  on one example, with rate `η = ζ / (n τ_L)` and `0 < ζ < 2`. For fixed `t` and `L ≥ 1`, as `n → ∞`
  with `d / n → ρ`, the differences in (12), (13) and (14) tend to zero in probability, for every
  `l ≤ L`. For all large `n` the initial error has exactly the law `N(-y, 1)`.
- **Theorem 1(iii)** is `depth_limit` and `depth_ratio` in `Depth.lean`.

## What is proved

| Post | Lean | File |
|---|---|---|
| Network (1)–(3), backward pass (17), (18) | `LN`, `Net`, `Net.Y`, `Net.k`, `Net.Y_step` | `Network.lean` |
| Law of the weights (4) | `initLaw`, `mkNet` | `Coupling.lean` |
| Definition 1.2 | `q`, `tau`, `M`, `T`, `K` | `Depth.lean` |
| Lemma 2.1, (16) | `hasDerivAt_LN`, `J_symm`, `J_LN`, `J_one`, `J_norm_le` | `Network.lean` |
| Lemma 2.2(a), gradients (19) | `Net.hasDerivAt_f` | `Identities.lean` |
| Lemma 2.2(b), response (20) | `Net.hasDerivAt_response` | `Identities.lean` |
| Lemma 2.2(c), (21) | `Net.tauHat_eq`, `Net.z_dot_Y` | `Identities.lean` |
| Lemma 3.1 | `tendsto_zero_of_resample'`, `tendsto_zero_of_resample` | `Whp.lean` |
| Lemma 3.2(i), (22) | `FreshVec.limits`, `gate_limits` | `Fresh.lean`, `Draw.lean` |
| Lemma 3.2(ii), (23) | `forward_limits`, `sigma_limit` | `Draw.lean`, `Accuracy.lean` |
| Lemma 3.2(iii) | `ae_regular` | `Initial.lean` |
| Lemma 3.3(i), (24) | `measurePreserving_weights`, `sepW_mulVec_J`, `J_sepW_transpose` | `Coupling.lean` |
| Lemma 3.3(ii), selected form of (18), (20) | `mkNet_x`, `mkNet_a`, `mkNet_Yback`, `mkNet_k`, `mkNet_z` | `Coupling.lean` |
| Definition 3.4, (26), (27) | `Yred`, `bred`, `zred` | `Backward.lean`, `Response.lean` |
| Lemma 3.5 | `small_jacobian`, `small_Y`, `small_k`, `small_z` | `Linear.lean`, `Accuracy.lean` |
| Lemma 3.6(i), (ii) | `backward_limits`, `b_limit` | `Draw.lean` |
| Lemma 3.6(iii) | `exact_Y`, `exact_k`, `tauHat_limit` | `Accuracy.lean`, `WidthLimit.lean` |
| Lemma 4.1(a), (29) | `conditioning` | `Conditioning.lean` |
| Lemma 4.1(b), (30) | `backward_conditioning`, `Yred_hat`, `bred_hat`, `vred_hat` | `Backward.lean` |
| Proposition 4.2, limits in (31) and (33) | `response_limits`, `reduced_response` | `Response.lean`, `Accuracy.lean` |
| Theorem 1(i), (11) | `width_limit` | `WidthLimit.lean` |
| SGD (5) | `Net.sgd`, `Net.train` | `Training.lean`, `Steps.lean` |
| Lemma 5.1, law of `χ₀` | `law_error` | `Initial.lean` |
| Lemma 5.2, in the form used here | `Near.dY`, `Near.dk`, `Step.response` | `Training.lean`, `Steps.lean` |
| Update (44) | `sgd_step` | `Steps.lean` |
| Induction over the steps | `Step.prediction`, `Start.train` | `Steps.lean` |
| Lemma B.1 | `Near.dx`, `Near.du`, `Near.da`, `Near.dp`, `Near.sigma_tendsto` | `Training.lean` |
| Lemma B.2, change of `J^l` | `nrm_J_diff_le`, `Near.dJ` | `Perturb.lean`, `Training.lean` |
| Lemma B.3, (52) | `few_small`, `nrm_gate_sub_sq_le` | `Initial.lean`, `Perturb.lean` |
| Lemma B.4, (53) | `nrm_gate_sub_sq_le`, `LinBdd.fourth`, `Near.gate_mass` | `Perturb.lean`, `Initial.lean`, `Training.lean` |
| Theorem 1(ii), (12)–(14) | `training_limit` | `TrainingLimit.lean` |
| Proposition 6.1, (45) and (47) | `finite_depth_expansion`, `Rem_eq_sum` | `Depth.lean` |
| (48), (49) | `tau_sub_log_bounded`, `T_div_tendsto` | `Depth.lean` |
| Theorem 1(iii), (15) | `depth_limit`, `depth_ratio` | `Depth.lean` |
| Lemma A.1, as boundedness in probability | `gaussMat_opNorm_tendsto` | `Gaussian.lean` |

## Where the Lean statements differ from the post

- **Width.** `n` runs through all integers and `d = d n` is any sequence with `d n / n → ρ`.
- **Derivatives** are taken along arbitrary differentiable paths of weights, not as gradients in a
  normed parameter space. They assume no kink and nonzero LN denominators (`Net.Regular`).
- **Convergence in probability** is written as ordinary convergence along a filter `whp`.
  `tendsto_whp_iff` says that this is the usual definition.
- **Conditioning** is replaced by resampling. "Fresh given the past" means that the matrix can be
  replaced by an independent copy without changing the law of the sample (`Fresh`). Lemma 4.1 is an
  equality of joint laws.
- **Active coordinates** are handled with the mask `gate`, not by selecting rows and columns
  with `P^l`. On the active rows and columns the formulas are those of (25)–(30).
- **Lemma 3.5** has a different proof. The post bounds ranks and Frobenius norms. Here every signal
  is a linear function of the readout with bounded norm (`LinBdd`), so its components along `1` and
  `LN(x)` vanish.
- **Lemma 3.6(i), (ii)** are stated as the limits of all inner products `⟨Ỹ^l, Ỹ^m⟩ₙ`. The
  statements about `G^l = Ỹ^{l-1} - Ỹ^l` follow from them by linearity.
- **Proposition 4.2** gives the limit of `‖z̃^l‖² / n` and of the inner products of `z̃^l` with the
  backward states. The decomposition of `z̃^l` into `ΔM_i Ỹ^i` and the vectors `F^i` in (31) is used
  inside the proof, one block at a time, but is not stated.
- **Training** has a different proof. The post bounds the Jacobians on the whole ball `U_R` and
  integrates along the segment from one iterate to the next. Here consecutive iterates are compared
  directly, by finite differences, so gates that switch between them need no path. The estimates
  hold for any network whose weights are within `O_p(1/√n)` of the initial ones (`Near`), and the
  induction shows that the SGD iterates are. Lemma 5.2 is not stated as a supremum over the ball.
- **Distances between weights** are measured per matrix in operator norm, not in the Euclidean norm
  of `θ`. This also applies to the error in (44).
- **`O_p(1)`** is the predicate `Bd`: the product with anything that tends to zero in probability tends
  to zero in probability. `Tight.bd` derives it from the usual definition.
- **Rates.** Lemmas B.1 and B.2 say that the changes of `σ_l` and `J^l` vanish, without the rate
  `n^{-1/2}`. Lemma B.3 uses the threshold `n^{-1/4}`, without the rate `d^{-1/3}`.
- **SGD at a kink.** `Net.sgd` uses the formulas (19) with the gate equal to zero at a kink, as in the
  post. At initialization there is almost surely no kink (`ae_regular`). During training the LN
  denominators stay positive with probability tending to one (`training_sigma_pos`). That later
  preactivations avoid zero is not proved, and the post does not claim it.
- **Lemma A.1** has no explicit constant. It says that the operator norm is bounded by some constant
  with probability tending to one. The bound `2 · 9^{p+k} exp(-k a² / 2)` is not formalized.
- **Numbering.** `Backward.lean`, `Draw.lean`, `Response.lean` and `Accuracy.lean` number blocks from
  the top: `j` stands for block `L - j`. `Net`, `mkNet` and `width_limit` use the post's order.

## Not formalized

The explicit tail bound in Lemma A.1, the decomposition (31), the suprema over the ball in Lemma 5.2,
and the rates in Lemmas B.1, B.2 and B.3. Theorem 1 is proved here without them.
