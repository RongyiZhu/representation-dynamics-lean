import NeuronStat.Depth
import NeuronStat.Identities
import NeuronStat.Backward
import NeuronStat.WidthLimit
import NeuronStat.TrainingLimit

/-!
# Axiom check

Each command fails the build if the theorem uses `sorry` or anything beyond Lean's three standard
axioms.
-/

/-- info: 'NeuronStat.finite_depth_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.finite_depth_expansion

/-- info: 'NeuronStat.tau_sub_log_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.tau_sub_log_bounded

/-- info: 'NeuronStat.T_div_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.T_div_tendsto

/-- info: 'NeuronStat.depth_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.depth_limit

/-- info: 'NeuronStat.depth_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.depth_ratio

/-- info: 'NeuronStat.hasDerivAt_LN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.hasDerivAt_LN

/-- info: 'NeuronStat.J_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.J_symm

/-- info: 'NeuronStat.J_LN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.J_LN

/-- info: 'NeuronStat.J_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.J_one

/-- info: 'NeuronStat.J_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.J_norm_le

/-- info: 'NeuronStat.Net.Y_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Net.Y_step

/-- info: 'NeuronStat.Net.hasDerivAt_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Net.hasDerivAt_f

/-- info: 'NeuronStat.Net.hasDerivAt_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Net.hasDerivAt_response

/-- info: 'NeuronStat.Net.tauHat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Net.tauHat_eq

/-- info: 'NeuronStat.Net.z_dot_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Net.z_dot_Y

/-- info: 'NeuronStat.measurePreserving_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.measurePreserving_rot

/-- info: 'NeuronStat.conditioning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.conditioning

/-- info: 'NeuronStat.Yred_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Yred_hat

/-- info: 'NeuronStat.bred_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.bred_hat

/-- info: 'NeuronStat.vred_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.vred_hat

/-- info: 'NeuronStat.backward_conditioning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.backward_conditioning

/-- info: 'NeuronStat.tendsto_whp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.tendsto_whp_iff

/-- info: 'NeuronStat.tendsto_zero_of_resample'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.tendsto_zero_of_resample'

/-- info: 'NeuronStat.tendsto_zero_of_resample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.tendsto_zero_of_resample

/-- info: 'NeuronStat.gaussMat_opNorm_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.gaussMat_opNorm_tendsto

/-- info: 'NeuronStat.gate_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.gate_limits

/-- info: 'NeuronStat.forward_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.forward_limits

/-- info: 'NeuronStat.sigma_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.sigma_limit

/-- info: 'NeuronStat.draw_no_kink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.draw_no_kink

/-- info: 'NeuronStat.sigma_pos_whp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.sigma_pos_whp

/-- info: 'NeuronStat.measurePreserving_sepW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.measurePreserving_sepW

/-- info: 'NeuronStat.measurePreserving_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.measurePreserving_weights

/-- info: 'NeuronStat.mkNet_Yback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.mkNet_Yback

/-- info: 'NeuronStat.mkNet_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.mkNet_k

/-- info: 'NeuronStat.mkNet_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.mkNet_z

/-- info: 'NeuronStat.small_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.small_jacobian

/-- info: 'NeuronStat.small_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.small_Y

/-- info: 'NeuronStat.small_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.small_k

/-- info: 'NeuronStat.small_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.small_z

/-- info: 'NeuronStat.backward_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.backward_limits

/-- info: 'NeuronStat.b_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.b_limit

/-- info: 'NeuronStat.exact_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.exact_Y

/-- info: 'NeuronStat.exact_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.exact_k

/-- info: 'NeuronStat.tauHat_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.tauHat_limit

/-- info: 'NeuronStat.response_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.response_limits

/-- info: 'NeuronStat.reduced_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.reduced_response

/-- info: 'NeuronStat.exact_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.exact_response

/-- info: 'NeuronStat.width_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.width_limit

/-- info: 'NeuronStat.nrm_LN_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.nrm_LN_sub_le

/-- info: 'NeuronStat.nrm_LN_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.nrm_LN_taylor

/-- info: 'NeuronStat.nrm_J_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.nrm_J_diff_le

/-- info: 'NeuronStat.nrm_relu_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.nrm_relu_taylor

/-- info: 'NeuronStat.nrm_gate_sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.nrm_gate_sub_sq_le

/-- info: 'NeuronStat.Tight.bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Tight.bd

/-- info: 'NeuronStat.vn_of_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.vn_of_lintegral

/-- info: 'NeuronStat.Near.dx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.dx

/-- info: 'NeuronStat.Near.gate_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.gate_mass

/-- info: 'NeuronStat.Near.dJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.dJ

/-- info: 'NeuronStat.Near.dYback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.dYback

/-- info: 'NeuronStat.Near.dY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.dY

/-- info: 'NeuronStat.Near.dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Near.dk

/-- info: 'NeuronStat.Step.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Step.response

/-- info: 'NeuronStat.Step.prediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Step.prediction

/-- info: 'NeuronStat.sgd_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.sgd_step

/-- info: 'NeuronStat.Start.train' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.Start.train

/-- info: 'NeuronStat.ae_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.ae_regular

/-- info: 'NeuronStat.law_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.law_error

/-- info: 'NeuronStat.LinBdd.fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.LinBdd.fourth

/-- info: 'NeuronStat.few_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.few_small

/-- info: 'NeuronStat.start_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.start_init

/-- info: 'NeuronStat.rms_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.rms_change

/-- info: 'NeuronStat.training_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.training_limit

/-- info: 'NeuronStat.training_sigma_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NeuronStat.training_sigma_pos
