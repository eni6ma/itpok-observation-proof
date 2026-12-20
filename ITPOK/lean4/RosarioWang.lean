import RosarioWang.Algebra
import RosarioWang.Protocol
import RosarioWang.FiniteProbability
import RosarioWang.SecuritySketch
import RosarioWang.Primitive
import RosarioWang.Geometry
import RosarioWang.ShorClassical

/-! Audit the transitive dependencies of the native finite model and its examples. -/

#print axioms RosarioWang.gate_expansion
#print axioms RosarioWang.authenticated_batch_completeness
#print axioms RosarioWang.extractTrial_valid
#print axioms RosarioWang.protocol_complete
#print axioms RosarioWang.bad_accept_bound
#print axioms RosarioWang.extraction_gap
#print axioms RosarioWang.seeded_extraction_gap
#print axioms RosarioWang.fresh_trials_failure
#print axioms RosarioWang.extraction_tail_bound
#print axioms RosarioWang.expected_queries_bound
#print axioms RosarioWang.perfect_full_view_simulation
#print axioms RosarioWang.full_setup_view_simulation
#print axioms RosarioWang.verifyDecision_iff
#print axioms RosarioWang.extractFromOffsets_eq_trial
#print axioms RosarioWang.native_primitive_contract
#print axioms RosarioWang.extracted_profile_witness
#print axioms RosarioWang.projection_table_iff
#print axioms RosarioWang.s3_rank_decomposition
#print axioms RosarioWang.s3_rank_coordinates_unique
#print axioms RosarioWang.s3_carry_iff
#print axioms RosarioWang.phi_setup_bijective
#print axioms RosarioWang.phi_setup_mask_uniform_given_verifier
#print axioms RosarioWang.phi_setup_delta_uniform_given_prover
#print axioms RosarioWang.witness_independent_honest_views
#print axioms RosarioWang.quadratic_root_card_le_two
#print axioms RosarioWang.isolated_indicator_stabilizer_trivial
#print axioms RosarioWang.isolated_indicator_stabilizer_trivial_zmod
#print axioms RosarioWang.one_shot_delta_erasure
#print axioms RosarioWang.Conformance.verifier_accepts
#print axioms RosarioWang.Conformance.altered_tag_rejected
#print axioms RosarioWang.Conformance.altered_batch_rejected
#print axioms RosarioWang.Conformance.extractor_returns_valid_input
