# Rosario–Wang Lean 4 Proof Registry

**Source status:** preliminary, uncompiled Lean 4 / Mathlib sketch. Prepared December 11, 2026.

**Repository:** https://github.com/eni6ma/itpok-observation-proof  
**Published source directory:** [`ITPOK/lean4`](https://github.com/eni6ma/itpok-observation-proof/tree/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4)  
**Immutable source commit:** [`ea2e213dc5bb9d928affdb271cec6d0ea19c31dc`](https://github.com/eni6ma/itpok-observation-proof/commit/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc)

This registry covers all 45 theorem declarations and the `simulationTapeEquiv` definition containing two inverse-proof obligations. The local source inventory finds 11 admitted proof bodies, no custom axiom declarations, and no missing local module imports. Lean, Lake, and Elan were unavailable; no row is a claimed kernel-checked result.

## Status key

| Code | Meaning | Theorem count |
|:--|:--|--:|
| S | Explicit candidate script; no identified admitted dependency in the current source; uncompiled. | 33 |
| O | Own proof body has an explicit `sorry`; uncompiled. | 9 |
| D | Explicit composition depends on open proof obligations; uncompiled. | 3 |

The additional registered definition has two admitted proof fields. O rows may also depend on admitted declarations; those dependencies are listed explicitly. The dependency assessment is a source review, not an output from `#print axioms`. Planned proof dependencies are distinguished from dependencies actually written in the current proof composition.

## Complete declaration mapping

### Algebra

| Registry ID | Declaration | Paper anchor | Stage |
|:--|:--|:--|:--|
| RW-L4-A01 | [`update_authKey`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L49) | Equation (7); Section 4.1 | S |
| RW-L4-A02 | [`extract_maskedOffset`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L56) | Equations (7), (24); Section 8.1 | S |
| RW-L4-A03 | [`honest_direct_key`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L62) | Equation (7); Theorem 6.1 | S |
| RW-L4-A04 | [`maskedOffset_bijective`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L68) | Equation (17); Section 9.1 | S |
| RW-L4-A05 | [`weightedSum_add`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L88) | Equations (8), (16); supporting algebra | S |
| RW-L4-A06 | [`weightedSum_mul_right`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L93) | Equations (8), (16); supporting algebra | S |
| RW-L4-A07 | [`weightedSum_congr`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L97) | Equation (16); supporting algebra | S |
| RW-L4-A08 | [`affine_authentication`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L106) | Equation (8); Section 4.2 | S |
| RW-L4-A09 | [`gateResidual_eq_zero_iff`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L130) | Equation (10); Section 5.2 | S |
| RW-L4-A10 | [`gate_expansion`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L135) | Equation (15); Theorems 6.1, 7.1 | S |
| RW-L4-A11 | [`honest_gate_check`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L143) | Equations (15), (16); Theorem 6.1 | S |
| RW-L4-A12 | [`zero_output_accepts`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L169) | Equation (14); Theorem 6.1 | S |
| RW-L4-A13 | [`blinded_batch_expansion`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L174) | Equations (15), (16), (20) | S |
| RW-L4-A14 | [`batch_completeness`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L185) | Equation (16); Theorem 6.1 | S |
| RW-L4-A15 | [`authenticated_batch_completeness`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L203) | Equations (13)-(16); Theorem 6.1 | S |
| RW-L4-A16 | [`simulateU_check`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L226) | Equation (28); Section 9.2 | S |
| RW-L4-A17 | [`accepting_pair_determined`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L232) | Equations (14), (28); Section 9.2 | S |
| RW-L4-A18 | [`honest_response_simulation_identity`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L242) | Equation (29); Theorem 9.1 | S |
| RW-L4-A19 | [`batchV_bijective`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L254) | Equation (29); Section 9.2 | S |
| RW-L4-A20 | [`opening_difference`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L268) | Equation (18); Section 6.2 | S |
| RW-L4-A21 | [`distinct_opening_forces_key`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L284) | Equation (18); Section 6.2 | S |
| RW-L4-A22 | [`opening_key_unique`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Algebra.lean#L294) | Equation (18); Section 6.2 | S |

### Protocol

| Registry ID | Declaration | Paper anchor | Stage |
|:--|:--|:--|:--|
| RW-L4-P01 | [`affineForm_authenticated`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L62) | Equation (8); Section 4.2 | S |
| RW-L4-P02 | [`invalid_witness_has_bad_constraint`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L100) | Section 7.4; Theorem 7.1 | S |
| RW-L4-P03 | [`updated_keys_authenticate`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L126) | Equation (7); Section 7.1 | S |
| RW-L4-P04 | [`honest_trace_recovered`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L168) | Equations (7), (24); Theorem 6.1 | S |
| RW-L4-P05 | [`protocol_complete`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L176) | Theorem 6.1; Equations (14)-(16) | O; own: C1 |
| RW-L4-P06 | [`extractTrial_valid`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/Protocol.lean#L221) | Section 8.1; Theorem 8.1; Equation (4) | S |

### FiniteProbability

| Registry ID | Declaration | Paper anchor | Stage |
|:--|:--|:--|:--|
| RW-L4-F01 | [`finiteProb_congr`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L38) | Sections 7-9; finite probability infrastructure | S |
| RW-L4-F02 | [`finiteProb_false`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L42) | Sections 7-9; finite probability infrastructure | S |
| RW-L4-F03 | [`finiteProb_true`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L46) | Sections 7-9; finite probability infrastructure | S |
| RW-L4-F04 | [`finiteProb_mono`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L52) | Equation (25); Section 8.1 | S |
| RW-L4-F05 | [`finiteProb_equiv`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L66) | Equations (17), (29)-(30); Sections 6.2, 9 | S |
| RW-L4-F06 | [`finiteLawEq_of_equiv`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L88) | Equation (30); Theorem 9.1 | S |
| RW-L4-F07 | [`finiteProb_linear_zero`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L111) | Equation (19); Section 7.2 | O; own: F1 |
| RW-L4-F08 | [`finiteProb_quadratic_root_le_two`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L122) | Equations (20)-(21); Section 7.2 | O; own: F2 |
| RW-L4-F09 | [`finiteProb_gap`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/FiniteProbability.lean#L134) | Equation (25); Section 8.1 | O; own: F3 |

### SecuritySketch

| Registry ID | Declaration | Paper anchor | Stage |
|:--|:--|:--|:--|
| RW-L4-S01 | [`bad_accept_bound`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L55) | Equation (23); Theorem 7.1 | O; own: S1 |
| RW-L4-S02 | [`extraction_gap`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L76) | Equation (25); Theorem 8.1 | D; depends: F3, S1 |
| RW-L4-S03 | [`fresh_trials_failure`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L88) | Equation (26); Section 8.2 | O; own: E2 |
| RW-L4-S04 | [`extraction_tail_bound`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L96) | Equation (26); Theorem 8.1 | O; own: E3 |
| RW-L4-S05 | [`expected_queries_bound`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L114) | Equation (26); Theorem 8.1 | O; own: E4 |
| RW-L4-S06 | [`simulationTapeEquiv`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L195) | Equations (17), (29); Sections 9.1-9.2 | O; own: Z1a, Z1b |
| RW-L4-S07 | [`views_match_under_reparameterization`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L209) | Equations (28)-(30); Theorem 9.1 | O; own: Z2; depends: Z1a, Z1b |
| RW-L4-S08 | [`perfect_view_simulation`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L221) | Equation (30); Theorem 9.1 | D; depends: Z1a, Z1b, Z2 |
| RW-L4-S09 | [`perfect_full_view_simulation`](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/RosarioWang/SecuritySketch.lean#L230) | Equations (30)-(31); Section 9.3; Theorem 9.1 | D; depends: Z1a, Z1b, Z2 |

## Claim and dependency details

### RW-L4-A01 — RosarioWang.update_authKey

Every actual offset authenticates the extracted value u+d.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 49.  
Paper: Equation (7); Section 4.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A02 — RosarioWang.extract_maskedOffset

An honest masked offset recovers its exact value.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 56.  
Paper: Equations (7), (24); Section 8.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A03 — RosarioWang.honest_direct_key

Updated keys authenticate honestly committed values.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 62.  
Paper: Equation (7); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A04 — RosarioWang.maskedOffset_bijective

The mask-to-offset map is a bijection for each fixed value.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 68.  
Paper: Equation (17); Section 9.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A05 — RosarioWang.weightedSum_add

Weighted finite sums distribute over addition.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 88.  
Paper: Equations (8), (16); supporting algebra.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A06 — RosarioWang.weightedSum_mul_right

A fixed right scalar factors out of a weighted finite sum.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 93.  
Paper: Equations (8), (16); supporting algebra.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A07 — RosarioWang.weightedSum_congr

Pointwise-equal gate expressions have equal weighted sums.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 97.  
Paper: Equation (16); supporting algebra.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A08 — RosarioWang.affine_authentication

Public affine combinations preserve the authentication identity.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 106.  
Paper: Equation (8); Section 4.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A09 — RosarioWang.gateResidual_eq_zero_iff

A multiplication residual is zero exactly for a correct gate.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 130.  
Paper: Equation (10); Section 5.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A10 — RosarioWang.gate_expansion

An arbitrary gate key expands into constant, linear, and residual-quadratic terms.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 135.  
Paper: Equation (15); Theorems 6.1, 7.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A11 — RosarioWang.honest_gate_check

For a correct gate the quadratic residual vanishes.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 143.  
Paper: Equations (15), (16); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A12 — RosarioWang.zero_output_accepts

The mask of a zero-valued output equals its authentication key.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 169.  
Paper: Equation (14); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A13 — RosarioWang.blinded_batch_expansion

The full blinded batch retains the challenge-weighted residual term.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 174.  
Paper: Equations (15), (16), (20).  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A14 — RosarioWang.batch_completeness

Correct gate identities imply the blinded batch equality.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 185.  
Paper: Equation (16); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A15 — RosarioWang.authenticated_batch_completeness

Batch completeness instantiated with actual authenticated multiplication keys.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 203.  
Paper: Equations (13)-(16); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A16 — RosarioWang.simulateU_check

The simulated first response satisfies the verifier affine equation.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 226.  
Paper: Equation (28); Section 9.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A17 — RosarioWang.accepting_pair_determined

An accepting pair is determined by its second response and verifier line.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 232.  
Paper: Equations (14), (28); Section 9.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A18 — RosarioWang.honest_response_simulation_identity

The honest first response equals reconstruction from its second response.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 242.  
Paper: Equation (29); Theorem 9.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A19 — RosarioWang.batchV_bijective

Translation by the batch aggregate is bijective in the blinding value.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 254.  
Paper: Equation (29); Section 9.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A20 — RosarioWang.opening_difference

Two openings of one key impose the claimed linear equation on the global key.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 268.  
Paper: Equation (18); Section 6.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A21 — RosarioWang.distinct_opening_forces_key

Distinct opened values determine a unique candidate global key.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 284.  
Paper: Equation (18); Section 6.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-A22 — RosarioWang.opening_key_unique

Two keys that admit the same distinct openings must coincide.

Source: `ITPOK/lean4/RosarioWang/Algebra.lean`; declaration begins at line 294.  
Paper: Equation (18); Section 6.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-P01 — RosarioWang.affineForm_authenticated

The typed affine-form interface preserves authentication.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 62.  
Paper: Equation (8); Section 4.2.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-P02 — RosarioWang.invalid_witness_has_bad_constraint

An invalid extracted input entails a bad multiplication or a nonzero required output.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 100.  
Paper: Section 7.4; Theorem 7.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

Planned proof dependencies / instantiation requirements: C0: instantiate valid circuit semantics.

### RW-L4-P03 — RosarioWang.updated_keys_authenticate

Every submitted offset defines the value authenticated by the updated key.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 126.  
Paper: Equation (7); Section 7.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-P04 — RosarioWang.honest_trace_recovered

The extracted honest direct trace is the evaluator trace.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 168.  
Paper: Equations (7), (24); Theorem 6.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-P05 — RosarioWang.protocol_complete

A satisfying honest witness is accepted for every setup and challenge.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 176.  
Paper: Theorem 6.1; Equations (14)-(16).  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: C1.

Planned proof dependencies / instantiation requirements: honest_direct_key; affineForm_authenticated; authenticated_batch_completeness; zero_output_accepts.

### RW-L4-P06 — RosarioWang.extractTrial_valid

Every returned extraction candidate satisfies the public relation.

Source: `ITPOK/lean4/RosarioWang/Protocol.lean`; declaration begins at line 221.  
Paper: Section 8.1; Theorem 8.1; Equation (4).  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F01 — RosarioWang.finiteProb_congr

Pointwise-equivalent events have identical finite probabilities.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 38.  
Paper: Sections 7-9; finite probability infrastructure.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F02 — RosarioWang.finiteProb_false

The impossible event has probability zero.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 42.  
Paper: Sections 7-9; finite probability infrastructure.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F03 — RosarioWang.finiteProb_true

The certain event has probability one on a nonempty finite space.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 46.  
Paper: Sections 7-9; finite probability infrastructure.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F04 — RosarioWang.finiteProb_mono

Event containment implies monotonicity of probability.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 52.  
Paper: Equation (25); Section 8.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F05 — RosarioWang.finiteProb_equiv

A sample-space bijection preserves event probabilities.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 66.  
Paper: Equations (17), (29)-(30); Sections 6.2, 9.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F06 — RosarioWang.finiteLawEq_of_equiv

Pointwise matching views under a bijection induce equal laws.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 88.  
Paper: Equation (30); Theorem 9.1.  
Current status: EXPLICIT_SCRIPT_UNCOMPILED; compiler: NOT_RUN.

### RW-L4-F07 — RosarioWang.finiteProb_linear_zero

A fixed nonzero linear form vanishes with probability exactly 1/Q.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 111.  
Paper: Equation (19); Section 7.2.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: F1.

### RW-L4-F08 — RosarioWang.finiteProb_quadratic_root_le_two

A quadratic with nonzero leading coefficient accepts at most 2/Q of uniform keys.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 122.  
Paper: Equations (20)-(21); Section 7.2.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: F2.

### RW-L4-F09 — RosarioWang.finiteProb_gap

A joint accepted-invalid bound gives the extraction probability gap.

Source: `ITPOK/lean4/RosarioWang/FiniteProbability.lean`; declaration begins at line 134.  
Paper: Equation (25); Section 8.1.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: F3.

### RW-L4-S01 — RosarioWang.bad_accept_bound

Acceptance with no valid extracted candidate has probability at most 3/Q-2/Q^2.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 55.  
Paper: Equation (23); Theorem 7.1.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: S1.

Planned proof dependencies / instantiation requirements: invalid_witness_has_bad_constraint; F1; F2; gate_expansion; finite setup averaging.

### RW-L4-S02 — RosarioWang.extraction_gap

The valid-candidate probability is at least acceptance probability minus knowledge error.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 76.  
Paper: Equation (25); Theorem 8.1.  
Current status: DEPENDS_ON_OPEN_PROOF; compiler: NOT_RUN.

Open dependencies visible in the declared construction: F3, S1.

### RW-L4-S03 — RosarioWang.fresh_trials_failure

The failure probability of t fresh independent copies is (1-s)^t.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 88.  
Paper: Equation (26); Section 8.2.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: E2.

### RW-L4-S04 — RosarioWang.extraction_tail_bound

Fresh-copy failure probability is at most (1-p+kappa)^t.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 96.  
Paper: Equation (26); Theorem 8.1.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: E3.

Planned proof dependencies / instantiation requirements: E2; extraction_gap; probability range bounds.

### RW-L4-S05 — RosarioWang.expected_queries_bound

Under a positive gap, the summable survival-series bound is at most 1/(p-kappa).

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 114.  
Paper: Equation (26); Theorem 8.1.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: E4.

Planned proof dependencies / instantiation requirements: E2; extraction_gap; geometric series; E5 for oracle-counter interpretation.

### RW-L4-S06 — RosarioWang.simulationTapeEquiv

Triangular direct-mask/blinding reparameterization, including verifier abort.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 195.  
Paper: Equations (17), (29); Sections 9.1-9.2.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: Z1a, Z1b.

### RW-L4-S07 — RosarioWang.views_match_under_reparameterization

Real and simulated protocol views coincide under the tape reparameterization.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 209.  
Paper: Equations (28)-(30); Theorem 9.1.  
Current status: DIRECT_ADMISSION; compiler: NOT_RUN.

Direct admitted obligations: Z2.

Open dependencies visible in the declared construction: Z1a, Z1b.

Planned proof dependencies / instantiation requirements: honest_response_simulation_identity; zero_output_accepts.

### RW-L4-S08 — RosarioWang.perfect_view_simulation

Conditional real and simulated protocol-view laws are identical.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 221.  
Paper: Equation (30); Theorem 9.1.  
Current status: DEPENDS_ON_OPEN_PROOF; compiler: NOT_RUN.

Open dependencies visible in the declared construction: Z1a, Z1b, Z2.

### RW-L4-S09 — RosarioWang.perfect_full_view_simulation

Every deterministic private postprocessing preserves exact view-law equality.

Source: `ITPOK/lean4/RosarioWang/SecuritySketch.lean`; declaration begins at line 230.  
Paper: Equations (30)-(31); Section 9.3; Theorem 9.1.  
Current status: DEPENDS_ON_OPEN_PROOF; compiler: NOT_RUN.

Open dependencies visible in the declared construction: Z1a, Z1b, Z2.

## Interfaces beyond the finite sketch

The following are explicit development obligations rather than completed Lean theorems: C0 (concrete acyclic circuit semantics), S2 (general prover random-tape averaging), E5 (fresh-copy oracle execution, almost-sure termination, and the expectation interpretation), E6 (polynomial field-operation and bit cost), Z0 (the equivalent conditional-setup law), Z4 (averaging over original setup, verifier coins, and admissible baselines), and G1 (geometric compiler correctness).

The circuit record contains structural evaluation laws; it does not contain a field asserting the protocol security conclusion. The prover strategy is fixed before fresh setup and receives no verifier secret key. The simulator retains original verifier setup and has no witness argument. A complete formalization must preserve all three modeling facts.

## Actual inventory and planned proof tests

The actual executed check is `python3 audit_sketch.py`: a source inventory with counts, hashes, admission locations, and local-import checks. It does not compile Lean. The planned Lean checks are the module builds and the `#print axioms` commands in `RosarioWang.lean`. After all admissions are discharged, audit every exported final theorem and its transitive dependencies.

Public documentation: [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/); [Mathlib polynomial roots](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Roots.html).
