# Rosario–Wang: native designated-verifier model in Lean 4

This package formalizes the finite arithmetic experiment accompanying the published paper [Immunity of Information-Theoretic Proof of Knowledge from Quantum Shor HSP Attacks](../whitepaper/ROSARIO_WANG_Quantum_Period_Finding_Immunity.pdf). The setup samples a fresh hidden field key and privately delivers complementary shares. The verifier is designated even though the arithmetic relation is public. This package does not formalize the separate public proof backend.

The [earlier sketch](ROSARIO_WANG_Lean4_Proof_Sketch.md) and [proof registry](PROOF_REGISTRY.md) record the starting obligations; use the current source and axiom audit for proof status.

**Assigned repository directory:** `ITPOK/lean4` in [eni6ma/itpok-observation-proof](https://github.com/eni6ma/itpok-observation-proof). The local package is prepared for that destination; the publication receipt records whether a push has occurred.

## Checked statements
[`Protocol.lean`](RosarioWang/Protocol.lean) proves that each satisfying input passes for every setup and challenge. [`SecuritySketch.lean`](RosarioWang/SecuritySketch.lean) bounds the joint probability of acceptance and failure to recover a satisfying input by `κ = 3/Q − 2/Q²` for a fixed arbitrary classical claimant. With a prover seed sampled independently from a uniform finite space, the same bound follows by averaging. A claimant with acceptance probability `p > κ` yields a checked witness with probability at least `p − κ` per fresh trial. The repetition and survival-sum theorems use independent trial tapes; the survival sum is not a machine-level oracle cost theorem.

The simulator samples offsets and the second response uniformly, reconstructs the first response and output tags, and uses the actual verifier’s challenge or abort. `full_setup_view_simulation` proves equality of finite laws starting from the initializer’s original sample space, for the fixed witness, verifier strategy, and postprocessing in the theorem.

[`Primitive.lean`](RosarioWang/Primitive.lean) connects the reusable verifier and extractor operations to the predicates in the proof. The field-17 example checks acceptance, extraction of `3`, and rejection when either the output tag or the first batch value is modified. [`Geometry.lean`](RosarioWang/Geometry.lean) proves exact table membership by Lagrange interpolation and the S3 integer decomposition and carry equations.

[`ShorClassical.lean`](RosarioWang/ShorClassical.lean) formalizes the classical finite-field hypotheses corresponding to the Shor-precondition negations: `phi_setup_bijective`, `phi_setup_mask_uniform_given_verifier`, `phi_setup_delta_uniform_given_prover`, `witness_independent_honest_views`, `quadratic_root_card_le_two`, `isolated_indicator_stabilizer_trivial`, `isolated_indicator_stabilizer_trivial_zmod`, and `one_shot_delta_erasure`.

## Boundary of the result
`NormalizedCircuit` requires the caller to supply input preservation, correct multiplication outputs, and uniqueness of the gate-consistent trace. The profile theorem transfers extraction to enrollment and projections only given an equivalence with that circuit’s predicate. The package does not supply a production enrollment specification, the complete S3 field-bit compiler, framing and allocation enforcement, a bit-complexity proof, or a quantum-information formalization (Hilbert spaces, CPTP channels, Holevo capacity, or QFT unitarity).

## Status
Kernel-checked under Lean `v4.19.0` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` with `0` `sorry` admissions, `0` custom axioms, and `BUILD_AND_ADMISSION_SCAN_PASSED` from `python3 check_lean.py --strict`.

## Reproduce

```bash
lake build
lake env lean RosarioWang.lean
python3 check_lean.py --strict --output-dir /path/to/test-results/rosario-wang-lean
```

The project pins Lean `v4.19.0` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. On a fresh checkout, use `lake update` and `lake exe cache get` before building. The strict runner separately inventories local sources, runs the build, and inspects the transitive axiom output. The new `--output-dir` keeps validation artifacts outside the source tree.
