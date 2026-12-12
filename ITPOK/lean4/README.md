# Rosario–Wang: preliminary Lean 4 proof sketch

Companion to **Rosario–Wang Final Draft, Version 2.2**; its algebra and security targets preserve Version 2.1. Prepared December 11, 2026.

Start with **ROSARIO_WANG_Lean4_Proof_Sketch.md** for the mathematical targets, plain-language pseudocode, model boundaries, and proof-obligation map.

**Published source snapshot:** [`ITPOK/lean4`, commit `ea2e213`](https://github.com/eni6ma/itpok-observation-proof/tree/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4) in [eni6ma/itpok-observation-proof](https://github.com/eni6ma/itpok-observation-proof). The immutable source commit is `ea2e213dc5bb9d928affdb271cec6d0ea19c31dc`. Publication does not alter the preliminary formalization status recorded below.

## Source files

| File | Purpose |
|:--|:--|
| `RosarioWang/Algebra.lean` | Authentication, multiplication, batching, extraction identities, and simulator algebra; explicit proof scripts with no proof admissions. |
| `RosarioWang/Protocol.lean` | Typed setup, public circuit semantics, messages, verifier, claimant interface, and candidate extraction. |
| `RosarioWang/FiniteProbability.lean` | Exact finite counting probabilities, law equality, and the three basic probability obligations. |
| `RosarioWang/SecuritySketch.lean` | Accepted-invalid bound, extraction gap and repetition, and full-view simulation targets. |
| `RosarioWang.lean` | Imports and `#print axioms` inspection targets. |
| `check_lean.py` | Candidate build runner and optional strict admission gate; environment check returned NOT_RUN because Lake is unavailable. |
| `lean-toolchain`, `lakefile.toml` | Verified compatible version pins; compilation remains pending. |
| `audit_sketch.py` | Structural source inventory; counts proof holes and local imports. It does not run or replace Lean. |

## Status

**Preliminary, uncompiled Lean 4 / Mathlib source.** Lean, Lake, and Elan were unavailable in the preparation environment. The algebra module has explicit candidate proofs, and security modules contain deliberately visible `sorry` obligations. Statements depending on those obligations are unfinished, including statements whose own short proof is an `exact` application of an unfinished lemma.

No custom `axiom` declaration asserts a security result. This source has no claim of kernel-checked completeness, knowledge soundness, or zero knowledge yet.

## Use in a Lean project

The supplied Lake project pins Lean `v4.19.0` and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (the `v4.19.0` tag). The compatible toolchain string was verified from that Mathlib tag's public `lean-toolchain` file. This is a reproducible candidate environment; the sketch has not been compiled against it. With Elan/Lean installed, resolve the dependency and build:

```bash
lake update
lake exe cache get
lake build RosarioWang.Algebra
lake build RosarioWang.Protocol
lake build RosarioWang.FiniteProbability
lake build RosarioWang.SecuritySketch
lake env lean RosarioWang.lean
```

These are validation instructions, not commands already executed here. `lean-toolchain` and `lakefile.toml` pin the candidate environment. `lake update` creates the dependency manifest. The runner `python3 check_lean.py --fetch-cache` records build and axiom-output logs; adding `--strict` also rejects visible admissions or `sorryAx`. The strict gate is expected to fail until the open proofs are completed. A successful sketch build alone is not a security certificate.

First resolve any elaboration or API issues. Then discharge the recorded proof obligations, instantiate the concrete circuit compiler, connect the finite experiments to the oracle execution model, and inspect every final theorem with `#print axioms`. A build that allows `sorry` is still an incomplete formalization.

For a source-only inventory:

```bash
python3 audit_sketch.py
```

That command rewrites `validation/sketch_audit.json` with module hashes, counts, and detected compiler availability. It never marks a theorem as Lean-verified.

## Reading convention

`F` is a finite field, `Q = Fintype.card F`, `n` is the number of private inputs, `g` the number of multiplication gates, and `h` the number of required zero outputs. The designated verifier has a secret global key `delta`; the prover's setup type has no such field. Fixed strategies and auxiliary information precede fresh setup sampling.

All probability claims in the source are exact finite rational statements. Oracle-machine semantics, general random-tape averaging, polynomial bit complexity, and concrete geometric-circuit compilation are explicit extension tasks in the companion guide.
