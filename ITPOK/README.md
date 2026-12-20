# Rosario–Wang ITPOK: Lean 4 formalization, finite-model Shor-immunity experiment, and white paper

This directory contains the Version 2.2 white paper, the quantum period-finding immunity paper, the kernel-checked Lean 4 finite-field formalization, and the Python finite-model Shor-immunity experiment.

- [White paper PDF](whitepaper/ROSARIO_WANG_Final_Draft.pdf)
- [Editable Markdown](whitepaper/ROSARIO_WANG_Final_Draft.md)
- [Quantum period-finding immunity paper](whitepaper/ROSARIO_WANG_Quantum_Period_Finding_Immunity.pdf)
- [Lean 4 project and build instructions](lean4/README.md)
- [Complete proof registry](lean4/PROOF_REGISTRY.md)
- [Python finite-model Shor-immunity experiment](python-shor-immunity/README.md)
- [Experiment usage, expected pass output, and artifact links](python-shor-immunity/USAGE.md)
- [Observation laboratory](https://github.com/eni6ma/itpok-observation-lab)
- [This directory on GitHub](https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK)

## Verified scope and claim boundary

- **Python (`ITPOK/python-shor-immunity/`):** Exhaustively checks the finite algebraic negations of `NC-1`, `NC-2`, and `NC-3` over small prime fields (`GF(5)`, `GF(7)`, `GF(11)`), together with a discrete-logarithm 2-D DFT control on `Z_7 x Z_7` that recovers every secret from the dual annihilator line, plus the `GF(5)` `13/25` minimax and `GF(7)` `294 x 49` uniformity bounds.
- **Lean 4 (`ITPOK/lean4/`):** Compiled and kernel-checked under Lean `v4.19.0` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` with `0` `sorry` admissions and `0` custom axioms (`BUILD_AND_ADMISSION_SCAN_PASSED`). Formalizes completeness, the `3/Q - 2/Q^2` knowledge-error bound, extraction, full-setup witness-free view simulation, and the classical Shor-precondition lemmas in `RosarioWang/ShorClassical.lean`.
- **Boundary:** Production fields `Q1 = 2^130 - 5` and `Q2 = 2^194 - 33` inherit the same finite-field identities; neither the Python suite nor the Lean package simulates quantum circuits at `Q1` or formalizes quantum Hilbert spaces, CPTP channels, Holevo capacity, or QFT unitarity.

## Verification commands

```bash
bash ITPOK/python-shor-immunity/verify.sh
(cd ITPOK/lean4 && lake build && lake env lean RosarioWang.lean)
python3 ITPOK/lean4/check_lean.py --strict --output-dir /tmp/rw-lean-check
```

The existing observation-laboratory files at the repository root remain separate from this directory.
