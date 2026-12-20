# Usage: finite-model Shor-immunity experiment

This note records the reproduction path for the Python finite-model suite in this directory, the companion Lean 4 package, and the published paper.

## Linked artifacts

- Python source: [https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/python-shor-immunity](https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/python-shor-immunity)
- Lean 4 source: [https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/lean4](https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/lean4)
- Lean 4 package: [../lean4/README.md](../lean4/README.md)
- Published paper: [../whitepaper/ROSARIO_WANG_Quantum_Period_Finding_Immunity.pdf](../whitepaper/ROSARIO_WANG_Quantum_Period_Finding_Immunity.pdf)
- Python validation evidence: [validation/](validation/)
- Lean 4 validation evidence: [../lean4/validation/](../lean4/validation/)
- Experiment README: [README.md](README.md)

## Quickstart

From the repository root:

```bash
bash ITPOK/python-shor-immunity/verify.sh
```

From this directory:

```bash
chmod +x verify.sh
./verify.sh
```

Direct `unittest` invocation:

```bash
python3 -m unittest discover -s tests -v
```

Lean 4 kernel check, from the repository root after installing Lean `v4.19.0`:

```bash
(cd ITPOK/lean4 && lake build && lake env lean RosarioWang.lean)
python3 ITPOK/lean4/check_lean.py --strict --output-dir /tmp/rw-lean-check
```

## Expected pass output

A successful Python run prints one `ok` line per test and ends with:

```text
[PASS] ITPOK python-shor-immunity unittest suite passed
```

The suite contains nine tests. They check:

- discrete-logarithm 2-D DFT recovery of every secret on `Z_7 x Z_7`
- `Phi_setup` bijection and matching verifier-view laws for distinct witnesses (`NC-1`)
- isolated quadratic-root acceptance with trivial stabilizer `{0}` (`NC-2`)
- honest first-query acceptance, tampered-response rejection, and `DeltaErasedError` on a second query (`NC-3`)
- `GF(5)` `13/25` minimax and `GF(7)` `294 x 49` uniformity bounds

A successful Lean strict check reports `BUILD_AND_ADMISSION_SCAN_PASSED`, with `0` `sorry` admissions and `0` custom axioms.

## Claim boundary

Python and Lean check finite algebraic negations of `NC-1`, `NC-2`, and `NC-3` over small prime fields, together with the classical lemmas in `RosarioWang/ShorClassical.lean`. Production fields `Q1 = 2^130 - 5` and `Q2 = 2^194 - 33` inherit the same finite-field identities. Neither harness simulates quantum circuits at `Q1` or executes Shor's algorithm on a quantum computer against `Q1`.
