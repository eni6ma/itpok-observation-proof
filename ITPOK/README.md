# Rosario–Wang ITPOK: formalization and white paper

This directory contains the Version 2.2 white paper and its preliminary Lean 4 companion.

- [White paper PDF](whitepaper/ROSARIO_WANG_Final_Draft.pdf)
- [Editable Markdown](whitepaper/ROSARIO_WANG_Final_Draft.md)
- [Lean 4 project and build instructions](lean4/README.md)
- [Proof-development guide](lean4/ROSARIO_WANG_Lean4_Proof_Sketch.md)
- [Complete proof registry](lean4/PROOF_REGISTRY.md)
- [Source inventory](lean4/validation/sketch_audit.json)

The registry maps 45 theorem declarations and the simulation equivalence definition to the paper. The preliminary source has 11 explicit proof admissions. The algebra module has explicit scripts with no admissions; Lean compilation is pending. The pinned candidate project and build-check runner make those next steps reproducible.

The existing observation-laboratory files are separate from this formalization directory. The paper's Appendix F explains the theorem and validation mapping.
