# Rosario–Wang ITPOK — Validation and Formatting Report

**Version:** 2.2  
**Date:** 11 December 2026  
**Manuscript:** *Rosario–Wang Information-Theoretic Proof of Knowledge*  
**Status:** Technical White Paper, original ITPOK style.

## 1. Deliverable and review scope

The manuscript contains 11,228 whitespace-delimited words in the body and bibliography, including mathematical notation and algorithms; the complete Markdown contains 11,290. The print edition has 32 US Letter pages in the original ITPOK journal style, with title, authors, abstract, and opening argument on the first page. It contains 49 numbered equations, three figures, ten tables, six appendices, and 14 public bibliography entries.

The canonical text is Markdown. The generated LaTeX and PDF carry the same substantive content. The supplied byline is preserved: Frank Dylan Rosario; Dr. Lin Wang; Dr. Octavia Sulea; Dr. Francisco Perez; Dr. Taher Elgamal; and Dr. Lucas Root.

The work checks the mathematical specification, proof dependencies, finite algebra, parameter arithmetic, source attribution, source integrity, and rendered document. The version 2.1 review confirms that all displayed equations, reference algorithms, and bibliography entries are preserved exactly from version 2.0.

## 2. Substantive reconstruction

Version 1.0 used a private registered-secret relation and an explicitly authorized mask-and-verdict extraction interface. Its online verifier already held only target tags, not the witness. The new construction replaces witness-dependent target provisioning with input-independent correlations and a public circuit relation.

The new initializer receives only a field, capacity, party identifiers, and proof identifier. It samples the global secret key and random correlation rows without receiving a witness. A universal extractor emulates that setup, reads actual claimant offset messages, recovers private inputs, and evaluates the public relation. No secret equality oracle or witness-holding checker is used.

The registered construction remains in Appendix A as a separate supporting result. Appendix D corrects the proposed computational alternative. Appendix E specifies the circuit-knowledge primitive and maps its formal requirements to their realizing theorems.

## 3. Main mathematical results reviewed

| Result | Validated reasoning and boundary |
|:--|:--|
| Perfect completeness | The authenticated multiplication expansion and zero-output openings imply acceptance for every honest valid witness, including a zero global key. |
| Input-independent setup | The verifier's original global key and row keys are jointly uniform; the prover's setup is independent of the global key. |
| Commitment hiding | Given the original verifier setup and a fixed witness independent of fresh rows, every offset is independently uniform. |
| Accepted-invalid bound | Incorrect multiplication assignments yield random batch cancellation with probability `1/Q`; otherwise the checking polynomial has degree two and at most two roots. |
| Correct multiplication / invalid output case | A nonzero required output yields a nonconstant linear equation in the hidden key. This disjoint case is maximized with the previous case, not added to it. |
| Exact knowledge-error expression | The manuscript proves the joint bound `Pr[Accept and invalid extracted witness] <= 3/Q - 2/Q^2`. The acceptance gap supplies the positive public-validation probability used by extraction. |
| Universal extraction | Public validation of recovered inputs succeeds with probability at least `p - kappa`. Independent fresh straight-line executions give expected invocations at most `1/(p-kappa)`. |
| Full-view simulation | Original verifier-side keys, uniform offsets, an affine-line batch response, and original zero-output keys reproduce the exact permitted malicious-verifier view. |
| Verifier state edits | Simulation retains the original delivered setup when generating honest-prover messages, while executing the verifier's own altered local checks. |
| Arbitrary finite verifier behavior | Exact distributional equality extends beyond efficient verifiers with polynomial additional work, without promising absolute polynomial time for an unbounded verifier's computation. |
| General table lookup | Domain and interpolation polynomials are equivalent to the public table predicate and have explicit linear circuit cost. |
| Structured S3 lookup | The bounded integer equations, binary slack constraints, and carries encode the three balanced labels exactly over a sufficiently large prime field. |

The main theorem requires one fresh key and fresh rows per proof, all offsets before the challenge, one complete final response before feedback, and a fixed valid witness independent of the consumed fresh setup for privacy. Private setup delivery, honest preprocessing, and row retirement are explicit model conditions.

Auxiliary information may already correlate with the witness but may not reveal the fresh complementary setup share. The privacy statement is conditional on the public instance and baseline. It does not assert that a public statement itself carries no information about its witness.

## 4. Exact finite and numerical checks

The existing finite-arithmetic validation programs completed successfully in the prior review; their unchanged results are retained here. The new Lean source and registry inventory checks passed. The Lean build runner returned NOT_RUN because Lake is unavailable; Lean compilation and proof completion have not been claimed.

| Check | Coverage |
|:--|:--|
| Offset and key identity | All 2,401 assignments over the field of seven elements |
| Conditional offset uniformity | 343 fixed key/witness settings, seven masks per setting |
| Multiplication expansion | 823,543 assignments, including 117,649 valid multiplication assignments |
| Blinded response distribution | 2,401 conditioned aggregate/key settings and 16,807 real outcomes |
| Nonzero degree-at-most-two polynomials | All 342 such polynomials over the field of seven elements |
| Batch cancellation | Every nonzero error vector and challenge in dimensions one through three |
| S3 forward and inverse geometry | All 50,050 ranks and all 343,000 possible label triples |
| S3 range/slack checks | All assignments for ranges 11, 70, and 715; including 1,048,576 assignments for the largest range |
| Public interpolation lookup | All 343 three-entry output tables over the field of seven elements; 16,807 candidate pairs |
| Small balanced-partition family | All 90 balanced maps for `N=6, H=3` |
| Registered mask-view law | All 27 unmasked vectors and all 27 masks for a three-coordinate example |
| Registered extraction potential | Every integer transition through state 256, alongside the general proof |

The structured S3 circuit has exactly the stated reference counts:

- 92 private inputs: six value inputs, 84 range/slack bits, and two carries.
- 86 multiplication gates: 84 bitness checks and two carry-bitness checks.
- 101 zero constraints: 86 bitness outputs, 12 range equalities, and three geometric equalities.
- 179 correlation rows, including the dedicated blind row.
- 281 prover-to-verifier and 86 verifier-to-prover field elements.
- 359 field units of independent setup entropy.

The general public-table compiler's manuscript bound of `2N-2` multiplication gates is conservative. The validator also records the tighter `2N-3` nonlinear count obtained by eliminating a public-scalar Horner step. Neither count asserts constant cost for arbitrary fresh tables.

The conservative field-budget exponents are reproduced as follows:

| Field cardinality | Exponent of `3/Q` | Meets the 128-bit error target? |
|:--|--:|:--|
| `2^128` | 126.4150374993 | No |
| `2^129` | 127.4150374993 | No |
| `2^130` | 128.4150374993 | Yes |
| `2^131` | 129.4150374993 | Yes |

The JSON distinguishes these conservative bounds from the exact theorem expression `3/Q-2/Q^2`. The prime-field requirement of the compact integer compiler is separate from this binary-extension-field cardinality comparison.

For the retained registered profiles, the exact collision probability is `714/50049`; 21 independent projections give exponent `128.7567405436…`. The uniform credential entropy is `999.1092767111…` bits, and one raw balanced frame leaves `606.8351636266…` bits under the independent uniform prior. These statements do not apply to a compromised direct input mask in RW-Circuit.

## 5. Exact field certificate

The package gives the concrete representation `GF(2)[X]/(X^130+X^3+1)`. The irreducibility certificate verifies the final Frobenius identity at degree 130 and the three gcd checks at iterations 65, 26, and 10. The distinct prime divisors of 130 are 2, 5, and 13. The mathematical reason these checks suffice is included in Appendix C.

The program records intermediate residues and rejects the reducible negative control `(X^65+X+1)^2`. The certificate establishes the degree-130 modulus's irreducibility. This field supports the generic protocol and general lookup compiler; the compact S3 integer compiler instead uses its stated prime-field conditions.

## 6. Public-source and attribution review

All 12 bibliography entries were checked against public publisher, author, or institutional material. They cover Goldwasser–Micali–Rackoff; Bellare–Goldreich; QuickSilver; BCC; Pedersen; statistically hiding commitments from one-way functions; LogRobin++; public-table zero-knowledge lookup; Shannon; universal hashing and authentication; and statistical-zero-knowledge complexity.

The manuscript distinguishes the GMR simulation foundation from the explicit Bellare–Goldreich extraction definition. It identifies the actual dates of the journal and proceedings publications. The comparison with QuickSilver preserves the difference between scalar-power challenges, independent coefficient challenges, and random-oracle compression. The LogRobin++ comparison retains the circuit-size term, and the public-table comparison retains the cost that must be amortized across accesses.

No unpublished internal document, private correspondence, or earlier draft is a bibliography dependency. The definitions, construction, algebraic checks, extractors, simulators, structured geometry, and supporting proofs needed for the new result appear in this manuscript.

## 7. Document and print checks

The automated audit confirms 41 consecutively numbered main equations and eight appendix equations, with one unique label on every displayed equation. It confirms all three figure assets, seven consecutively numbered tables, five appendices, 12 bibliography entries and their citations, and the requested author names.

The 29-page PDF contains every equation label, has no empty pages, and has no text spans outside the page boundary. The final build has no overfull or underfull boxes, missing-character warnings, undefined references, or other LaTeX warnings. All PDF fonts are embedded. The visual review covers the first-page title and abstract, theorem pages, figures, tables, algorithms, appendices, and bibliography.

## 8. Original ITPOK style and affirmative presentation

The layout was measured against the supplied original ITPOK PDF. The new edition matches its US Letter, single-column format; 0.88-inch side margins; approximately 11-point Liberation Serif body; navy serif section headings; Latin Modern Math; centered title, authors, affiliation, and date; small DejaVu Sans running furniture; and horizontal-rule tables with centered captions.

The abstract begins with the affirmative IT-PoK statement. Section 1 immediately explains why recovery of a publicly valid witness, the accepted-invalid bound, and the inverse-gap extraction cost establish knowledge. The security model retains the honest input-independent setup, fresh keys and rows, message order, authorized extractor interface, and witness-independence condition for privacy. A focused review found that the revised opening and Appendix E preserve those hypotheses and introduce no stronger security claim.

The file `validation/revision_integrity.json` records exact equality of all 49 displayed equations, both reference algorithm blocks, and the complete public bibliography between versions 2.0 and 2.1. The source package includes every asset required to reproduce the print edition.

## 9. Established result

The manuscript establishes a generic public-relation information-theoretic proof of knowledge in the specified honest correlation hybrid, with perfect completeness, the explicit knowledge error, universal expected-time extraction, and perfect verifier-view simulation. Its public-table and structured geometric compilers have complete proofs and concrete resource counts. The validation artifacts reproduce the field representation, finite algebra, parameter calculations, circuit counts, and document structure.


## Version 2.2: Lean appendix and repository package

Appendix F maps the paper to the supplied preliminary Lean 4 project. The exact source inventory contains 45 theorem declarations, 11 explicit proof holes, zero custom axiom declarations, and zero missing local imports. The complete registry has 46 entries: all 45 theorems plus the simulation equivalence definition. Thirty-three theorem scripts have no identified admitted dependency in the reviewed source; nine theorem bodies are open and three compositions depend on open proofs. Source hashes and declaration locations match the registry. These are source-review results, not Lean kernel-validation results.

The candidate environment pins Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b, verified against the official Mathlib release metadata. The check runner records compilation logs when Lake is available and supports a strict admission gate. In this environment it recorded NOT_RUN.

The 49 displayed equations, existing reference algorithms, and first 12 bibliography entries are preserved from Version 2.1. Appendix F adds Tables 8–10 and two public documentation references. The source snapshot is published at [ea2e213dc5bb9d928affdb271cec6d0ea19c31dc](https://github.com/eni6ma/itpok-observation-proof/commit/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc), with the Lean project in [`ITPOK/lean4`](https://github.com/eni6ma/itpok-observation-proof/tree/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4). The CLI push and repository API verification confirmed this commit. Appendix F links directly to this immutable source, its inventory result, the build-check runner, and the recorded environment check. Figshare and Zenodo publication follows the PDF source-link update; no new publisher DOI is asserted here.

The source-link revision retains 32 pages and passes the document auditor with 49 equations, three figures, ten tables, six appendices, and 14 public references. The PDF contains eight links to the immutable GitHub source snapshot. Visual review of pages 1 and 29–32 confirms clean title, appendix, registry-table, and bibliography layout. No LaTeX warnings or off-page text spans were observed.
