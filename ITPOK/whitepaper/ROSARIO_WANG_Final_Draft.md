---
title: "Rosario–Wang Information-Theoretic Proof of Knowledge"
subtitle: "Universal extraction, perfect zero knowledge, and geometric circuit verification"
author:
  - Frank Dylan Rosario
  - Dr. Lin Wang
  - Dr. Octavia Sulea
  - Dr. Francisco Perez
  - Dr. Taher Elgamal
  - Dr. Lucas Root
affiliation: "Research Labs, ENI6MA and Rosario Cybernetics"
date: "11 December 2026"
version: "2.2 — Technical White Paper"
lang: en-US
---

# Abstract

**Rosario–Wang RW-Circuit is a designated-verifier information-theoretic proof of knowledge for public arithmetic-circuit relations, with perfect zero knowledge, in the correlated-randomness model defined in this paper.** The result follows from three constructive theorems: perfect completeness, universal knowledge extraction, and exact simulation of the verifier's full view. The construction supports polynomial-size NP verification circuits and incorporates Rosario–Wang fiber projections as explicit arithmetic constraints.

Knowledge is established by a universal extractor that emulates input-independent setup, observes the prover's actual offsets, recovers each private input as $u_j+d_j$, and validates the resulting witness against the public relation. For every classical prover, including a computationally unbounded prover, the joint probability of acceptance with an invalid extracted witness is at most $\kappa_Q=3/Q-2/Q^2$, where $Q$ is the field cardinality. Whenever the acceptance probability is $p>\kappa_Q$, fresh straight-line executions produce a valid witness with probability one in at most $1/(p-\kappa_Q)$ expected invocations. Each invocation requires polynomial extractor work.

Perfect zero knowledge is established by an explicit simulator for the designated verifier's setup, offsets, batch response, and output openings. For every valid witness independent of fresh preprocessing, the simulated and real views are identical, including adaptively chosen verifier challenges and permitted auxiliary information. The statistical distance is exactly zero. The paper specifies the correlation functionality, proves the complete protocol, implements both general table constraints and an 86-multiplication structured geometric circuit, and provides exact resource accounting and reproducible validation.

**Keywords:** information-theoretic proof of knowledge; correlated randomness; VOLE; information-theoretic authentication; perfect zero knowledge; arithmetic circuits; finite-table lookup; Rosario–Wang; ENI6MA.

# 1. Proof of knowledge: principal result and construction

**Principal result.** In the model of Sections 2–3, RW-Circuit has perfect completeness and knowledge error $\kappa_Q=3/Q-2/Q^2$. For acceptance probability $p>\kappa_Q$, its universal extractor outputs a valid witness with probability one and uses at most $1/(p-\kappa_Q)$ expected fresh invocations. For valid witnesses and the prescribed independent preprocessing experiment, an explicit simulator reproduces the complete designated-verifier view with statistical distance zero. Theorems 6.1, 7.1, 8.1, and 9.1 prove these statements; Theorem 12.1 combines them.

The affirmative proof-of-knowledge argument is extraction. A claimant that convinces the verifier above the knowledge error enables one universal algorithm to recover a witness satisfying the public relation. RW-Circuit meets this requirement for arbitrary classical claimants, including computationally unbounded ones. The extractor's permission to emulate the correlation functionality, its black-box interaction with the claimant, and its public validation procedure are all specified. Its successful output is a witness for the same circuit instance that the verifier checked.

The extraction reasoning has three steps. First, every actual offset vector determines a private-input vector through addition of the setup masks. Second, the verifier's algebraic checks bound the probability of accepting an invalid extracted vector. Third, the extractor evaluates the public relation on every recovered candidate and repeats until validation succeeds. The accepted-invalid bound leaves a success probability of at least $p-\kappa_Q$ per fresh invocation. The geometric waiting-time calculation gives the stated inverse-gap expectation. Together with completeness, this is the knowledge property expressed by the Bellare–Goldreich framework [2].

The zero-knowledge reasoning is constructive as well. The verifier's original setup keys have a uniform marginal distribution. Honest offsets are uniform conditional on those keys. A dedicated blinding correlation makes the final batch response uniform on a verifier-computable affine line, and valid zero-output openings equal the corresponding derived keys. The simulator therefore generates the same complete view using the public instance and verifier-side setup. This supplies the simulation property grounded in Goldwasser–Micali–Rackoff [1]. Knowledge extraction and verifier privacy are proved as separate properties of one protocol.

The operational construction begins with an honest offline initializer. It distributes field correlations independent of the public instance and witness. The prover fixes authenticated private inputs and multiplication outputs before receiving the verifier's random challenge. Linear wires are derived locally, multiplication residuals are combined by independent challenge coefficients, and one blinded algebraic test checks the batch. All required zero-output masks are delivered in the same final response. The verifier releases one aggregate decision and consumes that proof's key and rows.

Rosario–Wang geometry is integrated through the relation being proved. A public fiber map is represented either by exact domain and interpolation polynomials or by the compact arithmetic equations of the structured three-frame schedule. Both compilers preserve the intended rank-to-label relation. Their multiplication gates enter the same authenticated batch, and their required equalities enter the same output check. An application places its authorization predicate in the public circuit; extraction then supplies a witness satisfying that predicate.

The construction follows the field-authentication and multiplication-check tradition exemplified by QuickSilver [3]. Its specified variant uses independent coefficient challenges, a fresh global key per proof, one final decision, and explicit output checks. Section 11 counts every challenge element, output opening, correlation row, and unit of setup entropy. Appendix A retains the registered-secret geometry and recovery results. Appendix E defines the reusable circuit-knowledge interface and maps each requirement directly to its realizing theorem. Appendix F supplies the Lean 4 source registry and validation interface, with the published companion in [`ITPOK/lean4`, source snapshot `ea2e213`](https://github.com/eni6ma/itpok-observation-proof/tree/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4).

# 2. Definitions and security model

## 2.1 Goldwasser–Micali–Rackoff and full-view simulation

Goldwasser, Micali, and Rackoff supply the interactive-proof and simulation foundations [1]. In modern notation, completeness concerns true statements, and language soundness concerns every cheating prover on false statements:

$$
\begin{aligned}
x\in\mathcal L&\Longrightarrow\Pr[\langle P,V\rangle(x)=1]\ge1-\epsilon_c,\\
x\notin\mathcal L&\Longrightarrow\sup_{P^*}\Pr[\langle P^*,V\rangle(x)=1]\le\epsilon_s.
\end{aligned}
\tag{1}
$$

Zero knowledge requires simulation of the verifier's view, including its coins and auxiliary input. Perfect simulation means equality in distribution; statistical simulation permits negligible total-variation distance:

$$
\operatorname{View}_{V^*}(x,w,a)\overset d=S_{V^*}(x,a),
\qquad
\Delta_{\mathrm{TV}}(\operatorname{View}_{V^*},S_{V^*})=0
\quad\text{in the perfect case.}
\tag{2}
$$

The historical definition quantifies over efficient interactive verifiers. This paper proves exact full-view simulation, including the verifier's private setup state. The same distributional identity applies to arbitrary finite classical verifier behavior, with polynomial additional simulator work relative to that execution.

## 2.2 Universal extraction

Bellare and Goldreich formulate knowledge using a universal probabilistic oracle extractor and an acceptance gap above a knowledge error [2]. We use the corresponding quantitative obligation in a declared ideal-functionality hybrid:

$$
p(X)>\kappa(X)
\Longrightarrow
E^{P^*,\mathcal F}(X)\in R(X),
\qquad
\mathbb E[T_E]\le\frac{\operatorname{poly}(|X|,\lambda)}{p(X)-\kappa(X)}.
\tag{3}
$$

The extractor's access consists of honest emulation of input-independent correlated setup, black-box execution of the claimant, and observation of its actual messages. The extractor recovers input values through that setup and tests their validity against the public relation. The claimant's auxiliary input and internal state remain private.

Oracle accounting measures the extractor's own work and its invocations. Each modeled invocation returns a finite response or abort; the claimant's internal computation is charged as oracle work. Each execution is straight-line, and independent fresh executions supply the inverse-gap expectation in Equation (3).

## 2.3 Public relation and circuit representation

Let $\mathbb F=\mathbb F_Q$ be a finite field with $Q>3$ elements. The public input $X$ includes the field representation, an acyclic arithmetic circuit $\mathcal C$, public values $x$, canonical encodings, and any public lookup tables. The circuit has $n$ private input wires, $g$ multiplication gates, and $h\ge1$ designated output constraints. Linear gates may add public constants and public linear combinations. Define

$$
R_{\mathcal C}(x,w)=1
\quad\Longleftrightarrow\quad
w\in\mathbb F^n\ \text{and}\ \mathcal C(x,w)=0^h.
\tag{4}
$$

All intended domain, Booleanity, range, and format requirements are included in $\mathcal C$. The witness consists of the private input values; multiplication-output values used during the proof are an auxiliary claimed circuit trace. A dishonest trace need not be the actual evaluation of the extracted inputs, and the soundness proof explicitly accounts for that possibility.

The circuit and public data are fixed before offsets are submitted. All costs are measured in the explicitly represented circuit and field bit length, including explicit tables. The application's authorization and input-binding conditions form part of its public relation. The resulting theorem establishes knowledge of a witness satisfying those specified conditions.

## 2.4 Definition of the hybrid IT-PoK

**Definition 2.1 — Correlation-hybrid information-theoretic circuit proof of knowledge.** A protocol for Equation (4) has perfect completeness and knowledge error $\kappa_Q$ if every valid honest witness is accepted and one universal extractor satisfies Equation (3) for every classical claimant, including an unbounded one, under the setup and execution interfaces of Section 3.

**Definition 2.2 — Perfect verifier-view zero knowledge.** For every fixed satisfying $(X,w)$ and allowed auxiliary baseline, with fresh setup independent of those values, the complete view of each permitted verifier is exactly simulatable without $w$. For efficient verifiers the simulator is expected polynomial time; for arbitrary finite classical verifier computations, the same distributional equality holds with polynomial additional work relative to their execution and represented interaction.

These public-relation definitions specialize knowledge extraction and full-view simulation to an explicit correlation hybrid. The two properties are established separately and combined in Theorem 12.1. For random witnesses, the privacy statement is conditional on the public input and auxiliary baseline.

**Execution model.** The experiments use classical messages, one statically malicious online party, and an honest initializer with private authenticated share delivery. The public instance and preceding auxiliary state are independent of fresh setup. For privacy, a valid witness and its auxiliary baseline are fixed independently of that setup; the baseline may already correlate with the witness. Verifiers may choose messages adaptively within the protocol. Each proof consumes a fresh independent global key, direct rows, and one dedicated blinding row. The ordering and independent-copy interfaces are defined in Section 3.3.

# 3. Input-independent correlation functionality

## 3.1 Capacity and sampling

The ideal functionality $\mathcal F_{\mathrm{corr}}$ receives a public field description, party identifiers, a fresh proof identifier, and a capacity. A public circuit-size bound can determine this capacity before the actual statement or witness is supplied. The distribution does not depend on either value. The initializer need not receive $x$, $w$, an enrollment record, a fiber answer, or any circuit wire value.

Allocate one direct correlation for each private input and multiplication-output wire, and one additional correlation for batch blinding. Thus

$$
d=n+g,\qquad r=d+1=n+g+1.
\tag{5}
$$

Here $d$ denotes a count; an indexed $d_j$ below is an offset. Sample one global key for this proof and independent pairs for all $r$ rows:

$$
\Delta\leftarrow U(\mathbb F),\qquad
(u_j,\mu_j)\leftarrow U(\mathbb F^2),\qquad
k_j=\mu_j+u_j\Delta.
\tag{6}
$$

Deliver $(u_j,\mu_j)_{j=1}^r$ privately to the prover and $(\Delta,(k_j)_{j=1}^r)$ privately to the designated verifier. Row $*$ is reserved for blinding and never used as a wire. Authenticated row identifiers and the circuit's canonical assignment of rows to wires are part of the ideal delivery interface. Parties cannot silently use different circuits or different row mappings.

The verifier's marginal setup distribution is especially simple: $\Delta$ and all $k_j$ are mutually independent and uniform. Conditional on those values, each $u_j$ remains uniform and $\mu_j=k_j-u_j\Delta$. The prover's tuple vector is jointly independent of $\Delta$. Both facts follow immediately by counting the unique compatible value of $\mu_j$ for every fixed $u_j,k_j,\Delta$.

## 3.2 Information and corruption boundaries

**Table 1. Information available in the declared experiments.**

| Role | Receives at setup | Receives online | Witness access |
|:--|:--|:--|:--|
| Initializer | Field, identities, capacity | No online role required | None required |
| Honest prover | $(u_j,\mu_j)$ | Public circuit and challenge | Holds its own witness |
| Designated verifier | $\Delta,k_j$ | Offsets, batch response, zero-output openings | None delivered |
| Knowledge extractor | Emulates all setup randomness | Actual claimant messages | Recovers inputs as $u_j+d_j$ |
| Privacy simulator | Generates or receives original verifier-side setup | Runs the verifier on simulated messages | None |

Equation (6) supplies the extractor with an input-independent setup distribution it can emulate directly. The privacy simulator samples the verifier's actual marginal setup. These are separate ideal experiments with the interfaces in Table 1; the real parties receive their specified shares.

The honest initializer maintains the private share boundary during delivery and completes its offline role before online verification. The prover receives the masking pairs, and the verifier receives the complementary authentication keys. An erased-state realization retires the initializer's copies after authenticated delivery. This share separation is the structural resource of the model.

![Generic correlated setup and proof interfaces](figures/figure_05_generic_correlations.png)

**Figure 1.** The change from witness-dependent registered targets to input-independent correlations. The generic initializer receives a capacity rather than an enrolled witness. In separate ideal experiments, extraction uses actual offsets and known setup masks, while simulation uses the original verifier-side setup. The two online parties need no plaintext-witness checker.

## 3.3 Freshness, ordering, and repeated executions

Use a fresh independent $\Delta$ and fresh rows for every proof. All direct-wire offsets are fixed before the batch challenge. The prover submits both batch values and every required output opening before any acceptance-dependent feedback. The verifier returns one aggregate decision. No intermediate pass/fail predicate is released while the claimant can still change a checked message.

These rules preserve the key-independence premise of the soundness proof. A proof has exactly one final response and one verdict; its dedicated blinding row serves that response alone. All proof keys and rows are fresh in the next execution.

For expected extraction, independent copies preserve the same public statement and initial claimant strategy while refreshing setup, honest challenges, and prescribed claimant coins. A formal copy uses the same public context and canonical local label with distinct hidden ideal records. Thus every invocation has the same acceptance probability $p$ and independent fresh randomness. A stock of $B$ instances gives the finite-trial guarantee in Equation (26) with $t=B$.

Privacy uses the witness-independent preprocessing experiment of Definition 2.2. Public descriptors and rejection rules are witness-independent conditional on the permitted baseline. Setup can be generated offline and consumed when the fixed public relation and externally supplied valid witness are available.

# 4. Authenticated wires and public circuit constraints

## 4.1 Direct-wire commitments

For a direct wire with value $v_j$, the prover sends its masked offset, and the verifier updates its key:

$$
d_j=v_j-u_j,\qquad
K_j=k_j+d_j\Delta=\mu_j+v_j\Delta.
\tag{7}
$$

Write $[v_j]=(v_j,\mu_j\mid K_j,\Delta)$ for this distributed authentication state. It is a designated-verifier commitment in the correlation hybrid. For an arbitrary claimant's offset, define the extracted assigned value to be $v_j=u_j+d_j$. Equation (7) then holds exactly even when the claimant followed no honest commitment algorithm.

Conditional on the verifier's original $(\Delta,k_j)$ and a fixed honest $v_j$, the offset is uniform. This is the hiding mechanism. The unknown key makes an inconsistent opening a nontrivial equation in $\Delta$, which supplies binding. Neither property uses a discrete-logarithm or one-way-function assumption.

## 4.2 Public constants and linear gates

A public constant $c$ uses the authentication state $(c,0\mid c\Delta,\Delta)$. For a public affine combination $v=c_0+\sum_j c_jv_j$, derive

$$
\mu=\sum_j c_j\mu_j,\qquad
K=c_0\Delta+\sum_j c_jK_j
=\mu+v\Delta.
\tag{8}
$$

Equation (8) preserves the distributed authentication identity using local linear operations. The normalized circuit allocates new rows to private inputs and multiplication outputs and derives affine wires from their existing authenticated inputs.

## 4.3 Representation of NP verification

Let a public Boolean circuit verify an NP relation. Enforce Booleanity for its private input bits, and implement logical gates by

$$
b(b-1)=0,\qquad
\operatorname{NOT}(b)=1-b,\qquad
\operatorname{AND}(a,b)=ab,\qquad
\operatorname{OR}(a,b)=a+b-ab.
\tag{9}
$$

These formulas work over every field when the inputs are Boolean. Require the final Boolean acceptance value to equal one by adding its difference from one to the zero-output constraints. The resulting arithmetic circuit has polynomial size. Public input bits are supplied as public constants; malformed public encodings are rejected deterministically.

**Lemma 4.1 — NP representation.** For every polynomial-time NP witness verifier, the resulting public arithmetic relation has a satisfying witness exactly when the original verifier accepts the corresponding Boolean witness.

**Proof.** The first equation in (9) restricts each private input to zero or one because a field has no zero divisors. Induction along the circuit gives the truth-table value of each gate. The final zero condition enforces acceptance. Conversely, every accepting Boolean computation supplies field values satisfying all constraints. The construction increases size polynomially. $\square$

Section 10 supplies the domain and lookup polynomials for finite-catalog conditions. Their equalities join the same public circuit and therefore receive the completeness, extraction, and simulation guarantees proved for its gates.

# 5. Complete online protocol

## 5.1 Commitment phase

The honest prover evaluates the public circuit on its witness. It assigns a direct row to each private input and each multiplication output, sends all $d=n+g$ offsets in the canonical order, and retains the corresponding masks. The verifier rejects a malformed vector, fixes the entire offset vector, updates direct keys by Equation (7), and derives all linear-wire keys by Equation (8).

The direct offsets are a single commitment phase. A claimant cannot postpone a multiplication-output offset until it has seen the random batching coefficients. The public circuit topology and the mapping of rows to gates also remain fixed. Honest commitments and a malicious claimant's arbitrary offsets both induce a complete assigned wire vector through the same deterministic interpretation.

## 5.2 Challenge and blinded batch response

For multiplication gate $i$, denote its assigned input and output values by $a_i,b_i,c_i$. Define the algebraic residual and prover-side expressions

$$
e_i=a_ib_i-c_i,\qquad
A_{0,i}=\mu_{a,i}\mu_{b,i},\qquad
A_{1,i}=a_i\mu_{b,i}+b_i\mu_{a,i}-\mu_{c,i}.
\tag{10}
$$

The verifier samples the entire coefficient vector uniformly and independently:

$$
\chi=(\chi_1,\ldots,\chi_g)\leftarrow U(\mathbb F^g).
\tag{11}
$$

The prover uses the reserved row $(u_*,\mu_*)$ to send two field elements

$$
U=\sum_{i=1}^{g}\chi_iA_{0,i}+\mu_*,
\qquad
V_{\mathrm{msg}}=\sum_{i=1}^{g}\chi_iA_{1,i}+u_*.
\tag{12}
$$

The symbol $V_{\mathrm{msg}}$ is a message, distinguished from the verifier $V$. The same response includes the mask $\tau_\ell=\mu_{z_\ell}$ for every output wire $z_\ell$ required to equal zero. For no multiplication gates, the vector in Equation (11) is empty and the sums vanish. The reserved row can still be used, although an implementation may omit that redundant check after separately specifying the special case.

## 5.3 Final verification

The verifier computes

$$
B_i=K_{a,i}K_{b,i}-K_{c,i}\Delta,
\qquad
W_{\mathrm{ver}}=\sum_{i=1}^{g}\chi_iB_i+k_*.
\tag{13}
$$

It accepts exactly when all canonical-format checks and both kinds of algebraic conditions hold:

$$
U+V_{\mathrm{msg}}\Delta=W_{\mathrm{ver}},
\qquad
K_{z_\ell}=\tau_\ell\quad\text{for every }\ell\in[h].
\tag{14}
$$

Only after receiving the complete final vector does it release a single accept/reject result. Every consumed row and the proof key are retired. The verifier may calculate intermediate quantities internally, but it sends no key-dependent diagnostic during the proof. The honest prover responds to one canonical challenge for this row set and never reuses the blinding row for a second response.

**Table 2. Online order and communication.**

| Phase | Sender | Content | Field elements |
|:--|:--|:--|--:|
| Commit | Prover | Private-input and multiplication-output offsets | $n+g$ |
| Challenge | Verifier | Independent batching coefficients | $g$ |
| Respond | Prover | $U,V_{\mathrm{msg}}$ and all zero-output masks | $2+h$ |
| Decide | Verifier | One aggregate verdict | One bit |

The public circuit, instance, field description, and authenticated transport framing are additional data. The batch response uses two field elements, the challenge uses $g$ independent field elements, and the output check uses $h$ masks. Section 11 includes all of these quantities in the communication budget.

# 6. Completeness and elementary authentication properties

## 6.1 Algebraic identity and completeness

Substituting the authenticated-wire identity $K=\mu+v\Delta$ into Equation (13) gives

$$
\begin{aligned}
B_i
&=(\mu_{a,i}+a_i\Delta)(\mu_{b,i}+b_i\Delta)
 -(\mu_{c,i}+c_i\Delta)\Delta\\
&=A_{0,i}+A_{1,i}\Delta+e_i\Delta^2.
\end{aligned}
\tag{15}
$$

**Theorem 6.1 — Perfect completeness.** Every honest valid witness for Equation (4) is accepted for every supported setup and challenge.

**Proof.** Honest evaluation gives $e_i=0$ for every multiplication. Equation (15) and $k_*=\mu_*+u_*\Delta$ imply

$$
\sum_i\chi_iB_i+k_*
=\left(\sum_i\chi_iA_{0,i}+\mu_*\right)
 +\left(\sum_i\chi_iA_{1,i}+u_*\right)\Delta.
\tag{16}
$$

This is the first test in (14). Every required output is zero, so its derived key is $K_{z_\ell}=\mu_{z_\ell}$, which proves all remaining tests. Format and row checks hold by honest execution. The conclusion includes $\Delta=0$ and zero challenge coefficients. $\square$

## 6.2 Hiding and opening consistency

For each fixed valid direct value and original verifier state,

$$
\Pr[d_j=t\mid v_j,\Delta,k_j]=Q^{-1}.
\tag{17}
$$

Indeed, the unique compatible value is $u_j=v_j-t$, and $u_j$ remains uniform conditional on $\Delta,k_j$. The other private component is then fixed as $\mu_j=k_j-u_j\Delta$. Across direct rows the conditional distributions are independent. This proves hiding of the offset phase; Section 9 proves privacy of the whole protocol rather than inferring it from commitments alone.

For an attempted opening $(v'_j,\mu'_j)$ of the assigned direct wire, acceptance requires

$$
(v'_j-v_j)\Delta=\mu_j-\mu'_j.
\tag{18}
$$

If $v'_j\ne v_j$ and the attempt is fixed from a view independent of $\Delta$, the equation has exactly one possible key value and succeeds with probability $1/Q$. This is the elementary information-theoretic binding fact. The complete proof applies it through the one-verdict ordering and analyzes the batch and output checks together.

Private correlated setup and the designated verifier's secret key establish simultaneous information-theoretic hiding and opening consistency. This is the correlation-hybrid commitment used by the complete knowledge proof.

# 7. Unconditional soundness against arbitrary provers

## 7.1 Conditioning and fixed assignments

Fix an arbitrary classical claimant and its auxiliary input. Condition on its setup pairs, prescribed random tape, and all data that determine its direct offsets. These values define every assigned wire and every residual $e_i$. The resulting claimant view remains independent of $\Delta$, because Equation (6) delivered only pairs whose joint distribution is independent of that key. The public circuit and instance are fixed independently of the secret setup, and no verifier message has disclosed a key-dependent predicate.

The honest coefficient vector is sampled after these assignments are fixed and is independent of the key. The claimant may compute its final response by any finite method after seeing this vector, including unlimited computation or selective abortion. Conditional on the vector and its own coins, its chosen messages are still independent of $\Delta$. The proof requires no claim about what the claimant stores or which honest algorithm it followed.

## 7.2 Incorrect multiplication assignments

Suppose the residual vector $e$ is nonzero. At least one coefficient multiplies a nonzero fixed field element, so the random aggregate

$$
E_\chi=\sum_{i=1}^{g}\chi_ie_i
\quad\text{satisfies}\quad
\Pr[E_\chi=0]=\frac1Q.
\tag{19}
$$

For arbitrary submitted $U,V_{\mathrm{msg}}$, the batch verification difference is the polynomial

$$
F(T)=E_\chi T^2
 +\left(\sum_i\chi_iA_{1,i}+u_*-V_{\mathrm{msg}}\right)T
 +\left(\sum_i\chi_iA_{0,i}+\mu_*-U\right).
\tag{20}
$$

The batch passes exactly when $F(\Delta)=0$. Conditional on $E_\chi\ne0$, this is a nonzero polynomial of degree two. A degree-two polynomial over a field has at most two roots: if it has a root, factor out the corresponding linear term and apply the same statement to the remaining degree-one factor. Uniform independent $\Delta$ therefore gives acceptance probability at most $2/Q$ in that case. Bounding acceptance by one when $E_\chi=0$ yields

$$
\Pr[\mathrm{Accept}\mid e\ne0]
\le\frac1Q+\left(1-\frac1Q\right)\frac2Q
=\frac3Q-\frac2{Q^2}
=:\kappa_Q.
\tag{21}
$$

The output conditions can only reduce this probability. Aborting on some challenges also cannot increase the unconditional accepted-invalid probability past the bound. The analysis preserves the dependence of a malicious response on the challenge; it uses only the absence of information about the secret key before the final response.

## 7.3 Correct multiplications but a nonzero required output

Suppose every multiplication is correct but at least one required output has assigned value $z_\ell\ne0$. Its check is

$$
\tau_\ell=K_{z_\ell}=\mu_{z_\ell}+z_\ell\Delta.
\tag{22}
$$

Given the claimant's view and final message, this nonconstant linear equation holds for at most one key. Thus acceptance in this case has probability at most $1/Q$. Even with multiple incorrect outputs, an accepted proof must pass this particular check; no union bound over the number of outputs is needed.

The two classes—some multiplication incorrect, and all multiplications correct with a nonzero output—are disjoint and cover every invalid assigned trace. Their bounds are maximized, not added. Since $\kappa_Q\ge1/Q$ for $Q\ge2$, Equation (21) bounds the combined event. A separate extra $1/Q$ output penalty would be a valid loose bound but is unnecessary for this exact ordering and predicate.

## 7.4 Public-witness soundness

Let $w_E$ be the private-input vector defined by the actual offsets. If $R_{\mathcal C}(x,w_E)=0$, either the claimed trace contains an incorrect multiplication, or the claimed multiplications are all correct and a required output is nonzero. Therefore the previous analysis proves the joint bound

$$
\boxed{\Pr[\mathrm{Accept}\ \land\ R_{\mathcal C}(x,w_E)=0]\le\kappa_Q.}
\tag{23}
$$

**Theorem 7.1 — Unconditional accepted-invalid bound.** Equation (23) holds for every classical claimant, including an unbounded claimant, in the stated honest correlation hybrid and message ordering.

**Proof.** Equations (7)–(8) assign all wire values and masks for every actual offset vector. The conditioning argument keeps the key uniform and independent of the claimant's choices. Equations (19)–(21) handle incorrect multiplications, and Equation (22) handles the remaining invalid-trace case. Averaging the conditional bounds proves (23). Malformed messages are rejected before acceptance. $\square$

For a false public statement there is no valid witness, so Equation (23) gives language soundness $\Pr[\mathrm{Accept}]\le\kappa_Q$. For acceptance probability $p>0$, conditional invalidity is bounded by $\kappa_Q/p$. The joint bound yields the positive extraction probability $p-\kappa_Q$ proved next.

# 8. Universal straight-line knowledge extraction

## 8.1 Extractor and success probability

The extractor receives the public instance, generates the honest correlation setup, and retains the masks it delivered. It executes the claimant once through the protocol without rewinding or substituting a response. For each private input it records

$$
(w_E)_j=u_j+d_j.
\tag{24}
$$

It evaluates the public relation directly on this candidate. The extractor can emulate the honest verifier for the complete execution and recognizes valid witnesses through the public circuit computation. A malformed or aborted commitment phase is discarded.

Let the claimant's honest-verifier acceptance probability be $p$. By Equation (23),

$$
\Pr[R_{\mathcal C}(x,w_E)=1]
\ge\Pr[\mathrm{Accept}\land R_{\mathcal C}(x,w_E)=1]
\ge p-\kappa_Q.
\tag{25}
$$

If a recovered witness passes public validation, the extractor outputs it, whether or not the claimant ultimately obtained acceptance. That choice cannot lower its success rate and introduces no false output. The universal extractor does not need to know $p$ or the positive gap in advance.

## 8.2 Expected runtime

For $p>\kappa_Q$, repeat independent fresh executions until a recovered witness passes Equation (4). If $Q_E$ is the number of invocations, then

$$
\Pr[Q_E>t]\le(1-p+\kappa_Q)^t,
\qquad
\boxed{\mathbb E[Q_E]\le\frac1{p-\kappa_Q}.}
\tag{26}
$$

Each invocation involves polynomially many field operations, public circuit evaluation, and oracle messages. Consequently

$$
\mathbb E[T_E]\le
\frac{\operatorname{poly}(|X|,\log Q)}{p-\kappa_Q}.
\tag{27}
$$

**Theorem 8.1 — Universal hybrid knowledge extraction.** RW-Circuit satisfies Definition 2.1 with knowledge error $\kappa_Q$. Its extractor outputs a valid witness with probability one and has the expected costs in Equations (26)–(27).

**Proof.** One fixed algorithm generates the prescribed setup, records actual offsets, and tests the public relation for every claimant. Equation (25) gives positive success probability in each independent invocation. The geometric waiting bound proves finite expectation and almost-sure termination. Public validation guarantees correctness of every output. Perfect completeness is Theorem 6.1. $\square$

Each invocation proceeds straight-line through one commitment and challenge. Independent repetition gives the inverse-gap expected bound. For a finite stock of $B$ proof instances, Equation (26) gives failure probability at most $(1-p+\kappa_Q)^B$.

Witness recovery is direct. The subsequent public validation cost is the evaluation cost of the represented circuit, including its compiled lookup constraints.

# 9. Exact simulation of the actual designated verifier

## 9.1 Setup and commitment simulation

The simulator generates the original verifier-facing setup by sampling $\Delta,k_1,\ldots,k_r$ independently and uniformly. This is exactly the marginal distribution induced by Equation (6). It delivers those values to the verifier and retains a copy. Equivalently, in a conditioned-setup formulation it is supplied that original setup state through the specified simulator interface. This is the simulator interface of Table 1.

For every fixed satisfying witness independent of fresh setup, Equation (17) and conditional independence across rows show that the entire direct-offset vector is uniform given the original verifier setup. The simulator therefore sends independent uniform offsets, derives all original updated and linear keys, and runs the verifier's actual computation on its resulting state. It has not used the witness or a satisfying trace.

If the verifier overwrites a local key copy or performs a different private check, the simulator still generates honest-prover messages from the original setup values. That is the real distribution: the honest prover's shares remain correlated with the values initially delivered, not with an adversary's later edits. Running the verifier reproduces the consequences of those edits.

## 9.2 Simulation of the batch and outputs

The verifier may choose any canonical challenge vector as a function of its setup, received offsets, auxiliary input, and coins. For the challenge it actually sends, the simulator computes $W_{\mathrm{ver}}$ from Equation (13) using the retained original setup and derived keys. It samples

$$
\widetilde V_{\mathrm{msg}}\leftarrow U(\mathbb F),
\qquad
\widetilde U=W_{\mathrm{ver}}-\widetilde V_{\mathrm{msg}}\Delta,
\qquad
\widetilde\tau_\ell=K_{z_\ell}.
\tag{28}
$$

To prove this is the real law, condition on the original verifier setup, direct offsets, a fixed valid witness, and the chosen challenge. The dedicated $u_*$ remains uniform, with $\mu_*=k_*-u_*\Delta$. Write $S_0=\sum_i\chi_iA_{0,i}$ and $S_1=\sum_i\chi_iA_{1,i}$. Honest multiplication correctness gives

$$
V_{\mathrm{msg}}=S_1+u_*,\qquad
U=S_0+k_*-u_*\Delta
=W_{\mathrm{ver}}-V_{\mathrm{msg}}\Delta.
\tag{29}
$$

Translation by $S_1$ preserves uniformity. Thus the real pair is uniform on the same affine line sampled in Equation (28). For every required honest zero output, $K_{z_\ell}=\mu_{z_\ell}$, so the simulated output opening is exact as well. The argument includes $\Delta=0$, when $U=W_{\mathrm{ver}}$ and the second response remains uniform.

## 9.3 Full-view theorem and auxiliary information

Let $A$ be the verifier's auxiliary baseline, possibly correlated with the witness but independent of the new setup tape. Public choices and rejection behavior use only the public descriptor and permitted history. A malformed challenge, changed circuit, altered row assignment, or repeated use request causes the same public rejection in real and simulated interactions.

**Theorem 9.1 — Perfect verifier-view zero knowledge.** For every fixed satisfying $(X,w)$, every allowed baseline, and every permitted finite classical verifier strategy, the real and simulated views have identical distributions:

$$
\operatorname{View}^{\mathrm{real}}_{V^*}(X,w,A)
\overset d=S^{V^*}(X,A),
\qquad\Delta_{\mathrm{TV}}=0.
\tag{30}
$$

**Proof.** The setup marginals match exactly. The conditional offset law matches by Equation (17). Given the resulting history, the verifier's next action has the same law in both experiments. Equations (28)–(29) match the conditional batch and output messages for its actual challenge. Its subsequent local calculations, altered checks, or reported verdict are functions of identically distributed state and therefore match. Public rejection cases also match. This proves the complete view identity. $\square$

For a random witness and the stipulated independent setup experiment, the information statement is

$$
I(w;\operatorname{View}_{V^*}\mid X,A)=0.
\tag{31}
$$

The conditioning identifies the information already present in the public statement and auxiliary baseline. Equation (31) proves that the interaction adds zero information about the witness beyond that baseline.

For efficient verifiers and polynomial-size interactions, the simulator has expected polynomial runtime, including exact finite-field sampling. For arbitrary finite classical verifiers, the distributional equality remains exact with polynomial additional simulator work relative to their execution.

## 9.4 Fresh executions and share separation

Fresh setup for subsequent proofs permits repeating the conditional simulation argument for externally supplied valid witnesses under Definition 2.2. At each execution, the consumed tape is independent of that witness and the applicable baseline. Conditional equality of the next-message distributions propagates exact simulation through the successive executions.

The share boundary is explicit: a verifier holds $\Delta,k_j,d_j$, while an extractor emulating setup also holds $u_j$ and recovers $v_j=u_j+d_j$. Appendix A analyzes the separate registered-profile disclosure experiment in which raw non-injective projection labels are revealed.

# 10. Applied Rosario–Wang geometric constraints

## 10.1 Exact lookup for every public finite table

Let a public table have distinct domain encodings $a_1,\ldots,a_N\in\mathbb F$ and corresponding outputs $b_1,\ldots,b_N$. Distinctness requires $N\le Q$. For a fiber map, the $a_j$ encode catalog ranks and $b_j$ encode their labels. Define the public polynomials

$$
D_A(T)=\prod_{j=1}^{N}(T-a_j),
\qquad
L_c(T)=\sum_{j=1}^{N}b_j
\prod_{k\ne j}\frac{T-a_k}{a_j-a_k}.
\tag{32}
$$

All denominators are nonzero public field elements. Add the ordinary circuit output constraints

$$
D_A(w)=0,
\qquad y-L_c(w)=0.
\tag{33}
$$

**Theorem 10.1 — Exact public-table compilation.** Equation (33) holds exactly when $(w,y)$ is a row of the specified public table.

**Proof.** A product over a field is zero only when a factor is zero, so $D_A(w)=0$ implies $w=a_j$ for some unique $j$. At that point the Lagrange basis polynomial for $j$ is one and every other basis polynomial is zero. Thus $L_c(a_j)=b_j$. The second equation forces $y=b_j$. Every table row conversely satisfies both equations. $\square$

Evaluate the domain product sequentially and the interpolation polynomial by Horner's rule. For $N\ge2$, at most $2N-2$ multiplication gates suffice before eliminating public-scalar operations; public coefficient preparation is separate. Every multiplication joins the existing batch, and both outputs join the zero checks. No extra statistical lookup error is introduced because this is an exact circuit equivalence. The circuit cost is linear in the represented table.

A fixed injection encodes the geometric labels from $\mathbb Z_{70}$ as distinct authentication-field elements. The public table defines its labels using addition modulo 70; the authentication circuit then verifies that table relation over its stated field.

## 10.2 Optional private translation

A private permutation can be included as part of the circuit witness when the application requires knowledge of that additional object. It is not needed for the hiding proof. Let $\beta_0,\ldots,\beta_{H-1}$ be distinct public label encodings and let private $p_i$ represent their permuted values. Domain constraints require every $p_i$ to lie in that label set. Pairwise distinctness can be enforced with private inverse witnesses $r_{ij}$ through

$$
(p_i-p_j)r_{ij}-1=0\quad(0\le i<j<H),
\qquad
D_{\mathrm{labels}}(p_i)=0\quad(0\le i<H).
\tag{34}
$$

These equations make the vector a permutation. For a label $z$ in the public domain, its translated value is the interpolation expression $\sum_i p_i\ell_i(z)$ using the public Lagrange basis for the labels. That expression is compiled into the same ordinary circuit. The pairwise-distinctness constraints have quadratic size in $H$.

The extractor recovers the permutation inputs from their offsets along with the credential. Their range and permutation equalities are included in the circuit and its resource count. The witness can therefore include both $W$ and $\varphi$ whenever the application relation specifies them.

## 10.3 Compact circuit for the structured S3 schedule

The exact three-frame geometry has more structure than an arbitrary table. This subsection gives an applied arithmetic compiler for that structure over a **prime field** with $Q>50{,}050$. The prime characteristic makes its bounded positional equations ordinary integer equalities.

For rank $a$, use private integers $v,s,t$ with $0\le v,t<70$, $0\le s<11$, and $d=70s+t<715$. The three labels and their carries satisfy

$$
\begin{aligned}
a&=715v+70s+t,& y_1&=v,\\
y_2&=v+s-70q_2,& y_3&=v+t-70q_3,\\
q_2,q_3&\in\{0,1\},&0\le y_2,y_3&<70.
\end{aligned}
\tag{35}
$$

To enforce $0\le x<B$ with $k=\lceil\log_2B\rceil$, introduce $k$ value bits and $k$ slack bits. Check their Booleanity with Equation (9) and require

$$
x=\sum_{i=0}^{k-1}2^ib_i,
\qquad
\sum_{i=0}^{k-1}2^i(b_i+s_i)=B-1.
\tag{36}
$$

Assume $Q>2^{k+1}$ for each range. Both sums are then smaller than the characteristic, so the field equalities are ordinary integer equalities. The existence of the nonnegative slack proves $x\le B-1$. Conversely, every integer in range has the required binary value and slack expansions. The chosen prime-field bound exceeds every range sum used here.

Apply this check to $(v,s,t,d,y_2,y_3)$ with bounds $(70,11,70,715,70,70)$. The six range checks use 84 Booleanity multiplications; the two carries add two. All remaining equations are linear. If the six explicit input values are $(a,v,s,t,y_2,y_3)$, the resulting standalone three-label relation has

$$
n=92,\qquad g=86,\qquad h=101,
\qquad r=n+g+1=179.
\tag{37}
$$

There are 84 range bits, two carry bits, and six value inputs. The 101 zero constraints comprise 86 Booleanity outputs, 12 range equalities, and three nontrivial equalities in (35); $d$ and $y_1$ are derived linearly. This is a transparent upper-bound implementation, with no gate merging or output-check optimization assumed.

**Theorem 10.2 — Structured S3 compilation.** The constraints above accept exactly the rank-label triples in the S3 schedule of Appendix A.

**Proof.** Range constraints make $v,s,t,d$ genuine bounded integers. The first equation in (35) gives $a=715v+d$ with $0\le a<50{,}050$. The two label equations and their range/carry constraints express reduction modulo 70 without field wrap. Thus the outputs are $v$, $v+s\bmod70$, and $v+t\bmod70$, with the permitted first 715 pairs $(s,t)$. Conversely, decompose any valid rank by division by 715 and then 70; its labels, carries, and binary slack expansions satisfy every constraint. $\square$

This embodiment represents all 50,050 ranks through bounded arithmetic and 86 multiplication gates. The geometry specifies the rank-to-label relation, and the IT-MAC layer proves knowledge of a satisfying assignment to that relation.

# 11. Parameters, resources, and public comparisons

## 11.1 Field-size requirement

A sufficient condition for error at most $2^{-\lambda}$ is

$$
Q\ge3\cdot2^\lambda,
\qquad
\kappa_Q=\frac3Q-\frac2{Q^2}\le2^{-\lambda}.
\tag{38}
$$

A binary extension field of size $2^{130}$ meets the 128-bit error target, with exponent greater than $128.4150375\ldots$. The leading factor of three is included in the parameter calculation: at $Q=2^{128}$ the conservative exponent is $126.4150375\ldots$.

The reference binary field is concretely represented as

$$
\mathbb F_{2^{130}}=\mathbb F_2[\alpha]/(\alpha^{130}+\alpha^3+1).
\tag{39}
$$

The supplied certificate verifies that the modulus is irreducible. Coefficient bit $j$ represents $\alpha^j$, and reduction uses $\alpha^{130}=\alpha^3+1$. The generic circuit and interpolation lookup work over this field. The integer-range S3 compiler of Section 10.3 instead requires a prime field satisfying its stated bounds and Equation (38).

![Field cardinality and soundness budget](figures/figure_06_field_budget.png)

**Figure 2.** The conservative soundness exponent from $3/Q$ for binary field cardinalities. The 128-bit target is first met at a 130-bit field cardinality. The exact bound subtracts $2/Q^2$, which improves the result. The plotted budget includes the leading factor of three.

## 11.2 Complete reference budget

For $r=n+g+1$ rows, independent setup uses $(2r+1)\log_2Q$ bits of random entropy: two field values per row and one key. The prover receives $2r$ field elements, while the verifier receives $r+1$. The keys are correlated values, so their joint delivered entropy is not the sum of both payload lengths. The online totals are

$$
\begin{aligned}
C_{P\to V}&=(n+g+2+h)\log_2Q,\\
C_{V\to P}&=g\log_2Q,\\
C_{\mathrm{online}}&=(n+2g+2+h)\log_2Q
\quad\text{plus framing and one verdict bit}.
\end{aligned}
\tag{40}
$$

These are entropy-sized field encodings; a prime-field binary transport rounds to integral bit lengths and rejects noncanonical symbols. Exact random sampling may use rejection, so entropy is not necessarily the number of source bits consumed by a particular implementation. Public circuit and table preparation, private setup delivery, and offline computation are separate costs.

For the standalone structured S3 compiler, Equation (37) yields 281 prover-to-verifier and 86 verifier-to-prover field elements, with 179 correlation rows and 359 field units of setup entropy. This budget includes all input commitments, zero-output checks, challenge elements, and the batch blinder.

## 11.3 Comparison with named prior constructions

QuickSilver provides the principal algebraic precedent [3]. Its published scalar-power challenge protocol and extended correlation functionality have a gate-dependent soundness expression. Replacing its powers by independent coefficients is a distinct variant; compressing them with a random-oracle seed changes the security model. RW-Circuit uses the full independent vector and the soundness analysis of Section 7.

LogRobin++ gives a logarithmic disjunction overhead in a VOLE hybrid [7]. With $B$ branches, its stated communication includes the circuit-size term:

$$
(n_{\mathrm{in}}+n_\times)\log_2|\mathbb F|
+O\!\left(\max\{\log_2|\mathbb F|,\lambda\}\log B\right).
\tag{41}
$$

The expression separates circuit communication from logarithmic branch overhead. A disjunction is also expressible as a public relation for RW-Circuit, with costs determined by its represented arithmetic circuit.

The public-table method described by Hao and coauthors counts $T+2A$ multiplication gates for $A$ accesses to a public table of size $T$ [8]. Its constant amortized access interpretation includes setup and cleanup and assumes sufficient accesses to amortize the table term. RW-Circuit's general table compiler has a linear table cost; its structured S3 compiler exploits the schedule's bounded arithmetic representation.

**Table 3. Comparisons that preserve the model and cost categories.**

| Construction | Proven or cited scope | Cost boundary |
|:--|:--|:--|
| RW-Circuit reference batch | Public arithmetic relation; explicit $\kappa_Q$ | $g$ independent challenge elements are counted |
| QuickSilver [3] | Its specified correlation model and protocol variants | Challenge and field-extension choices affect its theorem |
| LogRobin++ [7] | Hidden accepting branch and witness | Logarithmic branching overhead accompanies circuit cost |
| Public ROM lookup [8] | Batched public-table access | Table-size term remains before amortization |
| Structured S3 compiler | Equation (35) over a sufficiently large prime field | 86 multiplication gates plus 101 explicit zero constraints |

The comparison identifies each construction's relation, trust resource, and counted communication. For RW-Circuit, the independent challenge vector, explicit zero constraints, and exact compiler costs determine the complete reference budget.

# 12. Consolidated theorem and interpretation

**Theorem 12.1 — Generic correlation-hybrid IT-PoK.** Assume the honest input-independent functionality in Section 3, fresh independent proof keys and rows, a fixed canonical public circuit, the complete ordering in Section 5, and the fixed-valid-witness condition for privacy. RW-Circuit has perfect completeness, unconditional language and knowledge soundness with $\kappa_Q=3/Q-2/Q^2$, universal extraction with expected cost (27), and perfect verifier-view zero knowledge. Polynomial-size NP verification circuits and the explicit lookup compilers are supported.

**Proof.** Apply Lemma 4.1 when a Boolean NP relation is being represented. Theorem 6.1 proves completeness. Theorem 7.1 proves accepted-invalid and false-statement soundness. Theorem 8.1 proves extraction for every sufficiently successful claimant. Theorem 9.1 proves full-view simulation. Theorems 10.1–10.2 establish the claimed lookup relations without an additional unproved subprotocol. $\square$

The theorem establishes a designated-verifier proof: verification is performed by the party holding the secret global key and complementary row keys. The honest correlation functionality supplies the independent resource, and the public circuit supplies the precise witness relation.

Completeness, universal extraction, and exact simulation establish the affirmative IT-PoK result. Geometric projection and application-specific authorization conditions are encoded in the public relation and receive that result through the stated compilers. Appendix E collects the primitive interface and the corresponding proof obligations.

# Appendix A. Registered-secret geometry and its retained results

## A.1 Private targets and masking

For comparison, the registered-secret architecture fixes an immutable witness $K_x$, computes a response map $Y_G(K_x)$, gives a fresh uniform mask $M$ to the claimant, and gives $T=Y_G(K_x)+M$ to the online verifier. Its honest response is $Z=T$. The online verifier holds no plaintext witness, although the trusted provisioner needs the enrollment to compute the target.

For any finite abelian group and fixed unmasked value, translation preserves uniformity:

$$
\Pr[Y+M=t]=|\mathcal G|^{-1},
\qquad
\Pr[T=t,Z=z]=|\mathcal G|^{-1}\mathbf1\{z=t\}.
\tag{A.1}
$$

This is the elementary perfect-secrecy mechanism associated with Shannon's framework [9]. A simulator samples one target and reuses it as the honest response. A recovery algorithm holding $M$ can unmask an accepted response. The two facts are compatible because the privacy target and the authorized recovery algorithm have different information.

The private registered relation is equality to $K_x$. An extractor that does not know $K_x$ cannot generate witness-dependent targets by itself. Its accepted-response experiment therefore needs the actual mask and an honest verdict from the trusted resource. This was the explicit RW-RSK definition. RW-Circuit instead emulates setup without $K_x$ and validates its recovered witness through the public relation.

## A.2 Balanced randomized recovery

Assume $L\ge1$ and $N\ge2$. Partition $N=Hb$ catalog ranks uniformly into $H$ labeled fibers of size $b$. For distinct fixed ranks, exactly $b-1$ of the other $N-1$ positions share the first rank's fiber, so the collision probability is $\rho=(b-1)/(N-1)$. With $r$ independent projections, pairwise signature collision is $\rho^r$. For $N=1$, the only credential is already determined and extraction is immediate without a trial.

For an arbitrary registered-secret claimant accepting with probability $p>\rho^r$, a fixed wrong positional candidate is removed by an accepted noncolliding response with probability at least $p-\rho^r$. Maintain a candidate set at each of $L$ positions and intersect it with every recovered accepted fiber. The true candidate remains. There are initially $m=L(N-1)$ wrong candidates.

Set $F(0)=0$ and $F(s)=1+\ln s$ for $s\ge1$. For $0\le s'\le s$, $s>0$, the inequality $F(s)-F(s')\ge(s-s')/s$ and linearity of expectation give drift at least $p-\rho^r$ before termination. Stopping after finitely many trials and taking the monotone limit proves

$$
\mathbb E[Q_E]\le\frac{1+\ln(L(N-1))}{p-\rho^r},
\qquad \rho=\frac{b-1}{N-1}.
\tag{A.2}
$$

This recovery theorem uses the registered relation and its mask-and-verdict interface. Independent copies and an explicit polynomial catalog representation give its stated expected complexity. Section 8 supplies the direct public-relation extractor for RW-Circuit.

## A.3 Three separating balanced frames

For $b\le H^2$, choose $b$ distinct pairs $(s,t)\in\mathbb Z_H^2$ and identify the catalog with all $(v,(s,t))$, $v\in\mathbb Z_H$. Define

$$
c_1=v,\qquad c_2=v+s\pmod H,\qquad c_3=v+t\pmod H.
\tag{A.3}
$$

For each fixed pair, varying $v$ visits every label once; hence each fiber has exactly $b$ ranks. The signature is injective because it recovers $v=c_1$, $s=c_2-c_1$, and $t=c_3-c_1$. At $H=70,b=715$, the first 715 lexicographic pairs give the exact schedule compiled in Section 10.3. Two labels cannot encode 50,050 distinct ranks because $70^2<50{,}050$; three suffice.

An accepted full signature and its mask recover the credential immediately, giving registered-model knowledge error zero and expected waiting time $1/p$. This is an injective encoding protected by a one-time pad. Direct enumerative padding has the same exact-recovery property; universal-hash authentication supplies another established comparison class [10,11].

## A.4 Local ambiguity and its limits

With only one balanced frame per position, disclosure of the raw fiber labels leaves $b^L$ geometrically consistent credentials. The same count holds for translated labels when the observer knows the translation. If $W$ is uniform on the product catalog and the public maps are fixed independently, then

$$
\operatorname{Ent}(W)=L\log_2N,
\qquad
\operatorname{Ent}(W\mid\text{one frame's raw labels})=L\log_2b.
\tag{A.4}
$$

**Table 4. Registered-profile results at $N=50{,}050,H=70,L=64$.**

| Profile | Registered extraction threshold | Complete event-mask disclosure |
|:--|:--|:--|
| R1 | $714/50049\approx0.0142660$ | $715^{64}$ candidates; 606.835164 uniform-prior bits remain |
| R21 | $(714/50049)^{21}=2^{-128.756741\ldots}$ | No R1 ambiguity guarantee; almost certainly separating |
| S3 | Zero | The full credential is determined |

Table 4 uses raw labels or a translation known to the observer, with an independent uniform credential prior. The full credential entropy is $999.109277$ bits. Each additional disclosed R1 event intersects the surviving fibers. These are the registered-profile disclosure quantities; the generic commitment's share structure is specified in Section 9.4.

![Registered-profile local disclosure comparison](figures/figure_03_single_event_disclosure.png)

**Figure 3.** Registered-secret disclosure under the independent uniform prior. One R1 event leaves $606.835164$ bits of conditional uncertainty; the complete separating S3 event determines the credential. The labels are raw or translated by a known permutation.

# Appendix B. Reference algorithms and exact execution interface

## B.1 Honest setup, prover, and verifier

```text
SETUP(field F, direct_rows d, fresh_proof_id):
    choose Delta uniformly in F
    for j in the d direct rows and the reserved blind row *:
        choose u[j], mu[j] independently uniformly in F
        k[j] := mu[j] + u[j]*Delta
    deliver (u,mu) privately to P
    deliver (Delta,k) privately to V

PROVE(public C,x; private witness w; prover setup):
    evaluate C on x,w and assign every wire
    send offset[j] := value[j]-u[j] for every direct row
    receive one canonical challenge vector chi of length g
    compute A0[i],A1[i] for every multiplication gate
    U := sum chi[i]*A0[i] + mu[*]
    Vmsg := sum chi[i]*A1[i] + u[*]
    send (U,Vmsg,mask of every required zero output) together
    consume this proof's setup; answer no second challenge

VERIFY(public C,x; verifier setup):
    receive and freeze the canonical direct-offset vector
    derive all direct and linear keys
    choose and send g independent uniform challenge coefficients
    receive the complete final response before sending any verdict
    check U+Vmsg*Delta = sum chi[i]*B[i]+k[*]
    check every required zero-output key equals its supplied mask
    consume the setup and return one aggregate decision
```

An abort is a public state transition. Canonical field encodings reject out-of-range integers rather than reducing arbitrary byte strings after parsing. Honest parties reject an altered circuit descriptor or row map. Message authentication and private setup delivery are properties of the ideal interface and need separate realization in software or hardware.

## B.2 Universal extractor and simulator

```text
EXTRACT(public C,x; claimant oracle P*):
    repeat with a fresh copy of the same public experiment:
        emulate SETUP and retain its private masks
        run P* straight-line and read its actual direct offsets
        if a complete canonical offset vector is available:
            wE := u[input_rows] + offset[input_rows]
            evaluate the PUBLIC relation R_C(x,wE)
            if valid: return wE
        otherwise discard this invocation

SIMULATE(public C,x,auxiliary_input; verifier V*):
    sample original Delta and every original k[j] uniformly
    start V* with those legitimate verifier-side setup values
    sample and send independent uniform direct offsets
    derive original updated keys using the public circuit
    obtain V*'s actual canonical challenge, or simulate public rejection
    compute Wver from the original setup keys and that challenge
    sample Vmsg uniformly; set U := Wver-Vmsg*Delta
    send U,Vmsg and original derived zero-output keys
    execute V*'s own remaining computation and output its complete view
```

The simulator's retained originals are essential when the verifier changes its private local state. It never reads a witness and does not infer a key from black-box behavior. The extractor does not accept an unvalidated candidate merely because the verifier accepted; it tests the public relation before returning.

# Appendix C. Algebraic validation, field certificate, and example

## C.1 Exact finite checks

**Table 5. Completed reproducible mathematical checks.**

| Check | Exact coverage | Result |
|:--|:--|:--|
| Correlation and offset identity | All 2,401 assignments in $\mathbb F_7^4$ | Equation (7) holds |
| Conditional offset law | 343 fixed key/witness settings, seven masks each | Every offset occurs once |
| Multiplication expansion | All 823,543 assignments in $\mathbb F_7^7$ | Equation (15) holds |
| Valid-gate specialization | All 117,649 valid-gate assignments above | Quadratic residual vanishes |
| Blinded response simulation | 2,401 aggregate/key settings; 16,807 outcomes | Identical uniform affine-line laws |
| Degree-two root bound | All 342 nonzero polynomials of degree at most two over $\mathbb F_7$ | At most two roots |
| Random batch cancellation | Every nonzero error vector and challenge in dimensions one through three | Cancellation probability exactly $1/7$ |
| S3 geometry | All 50,050 ranks | Balance, distinct signatures, and inverse verified |
| Structured S3 compiler | All 50,050 rank witnesses and slack encodings | All 101 constraints and resource counts verified |
| Explicit table compiler | Every three-output table on three fixed distinct $\mathbb F_7$ labels | Domain and interpolation membership equivalent |

The scripts use exact finite arithmetic. They reproduce the concrete identities, parameter values, and compiler counts. Theorems 7.1–9.1 establish the universal prover and verifier statements symbolically.

## C.2 Binary-field certificate

For $f(T)=T^{130}+T^3+1$, the supplied standard-library certificate verifies

$$
T^{2^{130}}\equiv T\pmod f,
\qquad
\gcd(f,T^{2^{65}}-T)
=\gcd(f,T^{2^{26}}-T)
=\gcd(f,T^{2^{10}}-T)=1.
\tag{C.1}
$$

These are Rabin's irreducibility conditions for degree 130, whose distinct prime divisors are 2, 5, and 13. To see why they suffice, factor a polynomial over $\mathbb F_2$ into irreducibles. The roots of each irreducible of degree $d$ lie in $\mathbb F_{2^d}$ and are fixed by the $130$th Frobenius power exactly when $d$ divides 130. The first congruence restricts possible factor degrees accordingly and excludes repeated factors. Every proper divisor of 130 divides at least one of $130/2$, $130/5$, or $130/13$; the gcd tests exclude each such factor. Only one degree-130 factor remains.

The program also rejects the reducible degree-130 negative control $(T^{65}+T+1)^2$. It records the intermediate remainders, gcd values, final Frobenius residue, and source checksum. This validates the stated field representation without a large-prime assumption. The prime-field requirement of the structured integer compiler remains separate.

## C.3 One valid numerical execution

For illustration only, take $\mathbb F_7$, relation $ab=x$, public $x=6$, and witness $(a,b)=(2,3)$. The claimed multiplication output is $c=6$. Choose $\Delta=3$, direct masks $(u_a,u_b,u_c)=(1,4,2)$ and tags $(\mu_a,\mu_b,\mu_c)=(2,5,1)$. The original keys are $(5,3,0)$; offsets are $(1,6,4)$; updated keys are $(1,0,5)$. The blind pair $(u_*,\mu_*)=(4,2)$ gives $k_*=0$.

With challenge $\chi=5$, the calculation is

$$
A_0=3,\quad A_1=1,\quad B=6,
\quad U=3,\quad V_{\mathrm{msg}}=2,\quad W_{\mathrm{ver}}=2,
\quad 3+2\cdot3=2\pmod7.
\tag{C.2}
$$

The output constraint is $z=c-6=0$, whose derived key and opening mask both equal one. The simulator can sample $V_{\mathrm{msg}}=2$ and derive $U=2-2\cdot3=3\pmod7$, reproducing that possible response without a witness. Section 11 gives the security parameter selection.

## C.4 Validation scope

The package includes executable source, numerical results, figure assets, an equation/reference audit, and the editable print source. Public references were checked against author, institutional, or publisher material. The rendered document was checked for clipping, missing equations, broken numbering, and table legibility. The validation report records the exact completed checks.

# Appendix D. Corrected alternative route and architecture comparison

## D.1 Plain-model computational route

A public-relation argument can instead use computationally binding, perfectly or statistically hiding commitments. BCC gives a classical generic commitment-based framework [4]; statistically hiding commitments and statistical zero-knowledge arguments for NP can be constructed from one-way functions [6]. These are computational soundness results, not unconditional extraction against unbounded provers.

For Pedersen-style commitments over a prime-order group, use validated public generators and the required discrete-logarithm binding assumption [5]:

$$
C_i=g^{w_i}h^{r_i},\qquad r_i\leftarrow U(\mathbb Z_q).
\tag{D.1}
$$

Uniform blinding gives perfect hiding. Two distinct value openings satisfy a discrete-logarithm relation:

$$
g^wh^r=g^{w'}h^{r'},\quad w\ne w'
\Longrightarrow
\log_g h=(w-w')(r'-r)^{-1}\pmod q.
\tag{D.2}
$$

The generator-generation and validation model must ensure binding against the claimant. Addition is free only for a derived commitment with compatible randomness. Independently chosen $r_a,r_b,r_c$ do not make $C_c=C_aC_b$ automatic merely because $c=a+b$.

A complete commitment-based argument supplies its multiplication proof, extraction reduction, and malicious-verifier simulator as part of the selected protocol. The references provide the computational route's construction framework [4,6]. RW-Circuit realizes the corresponding circuit-knowledge task with unconditional algebraic checks and exact simulation in the correlation hybrid.

The statistical-zero-knowledge complexity framework [12] classifies ordinary interactive proofs. The present comparison identifies the independent resources explicitly: computational binding for the argument route and honest correlated randomness for RW-Circuit.

## D.2 Corrected comparison

**Table 6. The prior registered architecture, the applied generic reconstruction, and the computational alternative.**

| Dimension | Registered RW-PCS | RW-Circuit in this paper | Computational route |
|:--|:--|:--|:--|
| Online verifier holds witness | No | No | No witness required |
| Trusted resource holds enrolled witness | Yes, for witness-dependent targets | No witness input; random correlations only | No correlation dealer in an appropriately specified plain-model construction |
| Relation | Private registered equality | Public arithmetic relation; NP after arithmetization | Public NP relation |
| Binding source | Honest enrolled target and equality check | Hidden uniform $\Delta$ and algebraic checks | Computational binding |
| Extractor | Mask plus actual response and honest verdict | Emulated input-independent setup and actual offsets | Construction-specific computational extractor |
| Soundness | Unconditional in its specialized resource | $3/Q-2/Q^2$ in the specified hybrid | Against computationally bounded provers |
| Verifier privacy | Exact for the tag-only online verifier | Exact full-view simulation under Section 9 | Requires the complete protocol's simulator theorem |
| Public verification | No | No | Possible for interactive arguments; transferability is a separate property |
| Geometric lookup | Direct response map | Exact public table or structured S3 circuit | Must be compiled into the chosen argument |

# Appendix E. Circuit-knowledge primitive and formal realization

## E.1 Primitive interface

The Rosario–Wang circuit-knowledge primitive takes a public arithmetic-circuit instance from both parties and a private satisfying witness from the prover. An offline correlation functionality supplies the private setup shares. The online prover commits its wire values, answers the designated verifier's challenge, and submits the authenticated output checks. The verifier returns one aggregate decision.

The public interface consists of the field representation, circuit and public inputs, correlation capacity, canonical row assignment, proof identifier, and message formats. The private prover interface consists of the witness and masking pairs. The private verifier interface consists of the global key and complementary row keys. Equations (5)–(14) specify every algebraic value consumed or communicated by these interfaces.

The formal realization has three associated algorithms. The honest prover supplies completeness; the universal extractor recovers a publicly valid witness from every sufficiently successful claimant; and the simulator reproduces the complete permitted verifier view using the public instance and verifier-side setup. These algorithms define a reusable proof-of-knowledge construction in the stated standalone correlation model. Fresh independent executions have the extraction and simulation behavior established in Sections 8–9.

## E.2 Geometric relations within the primitive

Rosario–Wang geometric projection is a relation component. The table compiler accepts exactly the domain-output pairs of each public fiber map, while the structured compiler accepts exactly the balanced S3 rank-label triples. Both are expressed as ordinary arithmetic constraints and authenticated through the same wire representation. The resulting witness contains the private values required to satisfy the geometric relation and the application's other circuit conditions.

**Proposition E.1 — Exact arithmetic realization of public lookup.** Every explicitly represented finite lookup gate has an arithmetic replacement that preserves its valid input-output pairs with polynomial overhead.

**Proof.** Theorem 10.1 proves equivalence of a table predicate and its domain/interpolation constraints. Substitute those constraints for each lookup gate while retaining shared wire identities. Public coefficient preparation and circuit size are polynomial in the total explicit table representation. Projection onto the original witness wires preserves exactly the same solutions. $\square$

The S3 compiler uses additional structure to represent the complete 50,050-rank schedule with 86 multiplication gates. Its 92 private inputs, 101 zero constraints, and 179 correlation rows are fully counted. The compiled witness supplies the rank, bounded coordinate decomposition, labels, binary range/slack values, and carries. Extraction recovers these actual private input values, and public circuit evaluation validates their joint consistency.

## E.3 Requirement-to-theorem map

**Table 7. Formal requirements and their realizing results.**

| Primitive requirement | Established result |
|:--|:--|
| Honest acceptance | Theorem 6.1: perfect completeness |
| Soundness for false public statements | Theorem 7.1: acceptance probability at most $\kappa_Q$ |
| Knowledge against arbitrary classical claimants | Theorem 8.1: one universal black-box extractor |
| Quantitative extraction | Expected invocations at most $1/(p-\kappa_Q)$ for $p>\kappa_Q$ |
| Correct extracted witness | Public validation of $R_{\mathcal C}(x,w_E)=1$ before every output |
| Complete verifier-view privacy | Theorem 9.1: exact simulation, statistical distance zero |
| Input-independent preprocessing | Section 3: honest field correlations sampled from public capacity |
| General NP verification | Lemma 4.1: polynomial-size arithmetic representation |
| Geometric membership | Theorems 10.1–10.2: exact table and structured-S3 compilation |
| Complete operational budget | Section 11: commitments, challenges, outputs, and setup entropy counted |

These requirements connect the abstract knowledge task to the concrete protocol. The extractor's recovered witness satisfies the same public relation used by honest verification. The simulator's output covers the same setup and online data available to the real designated verifier. The complete proof therefore connects acceptance, witness recovery, and privacy through one consistent set of interfaces.

The formal lineage is explicit. Goldwasser–Micali–Rackoff supplies the simulation foundations [1], Bellare–Goldreich supplies the universal-extraction formulation [2], and VOLE/IT-MAC circuit proofs supply the field-authentication setting exemplified by QuickSilver [3]. This paper specifies and proves the Rosario–Wang construction within that framework and incorporates its geometric constraints as applied components.

## E.4 Affirmative proof-of-knowledge conclusion

**RW-Circuit satisfies the information-theoretic proof-of-knowledge definition in its honest correlated-randomness hybrid.** Perfect completeness establishes honest acceptance. The accepted-invalid bound gives every claimant with $p>\kappa_Q$ a positive public-witness recovery probability. Independent straight-line executions and public validation produce a valid witness with probability one in the required inverse-gap expected time. Exact full-view simulation establishes perfect zero knowledge alongside that knowledge guarantee.

The construction provides a complete reusable interface for public arithmetic relations, including the applied Rosario–Wang geometry. Its authentication state, batch equations, output checks, extractor, simulator, and compilers are explicit. The accompanying executable results reproduce the field representation, finite algebra, structured geometry, and complete reference costs.

# Appendix F. Lean 4 companion and proof registry

## F.1 Formalization target and source organization

The Lean 4 companion makes the paper's constructive proof-of-knowledge argument directly inspectable through typed setup, circuit, prover, verifier, extractor, and simulator interfaces. Its central security target is Equation (23): acceptance with an invalid extracted witness has probability at most $\kappa_Q$. The extraction development connects that result to Equations (25)–(27), while the simulation development expresses the complete-view equality in Equation (30). These are the same mathematical requirements established in Sections 6–9.

The companion is published in [`ITPOK/lean4`](https://github.com/eni6ma/itpok-observation-proof/tree/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4) at commit [`ea2e213`](https://github.com/eni6ma/itpok-observation-proof/commit/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc) of [eni6ma/itpok-observation-proof](https://github.com/eni6ma/itpok-observation-proof). The immutable source identifier is `ea2e213dc5bb9d928affdb271cec6d0ea19c31dc`. This identifies the exact preliminary Lean source used by the registry and the recorded source checks. The directory contains the annotated development guide, four implementation modules, a root import/audit module, source inventory and build-check programs, and the complete proof registry in Markdown, CSV, and JSON. The supplied candidate project pins Lean 4.19.0 and the corresponding Mathlib release commit. The registry maps declarations to this paper by theorem, section, and equation number.

**Table 8. Lean source organization and current inventory.**

| Module | Theorems | Direct proof holes | Responsibility |
|:--|--:|--:|:--|
| `Algebra.lean` | 22 | 0 | Authentication, gates, batches, and simulation identities |
| `Protocol.lean` | 6 | 1 | Typed protocol, circuit relation, and candidate extraction |
| `FiniteProbability.lean` | 9 | 3 | Exact event counting and distribution transport |
| `SecuritySketch.lean` | 8 | 7 | Soundness, repetition, and simulation targets |
| `RosarioWang.lean` | 0 | 0 | Imports and dependency-audit commands |

The seven holes in the security module include two inverse-law proofs inside the `simulationTapeEquiv` definition. Across the 45 theorem declarations, 33 have explicit candidate scripts with no identified admitted dependency, nine have an admitted proof body, and three are compositions depending on open proofs. None has been compiler-checked in this preparation environment. The registry distinguishes these source states rather than treating declaration count as completed proof count.

## F.2 Information boundaries and actual witnesses

The setup types separate the prover's masks and tags from the designated verifier's global key and complementary keys. An arbitrary prover strategy receives only its own setup and the challenge permitted at that stage. The strategy and auxiliary baseline are fixed before fresh setup. This quantifier order prevents a strategy closure from silently containing the secret key despite a restricted method signature.

Every actual submitted offset defines its assigned value by Equation (24). The typed extractor takes the private-input portion of that trace and checks the public circuit relation. A commitment abort produces no candidate. A later response abort does not erase a candidate already recovered from complete offsets. The declaration `extractTrial_valid` expresses the invariant that every returned candidate satisfies the public relation.

The normalized-circuit interface supplies evaluation, correct honest gates, and uniqueness of a gate-consistent trace for its inputs. These are structural compiler laws. An inconsistent claimed trace remains possible and is analyzed explicitly. Constructing these laws for the concrete acyclic circuit, including the geometric range and lookup constraints, is a named development obligation; the record contains no assumed security conclusion.

## F.3 Registry from paper results to Lean declarations

The complete registry assigns stable identifiers `RW-L4-A01` through `A22` to algebra results, `P01` through `P06` to protocol results, `F01` through `F09` to probability results, and `S01` through `S09` to security entries. The security range includes the simulation-bijection definition as well as eight theorems. Each entry records its exact declaration name, module, paper anchor, source hash, proof status, and any visible open dependency.

**Table 9. Principal proof requirements and Lean registry anchors.**

| Paper requirement | Registry anchors | Principal Lean declaration |
|:--|:--|:--|
| Actual-offset authentication, (7) | A01–A03; P03–P04 | `update_authKey` |
| Affine authentication, (8) | A05–A08; P01 | `affine_authentication` |
| Gate and batch identities, (15)–(16) | A09–A15 | `gate_expansion` |
| Perfect completeness, Theorem 6.1 | P05 | `protocol_complete` |
| Opening consistency, (18) | A20–A22 | `opening_key_unique` |
| Uniform aggregate and root bound, (19)–(21) | F07–F08 | `finiteProb_linear_zero` |
| Accepted-invalid bound, Theorem 7.1 | P02; S01 | `bad_accept_bound` |
| Valid output and extraction gap, (24)–(25) | P06; F09; S02 | `extraction_gap` |
| Independent trials and expectation, (26) | S03–S05 | `expected_queries_bound` |
| Exact simulation, Theorem 9.1 | A04; A16–A19; F01–F06; S06–S09 | `perfect_full_view_simulation` |

The soundness sketch preserves the disjoint bad-trace cases. A nonzero multiplication residual yields the quadratic-key bound; a correct multiplication trace with a nonzero required output yields a linear-key bound. The intended proof maximizes these case bounds and then averages. It does not add an unnecessary output penalty to Equation (21).

The simulation map preserves the original verifier setup. Direct masks map bijectively to offsets, after which the verifier's actual chosen challenge is fixed. The unused blinding value then maps by translation to the second batch response. An abort leaves that unused random coordinate unchanged. The simulator itself takes no witness. Its proof reparameterization may use the fixed valid witness, exactly as Section 9 reasons about the real distribution.

## F.4 Proof tests and validation records

The executed check is the [source inventory](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/audit_sketch.py), invoked by `python3 audit_sketch.py`. Its [published result](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/validation/sketch_audit.json) records theorem names, admission locations, module hashes, and local import resolution. The [build-check runner](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/check_lean.py) and [environment-check record](https://github.com/eni6ma/itpok-observation-proof/blob/ea2e213dc5bb9d928affdb271cec6d0ea19c31dc/ITPOK/lean4/validation/lean_check_report.json) accompany that same source snapshot. Its observed results are 45 theorem declarations, 11 explicit proof holes, zero custom axiom declarations, and zero missing local imports. This is a reproducible source check; it does not run Lean or prove a security theorem.

**Table 10. Validation gates for the Lean companion.**

| Gate | Recorded state | Evidence or completion criterion |
|:--|:--|:--|
| Source inventory | Executed | Counts, hashes, and local-import checks recorded |
| Candidate toolchain | Pinned | Lean 4.19.0 and Mathlib release commit in the Lake configuration |
| Lean elaboration and compilation | Pending | Run `check_lean.py` in the supplied project with Lake installed |
| Proof completion | Pending | Discharge the eleven visible proof holes |
| Dependency validation | Commands supplied | Inspect every final theorem with `#print axioms` |

Lean's official validation guidance explains that an unfinished proof introduces a dependency on `sorryAx`; an explicit composition can inherit that dependency from another declaration [13]. The registry therefore marks the extraction-gap and final simulation compositions as dependent on open obligations. The polynomial-root step is directed to Mathlib's nonzero-polynomial root and degree bounds [14].

## F.5 Completion and release correspondence

The finite experiments use exact rational counting probabilities. General random-tape averaging, the equivalent conditional-setup law, and the connection to fresh-copy oracle execution remain individually identified obligations. The real-valued survival sum is used under a positive-gap and summability hypothesis; its interpretation as an execution-counter expectation is a separate step. Polynomial operation and bit-cost bounds must likewise accompany a concrete circuit representation.

Formal proof completion will compile the pinned Lean/Mathlib project, discharge admissions, inspect transitive dependencies, and record the resulting validation commit with the paper revision. The `check_lean.py` runner writes build logs; its strict mode also rejects visible proof admissions and an observed `sorryAx` dependency. The geometric compiler must instantiate the same public relation recovered by extraction. This correspondence makes the source a precise validation companion to the paper's proof, with a declaration-level record of what has been expressed, checked, and still requires formal development.

# Public bibliography

**[1]** Shafi Goldwasser, Silvio Micali, and Charles Rackoff. “The Knowledge Complexity of Interactive Proof Systems.” *SIAM Journal on Computing* 18(1), 186–208, 1989. DOI: [10.1137/0218012](https://doi.org/10.1137/0218012). [Public journal text](https://crypto.cs.mcgill.ca/~crepeau/COMP647/2007/TOPIC02/GMR89.pdf).

**[2]** Mihir Bellare and Oded Goldreich. “On Defining Proofs of Knowledge.” In *Advances in Cryptology—CRYPTO '92*, LNCS 740, 390–420. Springer, 1993. DOI: [10.1007/3-540-48071-4_28](https://doi.org/10.1007/3-540-48071-4_28). [Public author manuscript](https://cseweb.ucsd.edu/~mihir/papers/pok.pdf).

**[3]** Kang Yang, Pratik Sarkar, Chenkai Weng, and Xiao Wang. “QuickSilver: Efficient and Affordable Zero-Knowledge Proofs for Circuits and Polynomials over Any Field.” In *Proceedings of the 2021 ACM SIGSAC Conference on Computer and Communications Security*, 2986–3001. ACM, 2021. DOI: [10.1145/3460120.3484556](https://doi.org/10.1145/3460120.3484556). [Public preprint](https://eprint.iacr.org/2021/076).

**[4]** Gilles Brassard, David Chaum, and Claude Crépeau. “Minimum Disclosure Proofs of Knowledge.” *Journal of Computer and System Sciences* 37(2), 156–189, 1988. DOI: [10.1016/0022-0000(88)90005-0](https://doi.org/10.1016/0022-0000(88)90005-0). [Public author text](https://chaum.com/wp-content/uploads/2021/12/Minimum_Disclosure_Proofs_of_Knowledge.pdf).

**[5]** Torben Pryds Pedersen. “Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing.” In *Advances in Cryptology—CRYPTO '91*, LNCS 576, 129–140. Springer, 1992. DOI: [10.1007/3-540-46766-1_9](https://doi.org/10.1007/3-540-46766-1_9).

**[6]** Iftach Haitner, Minh-Huyen Nguyen, Shien Jin Ong, Omer Reingold, and Salil Vadhan. “Statistically Hiding Commitments and Statistical Zero-Knowledge Arguments from Any One-Way Function.” *SIAM Journal on Computing* 39(3), 1153–1218, 2009. DOI: [10.1137/080725404](https://doi.org/10.1137/080725404). [Public author manuscript](https://people.seas.harvard.edu/~salil/research/SHcommit-nov07.pdf).

**[7]** Carmit Hazay, David Heath, Vladimir Kolesnikov, Muthuramakrishnan Venkitasubramaniam, and Yibin Yang. “LogRobin++: Optimizing Proofs of Disjunctive Statements in VOLE-Based ZK.” In *Advances in Cryptology—ASIACRYPT 2024*, LNCS 15488, 367–401. Springer, 2025. DOI: [10.1007/978-981-96-0935-2_12](https://doi.org/10.1007/978-981-96-0935-2_12). [Public preprint](https://eprint.iacr.org/2024/1427).

**[8]** Meng Hao, Hanxiao Chen, Hongwei Li, Chenkai Weng, Yuan Zhang, Haomiao Yang, and Tianwei Zhang. “Scalable Zero-knowledge Proofs for Non-linear Functions in Machine Learning.” In *33rd USENIX Security Symposium*, 3819–3836. USENIX Association, 2024. [Official publication](https://www.usenix.org/conference/usenixsecurity24/presentation/hao-meng-scalable). [Public author text](https://tianweiz07.github.io/Papers/24-usenix-2.pdf).

**[9]** C. E. Shannon. “Communication Theory of Secrecy Systems.” *Bell System Technical Journal* 28(4), 656–715, 1949. DOI: [10.1002/j.1538-7305.1949.tb00928.x](https://doi.org/10.1002/j.1538-7305.1949.tb00928.x).

**[10]** J. Lawrence Carter and Mark N. Wegman. “Universal Classes of Hash Functions.” *Journal of Computer and System Sciences* 18(2), 143–154, 1979. DOI: [10.1016/0022-0000(79)90044-8](https://doi.org/10.1016/0022-0000(79)90044-8).

**[11]** Mark N. Wegman and J. Lawrence Carter. “New Hash Functions and Their Use in Authentication and Set Equality.” *Journal of Computer and System Sciences* 22(3), 265–279, 1981. DOI: [10.1016/0022-0000(81)90033-7](https://doi.org/10.1016/0022-0000(81)90033-7).

**[12]** Amit Sahai and Salil Vadhan. “A Complete Problem for Statistical Zero Knowledge.” *Journal of the ACM* 50(2), 196–249, 2003. DOI: [10.1145/636865.636868](https://doi.org/10.1145/636865.636868). [Public journal text](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf).

**[13]** Lean Project. *The Lean Language Reference: Validating a Lean Proof*. Public technical documentation. [Official documentation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). Accessed 11 December 2026.

**[14]** Mathlib Community. *Mathlib.Algebra.Polynomial.Roots*. Public library documentation. [Official documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Roots.html). Accessed 11 December 2026.
