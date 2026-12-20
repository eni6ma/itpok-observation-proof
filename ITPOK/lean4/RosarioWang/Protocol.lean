import RosarioWang.Algebra

/-!
# Typed RW-Circuit protocol model

Companion to white paper v2.1, Sections 3–6 and 8–9.

`NormalizedCircuit` is an explicit circuit-semantics interface. Its fields
`eval_inputs`, `eval_gates`, and `trace_unique` must be proved for a concrete
acyclic circuit compiler. They do not assume any cryptographic conclusion.

The prover interface receives only `ProverSetup`. Fix the strategy, public
instance, auxiliary input, and any prover coins BEFORE drawing fresh setup.
This quantifier order is essential: a closure chosen after setup could encode
the verifier's secret even if its declared method arguments did not include it.
-/

namespace RosarioWang

open scoped BigOperators

structure ProverSetup (F : Type*) (d : ℕ) where
  u : Fin d → F
  mu : Fin d → F
  uStar : F
  muStar : F

structure VerifierSetup (F : Type*) (d : ℕ) where
  delta : F
  key : Fin d → F
  keyStar : F

/-- An ordinary product of finite types; every coordinate is sampled uniformly. -/
abbrev ProverTape (F : Type*) (d : ℕ) :=
  ((Fin d → F) × (Fin d → F)) × (F × F)

def setupOfTape {F : Type*} {d : ℕ} (t : ProverTape F d) : ProverSetup F d :=
  ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩

def verifierSetup {F : Type*} [CommRing F] {d : ℕ}
    (delta : F) (ps : ProverSetup F d) : VerifierSetup F d :=
  ⟨delta, fun j => authKey delta (ps.mu j) (ps.u j),
    authKey delta ps.muStar ps.uStar⟩

structure AffineForm (F : Type*) (d : ℕ) where
  constant : F
  coeff : Fin d → F

def AffineForm.eval {F : Type*} [CommRing F] {d : ℕ}
    (a : AffineForm F d) (v : Fin d → F) : F :=
  a.constant + weightedSum Finset.univ a.coeff v

def AffineForm.mask {F : Type*} [CommRing F] {d : ℕ}
    (a : AffineForm F d) (mu : Fin d → F) : F :=
  weightedSum Finset.univ a.coeff mu

def AffineForm.key {F : Type*} [CommRing F] {d : ℕ}
    (a : AffineForm F d) (delta : F) (keys : Fin d → F) : F :=
  a.constant * delta + weightedSum Finset.univ a.coeff keys

theorem affineForm_authenticated {F : Type*} [CommRing F] {d : ℕ}
    (a : AffineForm F d) (delta : F) (mu v : Fin d → F) :
    a.key delta (fun j => authKey delta (mu j) (v j)) =
      authKey delta (a.mask mu) (a.eval v) := by
  exact affine_authentication Finset.univ delta a.constant a.coeff mu v

def inputIndex {n g : ℕ} (j : Fin n) : Fin (n + g) :=
  ⟨j.val, by omega⟩

def gateIndex {n g : ℕ} (i : Fin g) : Fin (n + g) :=
  ⟨n + i.val, by omega⟩

def readInputs {F : Type*} {n g : ℕ} (v : Fin (n + g) → F) : Fin n → F :=
  fun j => v (inputIndex j)

/-- Public constants encode the public instance x; the input witness stays private.

The three semantic laws are supplied by topological evaluation of the circuit.
An implementation must instantiate this record, not assume these laws for an
arbitrary cyclic graph. `trace_unique` only applies to a gate-consistent trace.
-/
structure NormalizedCircuit (F : Type*) [CommRing F] (n g h : ℕ) where
  left : Fin g → AffineForm F (n + g)
  right : Fin g → AffineForm F (n + g)
  output : Fin h → AffineForm F (n + g)
  evalTrace : (Fin n → F) → (Fin (n + g) → F)
  eval_inputs : ∀ w, readInputs (evalTrace w) = w
  eval_gates : ∀ w i,
    (left i).eval (evalTrace w) * (right i).eval (evalTrace w) =
      evalTrace w (gateIndex i)
  trace_unique : ∀ v,
    (∀ i, (left i).eval v * (right i).eval v = v (gateIndex i)) →
      v = evalTrace (readInputs v)

def NormalizedCircuit.Satisfies {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (w : Fin n → F) : Prop :=
  ∀ ell, (C.output ell).eval (C.evalTrace w) = 0

theorem invalid_witness_has_bad_constraint {F : Type*} [CommRing F]
    {n g h : ℕ} (C : NormalizedCircuit F n g h) (v : Fin (n + g) → F)
    (hbad : ¬ C.Satisfies (readInputs v)) :
    (∃ i, (C.left i).eval v * (C.right i).eval v ≠ v (gateIndex i)) ∨
      (∃ ell, (C.output ell).eval v ≠ 0) := by
  classical
  by_cases hg : ∀ i, (C.left i).eval v * (C.right i).eval v = v (gateIndex i)
  · right
    by_contra hout
    push_neg at hout
    apply hbad
    intro ell
    rw [← C.trace_unique v hg]
    exact hout ell
  · left
    push_neg at hg
    exact hg

def extractedTrace {F : Type*} [CommRing F] {d : ℕ}
    (ps : ProverSetup F d) (offsets : Fin d → F) : Fin d → F :=
  fun j => extractValue (ps.u j) (offsets j)

def updatedKeys {F : Type*} [CommRing F] {d : ℕ}
    (vs : VerifierSetup F d) (offsets : Fin d → F) : Fin d → F :=
  fun j => updateKey vs.delta (vs.key j) (offsets j)

theorem updated_keys_authenticate {F : Type*} [CommRing F] {d : ℕ}
    (delta : F) (ps : ProverSetup F d) (offsets : Fin d → F) (j : Fin d) :
    updatedKeys (verifierSetup delta ps) offsets j =
      authKey delta (ps.mu j) (extractedTrace ps offsets j) := by
  exact update_authKey delta (ps.mu j) (ps.u j) (offsets j)

structure Response (F : Type*) (h : ℕ) where
  uMsg : F
  vMsg : F
  tau : Fin h → F

def verifierBatch {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (vs : VerifierSetup F (n + g))
    (offsets : Fin (n + g) → F) (chi : Fin g → F) : F :=
  let keys := updatedKeys vs offsets
  batchW Finset.univ chi
    (fun i => gateB vs.delta
      ((C.left i).key vs.delta keys)
      ((C.right i).key vs.delta keys) (keys (gateIndex i))) vs.keyStar

def verifierAccepts {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (vs : VerifierSetup F (n + g))
    (offsets : Fin (n + g) → F) (chi : Fin g → F) (r : Response F h) : Prop :=
  batchAccepts vs.delta r.uMsg r.vMsg (verifierBatch C vs offsets chi) ∧
    ∀ ell, (C.output ell).key vs.delta (updatedKeys vs offsets) = r.tau ell

def honestOffsets {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (w : Fin n → F) : Fin (n + g) → F :=
  fun j => maskedOffset (C.evalTrace w j) (ps.u j)

def honestResponse {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (w : Fin n → F) (chi : Fin g → F) : Response F h :=
  let v := C.evalTrace w
  let a0 := fun i => gateA0 ((C.left i).mask ps.mu) ((C.right i).mask ps.mu)
  let a1 := fun i => gateA1 ((C.left i).eval v) ((C.right i).eval v)
    ((C.left i).mask ps.mu) ((C.right i).mask ps.mu) (ps.mu (gateIndex i))
  ⟨batchU Finset.univ chi a0 ps.muStar,
    batchV Finset.univ chi a1 ps.uStar,
    fun ell => (C.output ell).mask ps.mu⟩

theorem honest_trace_recovered {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (w : Fin n → F) : extractedTrace ps (honestOffsets C ps w) = C.evalTrace w := by
  funext j
  exact extract_maskedOffset (C.evalTrace w j) (ps.u j)

theorem verifierBatch_expansion {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (offsets : Fin (n + g) → F) (delta : F) (chi : Fin g → F) :
    let v := extractedTrace ps offsets
    let a0 := fun i => gateA0 ((C.left i).mask ps.mu) ((C.right i).mask ps.mu)
    let a1 := fun i => gateA1 ((C.left i).eval v) ((C.right i).eval v)
      ((C.left i).mask ps.mu) ((C.right i).mask ps.mu) (ps.mu (gateIndex i))
    let e := fun i => gateResidual ((C.left i).eval v) ((C.right i).eval v) (v (gateIndex i))
    verifierBatch C (verifierSetup delta ps) offsets chi =
      batchU Finset.univ chi a0 ps.muStar + batchV Finset.univ chi a1 ps.uStar * delta +
        weightedSum Finset.univ chi e * delta ^ 2 := by
  dsimp only
  let keys := updatedKeys (verifierSetup delta ps) offsets
  have hkeys : updatedKeys (verifierSetup delta ps) offsets =
      fun j => authKey delta (ps.mu j) (extractedTrace ps offsets j) :=
    funext (updated_keys_authenticate delta ps offsets)
  change batchW Finset.univ chi
    (fun i => gateB delta ((C.left i).key delta keys) ((C.right i).key delta keys)
      (keys (gateIndex i))) (authKey delta ps.muStar ps.uStar) = _
  dsimp only [keys]
  simp only [hkeys, affineForm_authenticated, gate_expansion]
  exact blinded_batch_expansion _ _ _ _ _ _ _ _

theorem outputKey_expansion {F : Type*} [CommRing F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (offsets : Fin (n + g) → F) (delta : F) (ell : Fin h) :
    (C.output ell).key delta (updatedKeys (verifierSetup delta ps) offsets) =
      authKey delta ((C.output ell).mask ps.mu)
        ((C.output ell).eval (extractedTrace ps offsets)) := by
  rw [show updatedKeys (verifierSetup delta ps) offsets =
    (fun j => authKey delta (ps.mu j) (extractedTrace ps offsets j)) from
      funext (updated_keys_authenticate delta ps offsets)]
  exact affineForm_authenticated _ _ _ _

/-- Every satisfying witness passes for every setup and challenge. -/
theorem protocol_complete {F : Type*} [Field F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (delta : F) (w : Fin n → F) (hw : C.Satisfies w) (chi : Fin g → F) :
    verifierAccepts C (verifierSetup delta ps) (honestOffsets C ps w) chi
      (honestResponse C ps w chi) := by
  constructor
  · change (honestResponse C ps w chi).uMsg + (honestResponse C ps w chi).vMsg * delta =
      verifierBatch C (verifierSetup delta ps) (honestOffsets C ps w) chi
    rw [verifierBatch_expansion, honest_trace_recovered]
    simp [honestResponse, gateResidual, C.eval_gates, weightedSum]
  · intro ell
    change (C.output ell).key delta _ = (C.output ell).mask ps.mu
    rw [outputKey_expansion, honest_trace_recovered, hw ell]
    simp [authKey]

/-- Arbitrary classical behavior. No runtime bound is imposed on these functions.
    `none` represents abort or public-format rejection.
    State may preserve every item in the prover's own view. -/
structure ProverStrategy (F : Type*) (d g h : ℕ) (State : Type*) where
  commit : ProverSetup F d → Option ((Fin d → F) × State)
  respond : ProverSetup F d → State → (Fin g → F) → Option (Response F h)

def candidate {F : Type*} [CommRing F] {n g h : ℕ} {State : Type*}
    (P : ProverStrategy F (n + g) g h State) (ps : ProverSetup F (n + g)) :
    Option (Fin n → F) :=
  match P.commit ps with
  | none => none
  | some (offsets, _) => some (readInputs (extractedTrace ps offsets))

def runAccepts {F : Type*} [CommRing F] {n g h : ℕ} {State : Type*}
    (C : NormalizedCircuit F n g h) (P : ProverStrategy F (n + g) g h State)
    (ps : ProverSetup F (n + g)) (delta : F) (chi : Fin g → F) : Prop :=
  match P.commit ps with
  | none => False
  | some (offsets, st) =>
    match P.respond ps st chi with
    | none => False
    | some r => verifierAccepts C (verifierSetup delta ps) offsets chi r

/-- Check the public relation, even when the final verifier rejects. -/
noncomputable def extractTrial {F : Type*} [CommRing F] {n g h : ℕ} {State : Type*}
    (C : NormalizedCircuit F n g h) (P : ProverStrategy F (n + g) g h State)
    (ps : ProverSetup F (n + g)) : Option (Fin n → F) := by
  classical
  exact match candidate P ps with
    | none => none
    | some w => if C.Satisfies w then some w else none

/-- E1: elementary extraction safety; no probabilistic hypothesis is needed. -/
theorem extractTrial_valid {F : Type*} [CommRing F] {n g h : ℕ} {State : Type*}
    (C : NormalizedCircuit F n g h) (P : ProverStrategy F (n + g) g h State)
    (ps : ProverSetup F (n + g)) (w : Fin n → F)
    (hr : extractTrial C P ps = some w) : C.Satisfies w := by
  classical
  cases hc : candidate P ps with
  | none => simp [extractTrial, hc] at hr
  | some w' =>
    by_cases hv : C.Satisfies w'
    · have heq : w' = w := by simpa [extractTrial, hc, hv] using hr
      exact heq ▸ hv
    · simp [extractTrial, hc, hv] at hr

end RosarioWang
