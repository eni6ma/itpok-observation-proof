import RosarioWang.SecuritySketch

/-!
# Classical Shor-precondition lemmas in the finite Rosario–Wang model

This module packages the finite-field classical hypotheses corresponding to
Lemma 2.3 (Phi_setup bijection and dual conditional uniformity), the finite-law
shadow of Theorem 2.4 (witness-independent honest verifier views), Proposition 3.4
(quadratic root cardinality at most 2 and trivial translational stabilizer {0}
for isolated indicators over odd-characteristic finite fields), and one-shot
verifier Delta erasure (q = 1).

No quantum Hilbert-space, CPTP-channel, Holevo-capacity, or QFT-unitarity
formalization is claimed in this module.
-/

namespace RosarioWang

open scoped Classical

section ClassicalShorPreconditions

variable {F : Type*} [Field F] [Fintype F]
variable {n g h : ℕ}

private theorem finiteProb_prod_and {Ω Ξ : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype Ξ] [Nonempty Ξ] (A : Ω → Prop) (B : Ξ → Prop) :
    finiteProb (Ω × Ξ) (fun p => A p.1 ∧ B p.2) =
      finiteProb Ω A * finiteProb Ξ B := by
  classical
  unfold finiteProb
  have h : (Finset.univ.filter (fun p : Ω × Ξ => A p.1 ∧ B p.2)) =
      (Finset.univ.filter A) ×ˢ (Finset.univ.filter B) := by
    ext ⟨x, y⟩
    simp
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Ω × Ξ)))
        (p := fun p : Ω × Ξ => A p.1 ∧ B p.2),
      Finset.filter_congr_decidable (s := (Finset.univ : Finset Ω)) (p := A),
      Finset.filter_congr_decidable (s := (Finset.univ : Finset Ξ)) (p := B),
      h, Finset.card_product, Fintype.card_prod]
  push_cast
  ring

/-- Named alias for the split-custody setup bijection Phi_setup. -/
def phiSetup (d : ℕ) :
    (F × ProverTape F d) ≃ (VerifierTape F d × MaskTape F d) :=
  setupTapeEquiv d

omit [Fintype F] in
/-- Lemma 2.3 (Part 1): Phi_setup is a bijection on the finite setup space. -/
theorem phi_setup_bijective (d : ℕ) :
    Function.Bijective (phiSetup (F := F) d) :=
  (phiSetup d).bijective

/-- Lemma 2.3 (Part 2a): conditioned on the verifier share, the prover mask tape is uniform. -/
theorem phi_setup_mask_uniform_given_verifier (d : ℕ)
    (vt : VerifierTape F d) (m : MaskTape F d) :
    finiteProb (F × ProverTape F d)
        (fun t => (phiSetup d t).1 = vt ∧ (phiSetup d t).2 = m) /
      finiteProb (F × ProverTape F d)
        (fun t => (phiSetup d t).1 = vt) =
      1 / (Fintype.card (MaskTape F d) : ℚ) := by
  have hnum :
      finiteProb (F × ProverTape F d)
          (fun t => (phiSetup d t).1 = vt ∧ (phiSetup d t).2 = m) =
        finiteProb (VerifierTape F d × MaskTape F d)
          (fun p => p.1 = vt ∧ p.2 = m) :=
    finiteProb_equiv (phiSetup d) (fun p => p.1 = vt ∧ p.2 = m)
  have hden :
      finiteProb (F × ProverTape F d)
          (fun t => (phiSetup d t).1 = vt) =
        finiteProb (VerifierTape F d × MaskTape F d)
          (fun p => p.1 = vt) :=
    finiteProb_equiv (phiSetup d) (fun p => p.1 = vt)
  rw [hnum, hden]
  have hnum' :
      finiteProb (VerifierTape F d × MaskTape F d)
          (fun p => p.1 = vt ∧ p.2 = m) =
        (1 / (Fintype.card (VerifierTape F d) : ℚ)) *
          (1 / (Fintype.card (MaskTape F d) : ℚ)) := by
    rw [finiteProb_prod_and (fun x : VerifierTape F d => x = vt)
          (fun y : MaskTape F d => y = m),
        finiteProb_singleton vt, finiteProb_singleton m]
  have hden' :
      finiteProb (VerifierTape F d × MaskTape F d)
          (fun p => p.1 = vt) =
        1 / (Fintype.card (VerifierTape F d) : ℚ) := by
    have h1 :
        finiteProb (VerifierTape F d × MaskTape F d) (fun p => p.1 = vt) =
          finiteProb (VerifierTape F d × MaskTape F d) (fun p => p.1 = vt ∧ True) :=
      finiteProb_congr (fun _ => by simp)
    rw [h1, finiteProb_prod_and (fun x : VerifierTape F d => x = vt)
          (fun _ : MaskTape F d => True),
        finiteProb_singleton vt, finiteProb_true, mul_one]
  rw [hnum', hden']
  have hpos : (1 / (Fintype.card (VerifierTape F d) : ℚ)) ≠ 0 := by
    have hc : (Fintype.card (VerifierTape F d) : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (VerifierTape F d) ≠ 0)
    exact one_div_ne_zero hc
  exact mul_div_cancel_left₀ _ hpos

/-- Lemma 2.3 (Part 2b): conditioned on the prover share, Delta is uniform over F. -/
theorem phi_setup_delta_uniform_given_prover (d : ℕ)
    (pt : ProverTape F d) (delta : F) :
    finiteProb (F × ProverTape F d)
        (fun t => t.1 = delta ∧ t.2 = pt) /
      finiteProb (F × ProverTape F d)
        (fun t => t.2 = pt) =
      1 / (Fintype.card F : ℚ) := by
  have hnum :
      finiteProb (F × ProverTape F d) (fun t => t.1 = delta ∧ t.2 = pt) =
        (1 / (Fintype.card F : ℚ)) * (1 / (Fintype.card (ProverTape F d) : ℚ)) := by
    rw [finiteProb_prod_and (fun x : F => x = delta)
          (fun y : ProverTape F d => y = pt),
        finiteProb_singleton delta, finiteProb_singleton pt]
  have hden :
      finiteProb (F × ProverTape F d) (fun t => t.2 = pt) =
        1 / (Fintype.card (ProverTape F d) : ℚ) := by
    have h1 :
        finiteProb (F × ProverTape F d) (fun t => t.2 = pt) =
          finiteProb (F × ProverTape F d) (fun t => True ∧ t.2 = pt) :=
      finiteProb_congr (fun _ => by simp)
    rw [h1, finiteProb_prod_and (fun _ : F => True)
          (fun y : ProverTape F d => y = pt),
        finiteProb_true, finiteProb_singleton pt, one_mul]
  rw [hnum, hden]
  have hpos : (1 / (Fintype.card (ProverTape F d) : ℚ)) ≠ 0 := by
    have hc : (Fintype.card (ProverTape F d) : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ProverTape F d) ≠ 0)
    exact one_div_ne_zero hc
  exact mul_div_cancel_right₀ _ hpos

/-- Full real verifier view induced by a satisfying witness w. -/
def realFullView {View : Type*}
    (C : NormalizedCircuit F n g h) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (post : ProtocolView F (n + g) g h → View)
    (t : F × ProverTape F (n + g)) : View :=
  let ps := setupOfTape t.2
  let vs := verifierSetup t.1 ps
  let o := honestOffsets C ps w
  post (match choose vs o with
    | none => ⟨vs, o, none, none⟩
    | some chi => ⟨vs, o, some chi, some (honestResponse C ps w chi)⟩)

/-- NC-1 (classical finite-law shadow of Theorem 2.4): any two satisfying witnesses
    induce the exact same finite distribution over the verifier's complete view. -/
theorem witness_independent_honest_views {View : Type*}
    (C : NormalizedCircuit F n g h) (choose : VerifierChoice F (n + g) g)
    (w₁ w₂ : Fin n → F) (hw₁ : C.Satisfies w₁) (hw₂ : C.Satisfies w₂)
    (post : ProtocolView F (n + g) g h → View) :
    finiteLawEq (realFullView C choose w₁ post) (realFullView C choose w₂ post) := by
  intro S
  have h₁ := full_setup_view_simulation C choose w₁ hw₁ post S
  have h₂ := full_setup_view_simulation C choose w₂ hw₂ post S
  exact h₁.trans h₂.symm

/-- Cardinality form of F2: a nonzero quadratic over F has at most two roots. -/
theorem quadratic_root_card_le_two (a b c : F) (ha : a ≠ 0) :
    (Finset.univ.filter (fun x : F => a * x ^ 2 + b * x + c = 0)).card ≤ 2 := by
  let p : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial F => q.coeff 2) h0
    apply ha
    simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using hc
  have hdeg : p.natDegree ≤ 2 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (by simp))
        ((Polynomial.natDegree_mul_le).trans (by simp))))
      (by simp))
  have hs : Finset.univ.filter (fun x : F => a * x ^ 2 + b * x + c = 0) ⊆
      p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    simpa [p] using (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg))

/-- NC-2 (additive stabilizer): over any finite field with 2 ≠ 0, a predicate
    supported on 1 or 2 points has trivial translational stabilizer {0}. -/
theorem isolated_indicator_stabilizer_trivial
    (h2 : (2 : F) ≠ 0) (P : F → Prop)
    (hpos : 1 ≤ (Finset.univ.filter P).card)
    (hle : (Finset.univ.filter P).card ≤ 2)
    (s : F) (hstab : ∀ x : F, P (x + s) ↔ P x) :
    s = 0 := by
  by_contra hs
  have hne : (Finset.univ.filter P).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨x, hx⟩
  have hPx : P x := (Finset.mem_filter.mp hx).2
  have hPx1 : P (x + s) := (hstab x).mpr hPx
  have hPx2 : P (x + 2 * s) := by
    have heq : x + 2 * s = (x + s) + s := by ring
    rw [heq]
    exact (hstab (x + s)).mpr hPx1
  have hne01 : x ≠ x + s := by
    intro heq
    apply hs
    have : s = 0 := by linear_combination -heq
    exact this
  have hne12 : x + s ≠ x + 2 * s := by
    intro heq
    apply hs
    have : s = 0 := by linear_combination -heq
    exact this
  have hne02 : x ≠ x + 2 * s := by
    intro heq
    have h2s : (2 : F) * s = 0 := by linear_combination -heq
    exact (mul_ne_zero h2 hs) h2s
  have hsub : ({x, x + s, x + 2 * s} : Finset F) ⊆ Finset.univ.filter P := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact hPx
    · exact hPx1
    · exact hPx2
  have hcard3 : ({x, x + s, x + 2 * s} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  have h3le : 3 ≤ (Finset.univ.filter P).card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  omega

/-- NC-2 corollary specialized to prime fields ZMod p with p > 3. -/
theorem isolated_indicator_stabilizer_trivial_zmod
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (P : ZMod p → Prop)
    (hpos : 1 ≤ (Finset.univ.filter P).card)
    (hle : (Finset.univ.filter P).card ≤ 2)
    (s : ZMod p) (hstab : ∀ x : ZMod p, P (x + s) ↔ P x) :
    s = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h0)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact isolated_indicator_stabilizer_trivial h2 P hpos hle s hstab

/-- NC-3: one-shot verifier session modeling pre-verdict Delta erasure (q = 1). -/
structure OneShotSession (F : Type*) (d : ℕ) where
  active : Option (VerifierSetup F d)

def OneShotSession.init {d : ℕ} (vs : VerifierSetup F d) : OneShotSession F d :=
  ⟨some vs⟩

def OneShotSession.verifyOnce (C : NormalizedCircuit F n g h)
    (s : OneShotSession F (n + g))
    (o : Fin (n + g) → F) (chi : Fin g → F) (r : Response F h) :
    Option Prop × OneShotSession F (n + g) :=
  match s.active with
  | none => (none, ⟨none⟩)
  | some vs => (some (verifierAccepts C vs o chi r), ⟨none⟩)

omit [Fintype F] in
/-- NC-3 theorem: after one verification evaluation, the verifier secret is erased
    and every subsequent query returns `none`. -/
theorem one_shot_delta_erasure (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g))
    (o₁ o₂ : Fin (n + g) → F) (chi₁ chi₂ : Fin g → F) (r₁ r₂ : Response F h) :
    let res₁ := (OneShotSession.init vs).verifyOnce C o₁ chi₁ r₁
    res₁.2.active = none ∧
    (res₁.2.verifyOnce C o₂ chi₂ r₂).1 = none := by
  simp [OneShotSession.init, OneShotSession.verifyOnce]

end ClassicalShorPreconditions

end RosarioWang
