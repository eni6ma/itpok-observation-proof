import Mathlib

/-!
# Exact finite probabilities for the Rosario–Wang experiment
-/

namespace RosarioWang

open scoped BigOperators Classical

/-- Exact uniform finite probability, with a nonempty sample space. -/
noncomputable def finiteProb (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) : ℚ := by
  classical
  exact (((Finset.univ : Finset Ω).filter E).card : ℚ) /
    (Fintype.card Ω : ℚ)

/-- Equality of the induced laws, expressed by all events of the view space.
The view type itself need not be finite or have decidable equality. -/
def finiteLawEq {Ω Ξ View : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype Ξ] [Nonempty Ξ]
    (f : Ω → View) (g : Ξ → View) : Prop :=
  ∀ S : View → Prop,
    finiteProb Ω (fun ω => S (f ω)) =
      finiteProb Ξ (fun ξ => S (g ξ))

section Elementary

variable {Ω Ξ View : Type*}
variable [Fintype Ω] [Nonempty Ω] [Fintype Ξ] [Nonempty Ξ]

theorem finiteProb_congr {A B : Ω → Prop}
    (h : ∀ ω, A ω ↔ B ω) : finiteProb Ω A = finiteProb Ω B := by
  exact congrArg (finiteProb Ω) (funext fun ω => propext (h ω))

theorem finiteProb_false : finiteProb Ω (fun _ => False) = 0 := by
  classical
  simp [finiteProb]

theorem finiteProb_true : finiteProb Ω (fun _ => True) = 1 := by
  classical
  have hcard : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  simp [finiteProb, hcard]

theorem finiteProb_mono {A B : Ω → Prop}
    (h : ∀ ω, A ω → B ω) : finiteProb Ω A ≤ finiteProb Ω B := by
  classical
  have hsub : (Finset.univ.filter A : Finset Ω) ⊆ Finset.univ.filter B := by
    intro ω hω
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩
  have hcard : ((Finset.univ.filter A).card : ℚ) ≤
      ((Finset.univ.filter B).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hsub)
  unfold finiteProb
  exact div_le_div_of_nonneg_right hcard (by positivity)

/-- A bijection preserves the probability of a pulled-back event. -/
theorem finiteProb_equiv (e : Ω ≃ Ξ) (E : Ξ → Prop) :
    finiteProb Ω (fun ω => E (e ω)) = finiteProb Ξ E := by
  classical
  have hmap :
      (Finset.univ.filter (fun ω : Ω => E (e ω))).map e.toEmbedding =
        (Finset.univ.filter E : Finset Ξ) := by
    ext ξ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω, hω, hωξ⟩
      change e ω = ξ at hωξ
      simpa only [hωξ] using hω
    · intro hξ
      refine ⟨e.symm ξ, ?_, ?_⟩
      · simpa only [e.apply_symm_apply] using hξ
      · exact e.apply_symm_apply ξ
  have hcard := congrArg Finset.card hmap
  simp only [Finset.card_map] at hcard
  unfold finiteProb
  rw [hcard, Fintype.card_congr e]

/-- Matching views under a sample-space bijection give identical finite laws. -/
theorem finiteLawEq_of_equiv (e : Ω ≃ Ξ)
    {f : Ω → View} {g : Ξ → View}
    (h : ∀ ω, f ω = g (e ω)) : finiteLawEq f g := by
  intro S
  calc
    finiteProb Ω (fun ω => S (f ω)) =
        finiteProb Ω (fun ω => S (g (e ω))) :=
      finiteProb_congr (fun ω => by rw [h ω])
    _ = finiteProb Ξ (fun ξ => S (g ξ)) :=
      finiteProb_equiv e (fun ξ => S (g ξ))

theorem finiteProb_nonneg (A : Ω → Prop) : 0 ≤ finiteProb Ω A := by
  unfold finiteProb
  positivity

theorem finiteProb_le_one (A : Ω → Prop) : finiteProb Ω A ≤ 1 := by
  rw [← finiteProb_true (Ω := Ω)]
  exact finiteProb_mono (fun _ _ => trivial)

theorem finiteProb_singleton (x : Ω) :
    finiteProb Ω (fun y => y = x) = 1 / (Fintype.card Ω : ℚ) := by
  classical
  have h : (Finset.univ.filter (fun y : Ω => y = x)) = {x} := by ext; simp
  unfold finiteProb
  rw [h, Finset.card_singleton, Nat.cast_one]

theorem finiteProb_uniform_sum (A : Ω → Prop) :
    finiteProb Ω A = (∑ x : Ω, if A x then (1 : ℚ) else 0) / Fintype.card Ω := by
  classical
  unfold finiteProb
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem finiteProb_split (A B : Ω → Prop) :
    finiteProb Ω A = finiteProb Ω (fun x => A x ∧ B x) +
      finiteProb Ω (fun x => A x ∧ ¬ B x) := by
  simp only [finiteProb_uniform_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

theorem finiteProb_compl (A : Ω → Prop) :
    finiteProb Ω (fun x => ¬ A x) = 1 - finiteProb Ω A := by
  have h := finiteProb_split (fun _ : Ω => True) A
  simp only [true_and, finiteProb_true] at h
  linarith

theorem finiteProb_prod (E : Ω → Ξ → Prop) :
    finiteProb (Ω × Ξ) (fun t => E t.1 t.2) =
      (∑ x : Ω, finiteProb Ξ (E x)) / Fintype.card Ω := by
  classical
  simp only [finiteProb_uniform_sum, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.sum_div, div_div, mul_comm (↑(Fintype.card Ω) : ℚ)]

theorem finiteProb_prod_le (E : Ω → Ξ → Prop) (b : Ω → ℚ)
    (hb : ∀ x, finiteProb Ξ (E x) ≤ b x) :
    finiteProb (Ω × Ξ) (fun t => E t.1 t.2) ≤ (∑ x : Ω, b x) / Fintype.card Ω := by
  rw [finiteProb_prod]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hb x)) (by positivity)

theorem finiteProb_avg_ite (A : Ω → Prop) (u v : ℚ) :
    (∑ x : Ω, if A x then u else v) / Fintype.card Ω =
      finiteProb Ω A * u + (1 - finiteProb Ω A) * v := by
  classical
  have h : (fun x : Ω => if A x then u else v) =
      fun x => (if A x then (1 : ℚ) else 0) * u +
        (if ¬ A x then (1 : ℚ) else 0) * v := by
    funext x
    by_cases hx : A x <;> simp [hx]
  rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← finiteProb_compl A, finiteProb_uniform_sum A, finiteProb_uniform_sum (fun x => ¬ A x)]
  ring

theorem finiteProb_as_card (A : Ω → Prop) :
    finiteProb Ω A = (Nat.card { x : Ω // A x } : ℚ) / Fintype.card Ω := by
  unfold finiteProb
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_of_subtype (Finset.univ.filter A) (by simp)]

theorem finiteProb_pi (A : Ω → Prop) (t : ℕ) :
    finiteProb (Fin t → Ω) (fun f => ∀ i, A (f i)) = finiteProb Ω A ^ t := by
  let e : { f : Fin t → Ω // ∀ i, A (f i) } ≃ (Fin t → { x : Ω // A x }) :=
    ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr e
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simp only [finiteProb_as_card]
  rw [h, Fintype.card_pi_const, Nat.cast_pow, Nat.cast_pow, div_pow]

end Elementary

section CountingObligations

variable {F : Type*} [Field F] [Fintype F]

private theorem finiteProb_coord_zero {g : ℕ} (i : Fin g) :
    finiteProb (Fin g → F) (fun v => v i = 0) = 1 / (Fintype.card F : ℚ) := by
  have h := finiteProb_equiv (Equiv.funSplitAt i F)
    (fun v : F × ({ j : Fin g // j ≠ i } → F) => v.1 = (0 : F))
  rw [← finiteProb_singleton (0 : F)]
  refine h.trans ?_
  rw [finiteProb_prod (fun (x : F) (_ : { j : Fin g // j ≠ i } → F) => x = 0),
    finiteProb_uniform_sum (fun x : F => x = 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0 <;> simp [hx, finiteProb_true, finiteProb_false]

omit [Fintype F] in
private theorem sum_update_rest {g : ℕ} (coeff v : Fin g → F) (i : Fin g) (z : F) :
    (∑ j ∈ (Finset.univ : Finset (Fin g)).erase i, Function.update v i z j * coeff j) =
      ∑ j ∈ (Finset.univ : Finset (Fin g)).erase i, v j * coeff j := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

set_option maxHeartbeats 600000 in
/-- F1: a fixed nonzero linear form on uniform independent coefficients
vanishes with probability exactly `1 / card F`.

Obligation: choose a nonzero coefficient. Every assignment to the other
coordinates admits exactly one solution for the chosen coordinate. The
existential hypothesis also excludes the empty-coordinate case. -/
theorem finiteProb_linear_zero {g : ℕ} (coeff : Fin g → F)
    (hne : ∃ i, coeff i ≠ 0) :
    finiteProb (Fin g → F) (fun χ => (∑ i : Fin g, χ i * coeff i) = 0) =
      1 / (Fintype.card F : ℚ) := by
  classical
  obtain ⟨i, hi⟩ := hne
  let rest (v : Fin g → F) := ∑ j ∈ (Finset.univ : Finset (Fin g)).erase i, v j * coeff j
  have hrest (v : Fin g → F) (z : F) : rest (Function.update v i z) = rest v :=
    sum_update_rest coeff v i z
  let e : (Fin g → F) ≃ (Fin g → F) :=
    { toFun := fun v => Function.update v i (v i * coeff i + rest v)
      invFun := fun v => Function.update v i ((v i - rest v) / coeff i)
      left_inv := by
        intro v
        funext j
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self, hrest, add_sub_cancel_right]
          exact mul_div_cancel_right₀ _ hi
        · simp only [Function.update_of_ne hj]
      right_inv := by
        intro v
        funext j
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self, hrest, div_mul_cancel₀ _ hi, sub_add_cancel]
        · simp only [Function.update_of_ne hj] }
  calc
    _ = finiteProb (Fin g → F) (fun v => e v i = 0) := by
      apply finiteProb_congr
      intro v
      change (∑ j : Fin g, v j * coeff j) = 0 ↔
        Function.update v i (v i * coeff i + rest v) i = 0
      rw [Function.update_self]
      have hs := Finset.sum_erase_add Finset.univ
        (fun j => v j * coeff j) (Finset.mem_univ i)
      change rest v + v i * coeff i = _ at hs
      rw [← hs, add_comm (rest v)]
    _ = finiteProb (Fin g → F) (fun v => v i = 0) := finiteProb_equiv e (fun v => v i = 0)
    _ = 1 / (Fintype.card F : ℚ) := finiteProb_coord_zero i

/-- F2: a genuine quadratic has at most two roots over any finite field.
All three coefficients are fixed before sampling the field element.

Obligation: form the nonzero polynomial with leading coefficient `a`, use
the degree/root-cardinality bound, and divide by the positive field size. -/
theorem finiteProb_quadratic_root_le_two (a b c : F) (ha : a ≠ 0) :
    finiteProb F (fun x => a * x ^ 2 + b * x + c = 0) ≤
      2 / (Fintype.card F : ℚ) := by
  classical
  let p : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial F => q.coeff 2) h
    apply ha
    simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using hc
  have hdeg : p.natDegree ≤ 2 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (by simp))
        ((Polynomial.natDegree_mul_le).trans (by simp))))
      (by simp))
  have hcard : (Finset.univ.filter (fun x : F => a * x ^ 2 + b * x + c = 0)).card ≤ 2 := by
    have hs : Finset.univ.filter (fun x : F => a * x ^ 2 + b * x + c = 0) ⊆
        p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
      simpa [p] using (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hs).trans
      ((Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg))
  unfold finiteProb
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end CountingObligations

/-- F3: an accepted-but-invalid bound yields the extraction probability gap.
No independence between the two events is assumed or required.

Obligation: partition `A` into `A ∧ B` and `A ∧ ¬B`, count the disjoint
pieces, use `A ∧ B ⊆ B`, normalize, and rearrange in the rationals. -/
theorem finiteProb_gap {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → Prop) (κ : ℚ)
    (h : finiteProb Ω (fun ω => A ω ∧ ¬B ω) ≤ κ) :
    finiteProb Ω A - κ ≤ finiteProb Ω B := by
  have hsub : finiteProb Ω (fun x => A x ∧ B x) ≤ finiteProb Ω B :=
    finiteProb_mono (fun _ hx => hx.2)
  linarith [finiteProb_split A B]

/- Averaging guide, not an additional theorem or admission:
For a finite product tape, sum fixed-tape event counts over the first factor
and divide by the product cardinality. A complete soundness proof must
establish its fixed-tape bounds before averaging. These declarations alone
do not justify independence of adversarial choices or conditional samples.
-/

end RosarioWang
