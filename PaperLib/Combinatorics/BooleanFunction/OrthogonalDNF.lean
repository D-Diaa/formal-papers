module

public import PaperLib.Combinatorics.BooleanFunction.DNFFormula

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Orthogonal Disjunctive Normal Form Formulas

This module develops disjointness of conjunctive Boolean terms and orthogonal (mutually exclusive)
disjunctive normal form (DNF) formulas over the $k$-dimensional Boolean hypercube
$\Omega_k = \{0, 1\}^{[k]}$ (`Fin k → Bool`):

1. **Disjoint conjunctive terms**: `BooleanFunction.Term.AreDisjoint`, symmetry, decidability,
   the opposite-literal sufficient condition `BooleanFunction.Term.areDisjoint_of_exists_opposite`,
   and the exact syntactic characterization
   `BooleanFunction.Term.areDisjoint_iff_exists_opposite_of_hasDistinctVars` for terms with
   distinct variables.
2. **Orthogonal DNF formulas**: `BooleanFunction.DNFFormula.IsOrthogonal`, empty and singleton
   formulas, decidability `BooleanFunction.DNFFormula.instDecidableIsOrthogonal`, and preservation
   under `BooleanFunction.DNFFormula.removeContradictoryTerms`.
3. **Unique-witness, indicator-sum, and additive weight identities**:
   `BooleanFunction.DNFFormula.IsOrthogonal.eval_eq_true_iff_existsUnique`,
   `BooleanFunction.DNFFormula.IsOrthogonal.sum_indicator_evalTerm_eq`,
   `BooleanFunction.DNFFormula.IsOrthogonal.sum_toReal_evalTerm_eq`,
   `BooleanFunction.DNFFormula.IsOrthogonal.sum_weight_eval_eq_sum_terms`, and the satisfying
   assignment count identity
   `BooleanFunction.DNFFormula.IsOrthogonal.card_filter_eval_eq_sum_card_filter_term`.
4. **Non-vacuity witnesses**: explicit two-term orthogonal and non-orthogonal DNF formulas on
   `Fin 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `BooleanFunction.Term.AreDisjoint`, `BooleanFunction.Term.areDisjoint_of_exists_opposite`,
  `BooleanFunction.Term.areDisjoint_iff_exists_opposite_of_hasDistinctVars`: semantic disjointness
  of conjunctive terms and its syntactic characterization by opposite literals.
* `BooleanFunction.DNFFormula.IsOrthogonal`, `BooleanFunction.DNFFormula.isOrthogonal_nil`,
  `BooleanFunction.DNFFormula.isOrthogonal_singleton`,
  `BooleanFunction.DNFFormula.instDecidableIsOrthogonal`: orthogonality of DNF formulas.
* `BooleanFunction.DNFFormula.IsOrthogonal.eval_eq_true_iff_existsUnique`,
  `BooleanFunction.DNFFormula.IsOrthogonal.sum_indicator_evalTerm_eq`,
  `BooleanFunction.DNFFormula.IsOrthogonal.sum_toReal_evalTerm_eq`,
  `BooleanFunction.DNFFormula.IsOrthogonal.sum_weight_eval_eq_sum_terms`,
  `BooleanFunction.DNFFormula.IsOrthogonal.card_filter_eval_eq_sum_card_filter_term`:
  unique-satisfaction, indicator-sum, weighted-sum, and cardinality identities for orthogonal DNF
  formulas.
-/

public section

namespace BooleanFunction

/-! ### Disjoint Conjunctive Terms -/

namespace Term

/-- Two conjunctive terms `T₁` and `T₂` over `Fin k` are disjoint if no Boolean assignment
`z : Fin k → Bool` satisfies both `T₁` and `T₂` simultaneously. -/
def AreDisjoint {k : ℕ} (T₁ T₂ : Finset (Literal k)) : Prop :=
  ∀ z : Fin k → Bool, ¬ (Term.eval T₁ z = true ∧ Term.eval T₂ z = true)

/-- Definitional formula for `BooleanFunction.Term.AreDisjoint`. -/
lemma areDisjoint_def {k : ℕ} (T₁ T₂ : Finset (Literal k)) :
    AreDisjoint T₁ T₂ = ∀ z : Fin k → Bool, ¬ (Term.eval T₁ z = true ∧ Term.eval T₂ z = true) := by
  rfl

/-- Characterization of `BooleanFunction.Term.AreDisjoint`. -/
@[simp]
lemma areDisjoint_iff {k : ℕ} {T₁ T₂ : Finset (Literal k)} :
    AreDisjoint T₁ T₂ ↔ ∀ z : Fin k → Bool, ¬ (Term.eval T₁ z = true ∧ Term.eval T₂ z = true) :=
  Iff.rfl

/-- Decidability of `BooleanFunction.Term.AreDisjoint`. -/
instance instDecidableAreDisjoint {k : ℕ} (T₁ T₂ : Finset (Literal k)) :
    Decidable (AreDisjoint T₁ T₂) :=
  decidable_of_iff (∀ z : Fin k → Bool, ¬ (Term.eval T₁ z = true ∧ Term.eval T₂ z = true))
    areDisjoint_iff.symm

/-- Disjointness of conjunctive terms is symmetric. -/
lemma AreDisjoint.symm {k : ℕ} {T₁ T₂ : Finset (Literal k)} (h : AreDisjoint T₁ T₂) :
    AreDisjoint T₂ T₁ :=
  fun z ⟨h₂, h₁⟩ ↦ h z ⟨h₁, h₂⟩

/-- If `T₁` and `T₂` are disjoint and `T₁` evaluates to `true` at `z`, then `T₂` evaluates to
`false` at `z`. -/
lemma AreDisjoint.eval_eq_false_of_eval_eq_true {k : ℕ} {T₁ T₂ : Finset (Literal k)}
    (h : AreDisjoint T₁ T₂) {z : Fin k → Bool} (h₁ : Term.eval T₁ z = true) :
    Term.eval T₂ z = false := by
  cases h₂ : Term.eval T₂ z with
  | false => rfl
  | true => exact absurd ⟨h₁, h₂⟩ (h z)

/-- A term with a contradictory pair of literals is disjoint from every term. -/
lemma areDisjoint_of_hasContradictoryPair_left {k : ℕ} {T₁ T₂ : Finset (Literal k)}
    (h : HasContradictoryPair T₁) : AreDisjoint T₁ T₂ := by
  intro z ⟨h₁, _⟩
  rw [eval_eq_false_of_hasContradictoryPair h z] at h₁
  exact Bool.false_ne_true h₁

/-- Every term is disjoint from a term containing a contradictory pair of literals. -/
lemma areDisjoint_of_hasContradictoryPair_right {k : ℕ} {T₁ T₂ : Finset (Literal k)}
    (h : HasContradictoryPair T₂) : AreDisjoint T₁ T₂ :=
  (areDisjoint_of_hasContradictoryPair_left h).symm

/-- If `T₁` contains a literal whose negation belongs to `T₂`, then `T₁` and `T₂` are disjoint. -/
lemma areDisjoint_of_exists_opposite {k : ℕ} {T₁ T₂ : Finset (Literal k)}
    (h : ∃ l ∈ T₁, l.negate ∈ T₂) : AreDisjoint T₁ T₂ := by
  rcases h with ⟨l, hl₁, hl₂⟩
  intro z ⟨h₁, h₂⟩
  have hev₁ : l.eval z = true := (eval_eq_true_iff T₁ z).mp h₁ l hl₁
  have hev₂ : l.negate.eval z = true := (eval_eq_true_iff T₂ z).mp h₂ l.negate hl₂
  rw [Literal.eval_negate, hev₁] at hev₂
  exact Bool.false_ne_true hev₂

/-- Two terms with distinct variables are semantically disjoint if and only if they contain
opposite literals on some shared variable. -/
theorem areDisjoint_iff_exists_opposite_of_hasDistinctVars {k : ℕ} {T₁ T₂ : Finset (Literal k)}
    (h₁ : HasDistinctVars T₁) (h₂ : HasDistinctVars T₂) :
    AreDisjoint T₁ T₂ ↔
      ∃ l₁ ∈ T₁, ∃ l₂ ∈ T₂, l₁.var = l₂.var ∧ l₁.polarity ≠ l₂.polarity := by
  constructor
  · intro hdisj
    by_contra hno
    push Not at hno
    let z : Fin k → Bool := fun j ↦ decide (Literal.mk j true ∈ T₁ ∪ T₂)
    have hsat : ∀ l ∈ T₁ ∪ T₂, l.eval z = true := by
      intro l hl
      rw [Literal.eval_eq_true_iff]
      cases hpol : l.polarity with
      | true =>
        have hmk : Literal.mk l.var true ∈ T₁ ∪ T₂ := by
          have hl_eq : Literal.mk l.var true = l := by
            cases l
            simp only at hpol
            subst hpol
            rfl
          rwa [hl_eq]
        exact decide_eq_true hmk
      | false =>
        have hnotmem : Literal.mk l.var true ∉ T₁ ∪ T₂ := by
          intro hmk
          rcases Finset.mem_union.mp hl with hl₁ | hl₂ <;>
            rcases Finset.mem_union.mp hmk with hm₁ | hm₂
          · have heq := (hasDistinctVars_iff T₁).mp h₁ l hl₁ ⟨l.var, true⟩ hm₁ rfl
            have hpol' : l.polarity = true := congrArg Literal.polarity heq
            rw [hpol] at hpol'
            exact Bool.false_ne_true hpol'
          · have hpol' := hno l hl₁ ⟨l.var, true⟩ hm₂ rfl
            rw [hpol] at hpol'
            exact Bool.false_ne_true hpol'
          · have hpol' := hno ⟨l.var, true⟩ hm₁ l hl₂ rfl
            rw [hpol] at hpol'
            exact Bool.false_ne_true hpol'.symm
          · have heq := (hasDistinctVars_iff T₂).mp h₂ l hl₂ ⟨l.var, true⟩ hm₂ rfl
            have hpol' : l.polarity = true := congrArg Literal.polarity heq
            rw [hpol] at hpol'
            exact Bool.false_ne_true hpol'
        exact decide_eq_false hnotmem
    have hT₁ : Term.eval T₁ z = true :=
      (eval_eq_true_iff T₁ z).mpr fun l hl ↦ hsat l (Finset.mem_union_left T₂ hl)
    have hT₂ : Term.eval T₂ z = true :=
      (eval_eq_true_iff T₂ z).mpr fun l hl ↦ hsat l (Finset.mem_union_right T₁ hl)
    exact hdisj z ⟨hT₁, hT₂⟩
  · rintro ⟨l₁, hl₁, l₂, hl₂, hvar, hpol⟩
    apply areDisjoint_of_exists_opposite
    refine ⟨l₁, hl₁, ?_⟩
    have hneg : l₁.negate = l₂ := by
      apply Literal.ext
      · rw [Literal.var_negate, hvar]
      · rw [Literal.polarity_negate]
        cases hp₁ : l₁.polarity <;> cases hp₂ : l₂.polarity <;> simp_all
    rwa [hneg]

end Term

/-! ### Orthogonal DNF Formulas -/

namespace DNFFormula

/-- A DNF formula `D` is orthogonal (mutually exclusive) if every pair of distinct term indices
`i ≠ j` corresponds to semantically disjoint conjunctive terms. -/
def IsOrthogonal {k : ℕ} (D : DNFFormula k) : Prop :=
  ∀ (i j : Fin D.terms.length), i ≠ j → Term.AreDisjoint D.terms[i] D.terms[j]

/-- Definitional formula for `BooleanFunction.DNFFormula.IsOrthogonal`. -/
lemma isOrthogonal_def {k : ℕ} (D : DNFFormula k) :
    D.IsOrthogonal =
      ∀ (i j : Fin D.terms.length), i ≠ j → Term.AreDisjoint D.terms[i] D.terms[j] := by
  rfl

/-- Characterization of `BooleanFunction.DNFFormula.IsOrthogonal`. -/
@[simp]
lemma isOrthogonal_iff {k : ℕ} {D : DNFFormula k} :
    D.IsOrthogonal ↔
      ∀ (i j : Fin D.terms.length), i ≠ j → Term.AreDisjoint D.terms[i] D.terms[j] :=
  Iff.rfl

/-- The empty DNF formula is orthogonal. -/
lemma isOrthogonal_nil {k : ℕ} : (⟨[]⟩ : DNFFormula k).IsOrthogonal := by
  intro i
  exact Fin.elim0 i

/-- Every single-term DNF formula is orthogonal. -/
lemma isOrthogonal_singleton {k : ℕ} (T : Finset (Literal k)) :
    (⟨[T]⟩ : DNFFormula k).IsOrthogonal := by
  intro i j hij
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  exact absurd (Fin.ext (by omega)) hij

/-- Decidability of `BooleanFunction.DNFFormula.IsOrthogonal`. -/
instance instDecidableIsOrthogonal {k : ℕ} (D : DNFFormula k) : Decidable D.IsOrthogonal :=
  decidable_of_iff
    (∀ (i j : Fin D.terms.length), i ≠ j → Term.AreDisjoint D.terms[i] D.terms[j])
    isOrthogonal_iff.symm

/-- Deleting contradictory terms preserves orthogonality of a DNF formula. -/
lemma IsOrthogonal.removeContradictoryTerms {k : ℕ} {D : DNFFormula k} (h : D.IsOrthogonal) :
    D.removeContradictoryTerms.IsOrthogonal := by
  have hpw : D.terms.Pairwise Term.AreDisjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq ↦ Nat.ne_of_lt hij (congrArg Fin.val heq))
  have hpw' : D.removeContradictoryTerms.terms.Pairwise Term.AreDisjoint := by
    rw [terms_removeContradictoryTerms]
    exact hpw.filter _
  rw [isOrthogonal_iff]
  intro i j hij
  have hlt_or : i.val < j.val ∨ j.val < i.val :=
    Nat.lt_or_gt_of_ne (fun heq ↦ hij (Fin.ext heq))
  rw [List.pairwise_iff_getElem] at hpw'
  rcases hlt_or with hlt | hgt
  · exact hpw' i.val j.val i.isLt j.isLt hlt
  · exact (hpw' j.val i.val j.isLt i.isLt hgt).symm

/-! ### Unique-Witness, Indicator-Sum, and Weighted-Sum Identities -/

/-- An orthogonal DNF formula evaluates to `true` on `z` if and only if a unique term index `i`
evaluates to `true` on `z`. -/
theorem IsOrthogonal.eval_eq_true_iff_existsUnique {k : ℕ} {D : DNFFormula k} (h : D.IsOrthogonal)
    (z : Fin k → Bool) :
    D.eval z = true ↔ ∃! i : Fin D.terms.length, Term.eval D.terms[i] z = true := by
  constructor
  · intro hev
    rw [eval_eq_true_iff] at hev
    rcases hev with ⟨T, hTmem, hTev⟩
    rcases List.mem_iff_getElem.mp hTmem with ⟨m, hm, rfl⟩
    refine ⟨⟨m, hm⟩, hTev, fun j hj ↦ ?_⟩
    by_contra hne
    exact h j ⟨m, hm⟩ hne z ⟨hj, hTev⟩
  · rintro ⟨i, hi, _⟩
    rw [eval_eq_true_iff]
    exact ⟨D.terms[i], List.getElem_mem i.isLt, hi⟩

/-- For an orthogonal DNF formula, the sum of real 0–1 term indicators at `z` equals the real 0–1
indicator of `D.eval z = true`. -/
theorem IsOrthogonal.sum_indicator_evalTerm_eq {k : ℕ} {D : DNFFormula k} (h : D.IsOrthogonal)
    (z : Fin k → Bool) :
    (∑ i : Fin D.terms.length, if Term.eval D.terms[i] z = true then (1 : ℝ) else 0) =
      if D.eval z = true then 1 else 0 := by
  split_ifs with hD
  · rcases (h.eval_eq_true_iff_existsUnique z).mp hD with ⟨i₀, hi₀, huniq⟩
    rw [Finset.sum_eq_single i₀]
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hi₀ hnot
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun hjtrue ↦ absurd (huniq j hjtrue) hj
    · intro hi₀mem
      exact absurd (Finset.mem_univ i₀) hi₀mem
  · apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right_iff.mpr fun hitrue ↦
      False.elim (hD ((h.eval_eq_true_iff_existsUnique z).mpr
        ⟨i, hitrue, fun j hj ↦ by
          by_contra hne
          exact h j i hne z ⟨hj, hitrue⟩⟩))

/-- For an orthogonal DNF formula, the real encoding `(D.eval z).toReal` equals the sum of the
real encodings `(Term.eval D.terms[i] z).toReal` over all terms. -/
theorem IsOrthogonal.sum_toReal_evalTerm_eq {k : ℕ} {D : DNFFormula k} (h : D.IsOrthogonal)
    (z : Fin k → Bool) :
    (∑ i : Fin D.terms.length, (Term.eval D.terms[i] z).toReal) = (D.eval z).toReal := by
  have hterm : ∀ i : Fin D.terms.length,
      (Term.eval D.terms[i] z).toReal = if Term.eval D.terms[i] z = true then (1 : ℝ) else 0 := by
    intro i
    cases Term.eval D.terms[i] z <;> simp
  have hD : (D.eval z).toReal = if D.eval z = true then (1 : ℝ) else 0 := by
    cases D.eval z <;> simp
  simp_rw [hterm, hD]
  exact h.sum_indicator_evalTerm_eq z

/-- For an orthogonal DNF formula and any real-valued weight `μ` on the Boolean hypercube, the total
weight of satisfying assignments of `D` equals the sum over all terms of the weights of assignments
satisfying each term. -/
theorem IsOrthogonal.sum_weight_eval_eq_sum_terms {k : ℕ} {D : DNFFormula k} (h : D.IsOrthogonal)
    (μ : (Fin k → Bool) → ℝ) :
    (∑ z with D.eval z = true, μ z) =
      ∑ i : Fin D.terms.length, ∑ z with Term.eval D.terms[i] z = true, μ z := by
  calc
    (∑ z with D.eval z = true, μ z) =
        ∑ z : Fin k → Bool, (if D.eval z = true then (1 : ℝ) else 0) * μ z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    _ = ∑ z : Fin k → Bool,
          (∑ i : Fin D.terms.length,
            if Term.eval D.terms[i] z = true then (1 : ℝ) else 0) * μ z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [h.sum_indicator_evalTerm_eq z]
    _ = ∑ z : Fin k → Bool, ∑ i : Fin D.terms.length,
          (if Term.eval D.terms[i] z = true then (1 : ℝ) else 0) * μ z := by
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : Fin D.terms.length, ∑ z : Fin k → Bool,
          (if Term.eval D.terms[i] z = true then (1 : ℝ) else 0) * μ z :=
      Finset.sum_comm
    _ = ∑ i : Fin D.terms.length, ∑ z with Term.eval D.terms[i] z = true, μ z := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp

/-- For an orthogonal DNF formula, the number of satisfying assignments equals the sum of the
numbers of satisfying assignments of its individual terms. -/
theorem IsOrthogonal.card_filter_eval_eq_sum_card_filter_term {k : ℕ} {D : DNFFormula k}
    (h : D.IsOrthogonal) :
    (Finset.univ.filter (fun z : Fin k → Bool ↦ D.eval z = true)).card =
      ∑ i : Fin D.terms.length,
        (Finset.univ.filter (fun z : Fin k → Bool ↦ Term.eval D.terms[i] z = true)).card := by
  have hreal := h.sum_weight_eval_eq_sum_terms (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hreal
  exact_mod_cast hreal

/-! ### Concrete Non-Vacuity Witnesses -/

/-- An explicit orthogonal two-term DNF formula on `Fin 2`, namely `(x₀) ∨ (¬x₀ ∧ x₁)`. -/
def orthogonalTwoTermFinTwo : DNFFormula 2 :=
  ⟨[{Literal.mk 0 true}, {Literal.mk 0 false, Literal.mk 1 true}]⟩

/-- Definitional formula for `BooleanFunction.DNFFormula.orthogonalTwoTermFinTwo`. -/
lemma orthogonalTwoTermFinTwo_def :
    orthogonalTwoTermFinTwo =
      ⟨[{Literal.mk 0 true}, {Literal.mk 0 false, Literal.mk 1 true}]⟩ := by
  rfl

/-- `orthogonalTwoTermFinTwo` has size 2. -/
@[simp]
lemma size_orthogonalTwoTermFinTwo : orthogonalTwoTermFinTwo.size = 2 := by
  rfl

/-- `orthogonalTwoTermFinTwo` is orthogonal. -/
theorem isOrthogonal_orthogonalTwoTermFinTwo : orthogonalTwoTermFinTwo.IsOrthogonal := by
  rw [orthogonalTwoTermFinTwo_def]
  decide

/-- An explicit non-orthogonal two-term DNF formula on `Fin 2`, namely `(x₀) ∨ (x₁)`. -/
def nonOrthogonalTwoTermFinTwo : DNFFormula 2 :=
  ⟨[{Literal.mk 0 true}, {Literal.mk 1 true}]⟩

/-- Definitional formula for `BooleanFunction.DNFFormula.nonOrthogonalTwoTermFinTwo`. -/
lemma nonOrthogonalTwoTermFinTwo_def :
    nonOrthogonalTwoTermFinTwo = ⟨[{Literal.mk 0 true}, {Literal.mk 1 true}]⟩ := by
  rfl

/-- `nonOrthogonalTwoTermFinTwo` has size 2. -/
@[simp]
lemma size_nonOrthogonalTwoTermFinTwo : nonOrthogonalTwoTermFinTwo.size = 2 := by
  rfl

/-- `nonOrthogonalTwoTermFinTwo` is not orthogonal (both terms hold on the all-true assignment). -/
theorem not_isOrthogonal_nonOrthogonalTwoTermFinTwo :
    ¬ nonOrthogonalTwoTermFinTwo.IsOrthogonal := by
  rw [nonOrthogonalTwoTermFinTwo_def]
  decide

/-- Non-vacuity witness: there exists an orthogonal DNF formula of size 2 on `Fin 2`. -/
theorem exists_isOrthogonal_two_terms_fin_two :
    ∃ D : DNFFormula 2, D.size = 2 ∧ D.IsOrthogonal :=
  ⟨orthogonalTwoTermFinTwo, size_orthogonalTwoTermFinTwo, isOrthogonal_orthogonalTwoTermFinTwo⟩

/-- Separation witness: there exists a non-orthogonal DNF formula of size 2 on `Fin 2`. -/
theorem exists_not_isOrthogonal_two_terms_fin_two :
    ∃ D : DNFFormula 2, D.size = 2 ∧ ¬ D.IsOrthogonal :=
  ⟨nonOrthogonalTwoTermFinTwo, size_nonOrthogonalTwoTermFinTwo,
    not_isOrthogonal_nonOrthogonalTwoTermFinTwo⟩

end DNFFormula

end BooleanFunction
