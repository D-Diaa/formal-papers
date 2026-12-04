/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ProofComplexity.QBF

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Propositional Pigeonhole Principle CNF Formulas

This module defines the propositional pigeonhole principle CNF formula `ProofComplexity.phpCNF m n`
over `m * n` Boolean variables asserting that `m` pigeons can be placed injectively into `n` holes,
proves that every clause in `phpCNF m n` is non-tautological, proves that `phpCNF (n + 1) n` is
unsatisfiable for every `n : ℕ`, and proves that `phpCNF m n` is satisfiable whenever `m ≤ n`, all
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProofComplexity.phpVar`: maps a pigeon-hole pair `(i, j) : Fin m × Fin n` to a variable index
  in `Fin (m * n)`.
* `ProofComplexity.phpPigeonClause`: the positive clause requiring pigeon `i` to occupy at least
  one hole.
* `ProofComplexity.phpHoleClause`: the binary negative clause forbidding pigeons `i₁` and `i₂`
  from occupying the same hole `j`.
* `ProofComplexity.phpCNF`: the propositional pigeonhole principle CNF on `m * n` variables.

## Main results

* `ProofComplexity.phpVar_injective`: injectivity of `ProofComplexity.phpVar`.
* `ProofComplexity.not_isTautological_phpPigeonClause`,
  `ProofComplexity.not_isTautological_phpHoleClause`,
  `ProofComplexity.not_isTautological_mem_phpCNF`: non-tautologicality of all pigeon, hole, and
  `phpCNF` clauses.
* `ProofComplexity.phpCNF_isUnsatisfiable`: `phpCNF (n + 1) n` is unsatisfiable for every `n : ℕ`.
* `ProofComplexity.phpCNF_isSatisfiable_of_le`: `phpCNF m n` is satisfiable whenever `m ≤ n`.

## References

* S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  J. Symbolic Logic **44** (1979), no. 1, 36–50, doi:10.2307/2273702.
* A. Haken, *The intractability of resolution*, Theoret. Comput. Sci. **39** (1985), 297–308,
  doi:10.1016/0304-3975(85)90144-6.
* S. R. Buss, *Polynomial size proofs of the propositional pigeonhole principle*,
  J. Symbolic Logic **52** (1987), no. 4, 916–927, doi:10.2307/2273826.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Cambridge University Press, 1995, ISBN 978-0-521-45205-2.
* J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019,
  doi:10.1017/9781108242066, ISBN 978-1-108-41684-9.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, ISBN 978-0-521-42426-4.

## Tags

pigeonhole principle, propositional proof complexity, CNF, unsatisfiability
-/

public section

namespace ProofComplexity

open BooleanFunction PaperLib.ProofComplexity

/-- Variable index in `Fin (m * n)` corresponding to pigeon `i : Fin m` and hole `j : Fin n`. -/
@[expose] def phpVar (m n : ℕ) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  finProdFinEquiv (i, j)

/-- Definitional unfolding of `ProofComplexity.phpVar`. -/
theorem phpVar_def (m n : ℕ) (i : Fin m) (j : Fin n) :
    phpVar m n i j = finProdFinEquiv (i, j) := rfl

/-- Injectivity of `ProofComplexity.phpVar`. -/
theorem phpVar_injective (m n : ℕ) :
    Function.Injective (fun p : Fin m × Fin n ↦ phpVar m n p.1 p.2) :=
  finProdFinEquiv.injective

/-- Equality characterization for `ProofComplexity.phpVar`. -/
@[simp, grind =] theorem phpVar_eq_iff {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    phpVar m n i₁ j₁ = phpVar m n i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  simp [phpVar]

/-- Positive clause asserting that pigeon `i : Fin m` is placed in at least one hole `j : Fin n`. -/
@[expose] def phpPigeonClause (m n : ℕ) (i : Fin m) : Clause (m * n) :=
  Finset.univ.image fun j : Fin n ↦ Literal.mk (phpVar m n i j) true

/-- Definitional unfolding of `ProofComplexity.phpPigeonClause`. -/
theorem phpPigeonClause_def (m n : ℕ) (i : Fin m) :
    phpPigeonClause m n i =
      Finset.univ.image fun j : Fin n ↦ Literal.mk (phpVar m n i j) true := rfl

/-- Membership characterization for `ProofComplexity.phpPigeonClause`. -/
@[simp, grind =] theorem mem_phpPigeonClause_iff {m n : ℕ} {i : Fin m}
    {l : Literal (m * n)} :
    l ∈ phpPigeonClause m n i ↔ ∃ j : Fin n, l = Literal.mk (phpVar m n i j) true := by
  simp [phpPigeonClause, eq_comm]

/-- No pigeon clause is tautological. -/
theorem not_isTautological_phpPigeonClause (m n : ℕ) (i : Fin m) :
    ¬ (phpPigeonClause m n i).IsTautological := by
  rintro ⟨v, _, hn⟩
  obtain ⟨j, hj⟩ := mem_phpPigeonClause_iff.mp hn
  exact Bool.noConfusion (congrArg Literal.polarity hj)

/-- Binary negative clause forbidding distinct pigeons `i₁, i₂` from sharing hole `j`. -/
@[expose] def phpHoleClause (m n : ℕ) (i₁ i₂ : Fin m) (j : Fin n) : Clause (m * n) :=
  {Literal.mk (phpVar m n i₁ j) false, Literal.mk (phpVar m n i₂ j) false}

/-- Definitional unfolding of `ProofComplexity.phpHoleClause`. -/
theorem phpHoleClause_def (m n : ℕ) (i₁ i₂ : Fin m) (j : Fin n) :
    phpHoleClause m n i₁ i₂ j =
      {Literal.mk (phpVar m n i₁ j) false, Literal.mk (phpVar m n i₂ j) false} := rfl

/-- Membership characterization for `ProofComplexity.phpHoleClause`. -/
@[simp, grind =] theorem mem_phpHoleClause_iff {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n}
    {l : Literal (m * n)} :
    l ∈ phpHoleClause m n i₁ i₂ j ↔
      l = Literal.mk (phpVar m n i₁ j) false ∨ l = Literal.mk (phpVar m n i₂ j) false := by
  simp [phpHoleClause_def]

/-- No hole clause is tautological. -/
theorem not_isTautological_phpHoleClause (m n : ℕ) (i₁ i₂ : Fin m) (j : Fin n) :
    ¬ (phpHoleClause m n i₁ i₂ j).IsTautological := by
  rintro ⟨v, hp, _⟩
  rcases mem_phpHoleClause_iff.mp hp with h | h <;>
    exact Bool.noConfusion (congrArg Literal.polarity h)

/-- The propositional pigeonhole principle CNF `PHP_n^m` on `m * n` variables. -/
@[expose] def phpCNF (m n : ℕ) : CNF (m * n) :=
  (Finset.univ.image (phpPigeonClause m n)) ∪
    ((Finset.univ.product Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).biUnion
      fun p ↦ Finset.univ.image (phpHoleClause m n p.1 p.2)

/-- Definitional unfolding of `ProofComplexity.phpCNF`. -/
theorem phpCNF_def (m n : ℕ) :
    phpCNF m n =
      (Finset.univ.image (phpPigeonClause m n)) ∪
        ((Finset.univ.product Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).biUnion
          fun p ↦ Finset.univ.image (phpHoleClause m n p.1 p.2) := rfl

/-- Membership characterization for `ProofComplexity.phpCNF`. -/
@[simp, grind =] theorem mem_phpCNF_iff {m n : ℕ} {C : Clause (m * n)} :
    C ∈ phpCNF m n ↔
      (∃ i : Fin m, C = phpPigeonClause m n i) ∨
        ∃ i₁ i₂ : Fin m, ∃ j : Fin n, i₁ ≠ i₂ ∧ C = phpHoleClause m n i₁ i₂ j := by
  rw [phpCNF_def, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨⟨i₁, i₂⟩, hp, hj⟩)
    · exact Or.inl ⟨i, rfl⟩
    · rw [Finset.mem_filter] at hp
      rw [Finset.mem_image] at hj
      obtain ⟨j, _, rfl⟩ := hj
      exact Or.inr ⟨i₁, i₂, j, hp.2, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩)
    · exact Or.inl ⟨i, Finset.mem_univ i, rfl⟩
    · refine Or.inr ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i₁, Finset.mem_univ i₂⟩, hne⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-- Every clause in `phpCNF m n` is non-tautological. -/
theorem not_isTautological_mem_phpCNF {m n : ℕ} {C : Clause (m * n)} (hC : C ∈ phpCNF m n) :
    ¬ C.IsTautological := by
  rcases mem_phpCNF_iff.mp hC with ⟨i, rfl⟩ | ⟨i₁, i₂, j, _, rfl⟩
  · exact not_isTautological_phpPigeonClause m n i
  · exact not_isTautological_phpHoleClause m n i₁ i₂ j

/-- The propositional pigeonhole principle `PHP_n^{n+1}` is unsatisfiable for every `n : ℕ`. -/
theorem phpCNF_isUnsatisfiable (n : ℕ) : (phpCNF (n + 1) n).IsUnsatisfiable := by
  rintro ⟨σ, hσ⟩
  have hpig : ∀ i : Fin (n + 1), ∃ j : Fin n, σ (phpVar (n + 1) n i j) = true := by
    intro i
    have hi := hσ (phpPigeonClause (n + 1) n i) (mem_phpCNF_iff.mpr (Or.inl ⟨i, rfl⟩))
    obtain ⟨l, hl, hval⟩ := evalClause_eq_true_iff.mp hi
    obtain ⟨j, rfl⟩ := mem_phpPigeonClause_iff.mp hl
    exact ⟨j, by simpa using hval⟩
  choose f hf using hpig
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hhole := hσ (phpHoleClause (n + 1) n i₁ i₂ (f i₁))
    (mem_phpCNF_iff.mpr (Or.inr ⟨i₁, i₂, f i₁, hne, rfl⟩))
  obtain ⟨l, hl, hval⟩ := evalClause_eq_true_iff.mp hhole
  rcases mem_phpHoleClause_iff.mp hl with rfl | rfl
  · simp [hf i₁] at hval
  · rw [heq] at hval
    simp [hf i₂] at hval

/-- Whenever `m ≤ n`, `phpCNF m n` is satisfiable via the diagonal placement `i ↦ i`. -/
theorem phpCNF_isSatisfiable_of_le {m n : ℕ} (hmn : m ≤ n) : (phpCNF m n).IsSatisfiable := by
  refine ⟨fun v ↦ let p := finProdFinEquiv.symm v; decide (p.1.1 = p.2.1), fun C hC ↦ ?_⟩
  rcases mem_phpCNF_iff.mp hC with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩
  · refine evalClause_eq_true_iff.mpr ⟨Literal.mk (phpVar m n i ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) true,
      mem_phpPigeonClause_iff.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hmn⟩, rfl⟩, ?_⟩
    rw [Literal.eval_mk_true, phpVar_def, finProdFinEquiv.symm_apply_apply]
    exact decide_eq_true rfl
  · by_cases h1 : i₁.1 = j.1
    · refine evalClause_eq_true_iff.mpr ⟨Literal.mk (phpVar m n i₂ j) false,
        mem_phpHoleClause_iff.mpr (Or.inr rfl), ?_⟩
      have h2 : i₂.1 ≠ j.1 := fun h2 ↦ hne (Fin.ext (h1.trans h2.symm))
      rw [Literal.eval_mk_false, phpVar_def, finProdFinEquiv.symm_apply_apply]
      simp [h2]
    · refine evalClause_eq_true_iff.mpr ⟨Literal.mk (phpVar m n i₁ j) false,
        mem_phpHoleClause_iff.mpr (Or.inl rfl), ?_⟩
      rw [Literal.eval_mk_false, phpVar_def, finProdFinEquiv.symm_apply_apply]
      simp [h1]

end ProofComplexity
