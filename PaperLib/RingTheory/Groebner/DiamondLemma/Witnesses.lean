module

public import PaperLib.RingTheory.Groebner.DiamondLemma.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

import PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Weyl Algebra Normal Basis and Non-Confluent Separation Witnesses

This module instantiates Bergman's Diamond Lemma
(`PaperLib.RingTheory.Groebner.DiamondLemma.Basic`) and the quotient normal-word basis
(`PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis`) on two canonical examples over
`FreeMonoid.DegLex`:

1. **First Weyl algebra normal basis**: normal-ordered monomial basis `{x^m y^n}` for the first
   Weyl relation `y * x ↦ x * y + 1` on `FreeMonoid Bool` over any commutative ring `R`, with
   nontriviality over any nontrivial commutative ring `R` (`MonoidAlgebra.weylQuotientBasis`,
   `MonoidAlgebra.nontrivial_quotient_weylRule`).
2. **Non-confluent separation witness**: the compatible well-ordered system `{x^3 ↦ 0, x^2 ↦ 1}`
   on `FreeMonoid Unit` failing `IsInclusionResolvable` and `IsReductionUnique` over any nontrivial
   commutative ring `R` (`MonoidAlgebra.not_isInclusionResolvable_nonConfluent`,
   `MonoidAlgebra.not_isReductionUnique_nonConfluent_cube`).

## Main declarations

- `MonoidAlgebra.weylRuleWord`, `MonoidAlgebra.weylRuleRhs`,
  `MonoidAlgebra.isIrreducibleWord_weylRuleWord_iff`,
  `MonoidAlgebra.isCompatibleSemigroupOrder_weylRule`,
  `MonoidAlgebra.isOverlapResolvable_weylRule`, `MonoidAlgebra.isInclusionResolvable_weylRule`,
  `MonoidAlgebra.isReductionUnique_weylRule`, `MonoidAlgebra.isCompl_weylRule`,
  `MonoidAlgebra.weylQuotientBasis`, `MonoidAlgebra.weylQuotientBasis_apply`,
  `MonoidAlgebra.nontrivial_quotient_weylRule`: first Weyl algebra normal-ordered monomial basis
  and nontriviality witness.
- `MonoidAlgebra.nonConfluentWord`, `MonoidAlgebra.nonConfluentRhs`,
  `MonoidAlgebra.isCompatibleSemigroupOrder_nonConfluent`,
  `MonoidAlgebra.not_isInclusionResolvable_nonConfluent`,
  `MonoidAlgebra.not_isReductionUnique_nonConfluent_cube`: compatible well-ordered non-confluent
  separation witness.
-/

public section

noncomputable section

namespace MonoidAlgebra

section WeylAndSeparation

open scoped FreeMonoid.DegLex

/-- Left-hand rule word $y x$ (`of true * of false`, with $x = \mathrm{false} < \mathrm{true} = y$)
for the first Weyl algebra $A_1(R) = R\langle x, y \rangle / (y x - x y - 1)$. -/
@[expose]
def weylRuleWord : Unit → FreeMonoid Bool :=
  fun _ ↦ FreeMonoid.of true * FreeMonoid.of false

/-- Definitional unfolding of `MonoidAlgebra.weylRuleWord`. -/
lemma weylRuleWord_def :
    weylRuleWord = fun _ ↦ FreeMonoid.of true * FreeMonoid.of false := by
  rfl

/-- Evaluation of `MonoidAlgebra.weylRuleWord` at `u : Unit`. -/
@[simp, grind =]
lemma weylRuleWord_apply (u : Unit) :
    weylRuleWord u = FreeMonoid.of true * FreeMonoid.of false := by
  rfl

/-- Right-hand side $x y + 1$ for the first Weyl algebra reduction rule $y x \mapsto x y + 1$. -/
@[expose]
def weylRuleRhs (R : Type*) [CommSemiring R] : Unit → MonoidAlgebra R (FreeMonoid Bool) :=
  fun _ ↦ single (FreeMonoid.of false * FreeMonoid.of true) 1 + 1

/-- Definitional unfolding of `MonoidAlgebra.weylRuleRhs`. -/
lemma weylRuleRhs_def (R : Type*) [CommSemiring R] :
    weylRuleRhs R = fun _ ↦ single (FreeMonoid.of false * FreeMonoid.of true) 1 + 1 := by
  rfl

/-- Evaluation of `MonoidAlgebra.weylRuleRhs` at `u : Unit`. -/
@[simp, grind =]
lemma weylRuleRhs_apply (R : Type*) [CommSemiring R] (u : Unit) :
    weylRuleRhs R u = single (FreeMonoid.of false * FreeMonoid.of true) 1 + 1 := by
  rfl

private lemma toList_of_pow {X : Type*} (x : X) :
    ∀ n : ℕ, (FreeMonoid.of x ^ n).toList = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_of_pow x n]
    rfl

private lemma replicate_false_append_true_ne_true_false :
    ∀ (m n : ℕ) (A C : List Bool),
      List.replicate m false ++ List.replicate n true ≠ A ++ [true, false] ++ C
  | 0, n, A, C, h => by
    simp only [List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append] at h
    have hmem : false ∈ List.replicate n true := by
      rw [h]
      exact List.mem_append_right A (List.mem_cons_of_mem true List.mem_cons_self)
    exact Bool.false_ne_true (List.eq_of_mem_replicate hmem)
  | m + 1, n, [], C, h => by simp [List.replicate_succ] at h
  | m + 1, n, _ :: A, C, h => by
    simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.cons.injEq] at h
    exact replicate_false_append_true_ne_true_false m n A C (by simpa [List.append_assoc] using h.2)

private lemma exists_replicate_of_forall_ne_true_false :
    ∀ (l : List Bool), (∀ A C : List Bool, l ≠ A ++ [true, false] ++ C) →
      ∃ m n : ℕ, l = List.replicate m false ++ List.replicate n true
  | [], _ => ⟨0, 0, rfl⟩
  | b :: l, h => by
    obtain ⟨m, n, hl⟩ := exists_replicate_of_forall_ne_true_false l fun A C hEq ↦
      h (b :: A) C (by simp [hEq])
    cases b with
    | false => exact ⟨m + 1, n, by simp [hl, List.replicate_succ]⟩
    | true =>
      cases m with
      | zero => exact ⟨0, n + 1, by simp [hl, List.replicate_zero, List.replicate_succ]⟩
      | succ m =>
        exact (h [] (List.replicate m false ++ List.replicate n true)
          (by simp [hl, List.replicate_succ])).elim

/-- A word $U \in \mathrm{FreeMonoid}\, \mathrm{Bool}$ is irreducible for the Weyl rule
$y x \mapsto x y + 1$ if and only if $U = x^m y^n$ for some $m, n \in \mathbb{N}$. -/
theorem isIrreducibleWord_weylRuleWord_iff {U : FreeMonoid Bool} :
    FreeMonoid.IsIrreducibleWord weylRuleWord U ↔
      ∃ m n : ℕ, U = FreeMonoid.of false ^ m * FreeMonoid.of true ^ n := by
  rw [FreeMonoid.isIrreducibleWord_iff]
  constructor
  · intro h
    obtain ⟨m, n, hl⟩ := exists_replicate_of_forall_ne_true_false U.toList fun A C hEq ↦
      h (FreeMonoid.ofList A) (FreeMonoid.ofList C) () (FreeMonoid.ext (by simpa using hEq))
    refine ⟨m, n, FreeMonoid.ext ?_⟩
    rw [FreeMonoid.toList_mul, toList_of_pow, toList_of_pow, hl]
  · rintro ⟨m, n, rfl⟩ A C _ hEq
    have hlist := congr_arg FreeMonoid.toList hEq
    simp only [FreeMonoid.toList_mul, toList_of_pow, weylRuleWord_apply,
      FreeMonoid.toList_of] at hlist
    exact replicate_false_append_true_ne_true_false m n A.toList C.toList
      (by simpa [List.append_assoc] using hlist)

/-- Under `FreeMonoid.DegLex Bool` ($x < y$), the Weyl rule $y x \mapsto x y + 1$ satisfies
`IsCompatibleSemigroupOrder` over any commutative semiring `R`. -/
theorem isCompatibleSemigroupOrder_weylRule (R : Type*) [CommSemiring R] :
    IsCompatibleSemigroupOrder weylRuleWord (weylRuleRhs R) := by
  rw [isCompatibleSemigroupOrder_iff]
  refine ⟨fun A B B' C h ↦ FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both A C h, fun _ U hU ↦ ?_⟩
  classical
  rw [weylRuleRhs_apply, one_def, coeff_add] at hU
  rcases Finset.mem_union.mp (Finsupp.support_add hU) with hU₁ | hU₂
  · obtain rfl : U = FreeMonoid.of false * FreeMonoid.of true :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hU₁)
    rw [weylRuleWord_apply, FreeMonoid.DegLex.freeMonoid_lt_iff]
    right
    exact ⟨rfl, List.Lex.rel Bool.false_lt_true⟩
  · obtain rfl : U = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hU₂)
    rw [weylRuleWord_apply, FreeMonoid.DegLex.freeMonoid_lt_iff]
    left
    decide

/-- All overlap ambiguities of the Weyl reduction rule $y x \mapsto x y + 1$ are vacuously
resolvable because $y x$ has distinct letters. -/
theorem isOverlapResolvable_weylRule (R : Type*) [CommSemiring R] :
    IsOverlapResolvable weylRuleWord (weylRuleRhs R) := by
  rw [isOverlapResolvable_iff]
  intro _ _ A B C hA hB _ hAB hBC
  have hAB_list : [true, false] = A.toList ++ B.toList := by
    simpa using congr_arg FreeMonoid.toList hAB
  have hBC_list : [true, false] = B.toList ++ C.toList := by
    simpa using congr_arg FreeMonoid.toList hBC
  match hA_eq : A.toList with
  | [] => exact (hA (FreeMonoid.ext hA_eq)).elim
  | [_] =>
    rw [hA_eq, List.singleton_append, List.cons.injEq] at hAB_list
    rw [← hAB_list.2, List.singleton_append, List.cons.injEq] at hBC_list
    exact (Bool.false_ne_true hBC_list.1.symm).elim
  | _ :: _ :: as =>
    have hlen := congr_arg List.length hAB_list
    rw [hA_eq] at hlen
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    have hB0 : B.toList = [] := List.length_eq_zero_iff.mp (by omega)
    exact (hB (FreeMonoid.ext hB0)).elim

/-- All inclusion ambiguities of the single Weyl reduction rule are vacuously resolvable. -/
theorem isInclusionResolvable_weylRule (R : Type*) [CommSemiring R] :
    IsInclusionResolvable weylRuleWord (weylRuleRhs R) :=
  isInclusionResolvable_iff.mpr fun i j _ _ hij ↦ (hij (Subsingleton.elim i j)).elim

/-- Every element of `MonoidAlgebra R (FreeMonoid Bool)` is reduction-unique under the Weyl rule
$y x \mapsto x y + 1$. -/
theorem isReductionUnique_weylRule {R : Type*} [CommRing R]
    (a : MonoidAlgebra R (FreeMonoid Bool)) :
    IsReductionUnique weylRuleWord (weylRuleRhs R) a :=
  (forall_isReductionUnique_iff_resolvable (isCompatibleSemigroupOrder_weylRule R)).mpr
    ⟨isOverlapResolvable_weylRule R, isInclusionResolvable_weylRule R⟩ a

/-- Direct-sum decomposition `MonoidAlgebra R (FreeMonoid Bool) =
irreducibleSubmodule R weylRuleWord ⊕ ruleSubmodule R weylRuleWord (weylRuleRhs R)` for the first
Weyl algebra over any commutative ring `R`. -/
theorem isCompl_weylRule (R : Type*) [CommRing R] :
    IsCompl (irreducibleSubmodule R weylRuleWord)
      (ruleSubmodule R weylRuleWord (weylRuleRhs R)) :=
  (isCompl_irreducibleSubmodule_ruleSubmodule_iff_resolvable
    (isCompatibleSemigroupOrder_weylRule R)).mpr
    ⟨isOverlapResolvable_weylRule R, isInclusionResolvable_weylRule R⟩

/-- Normal-ordered monomial `R`-basis `{x^m y^n}` of the first Weyl algebra quotient
`MonoidAlgebra R (FreeMonoid Bool) ⧸ ruleSubmodule R weylRuleWord (weylRuleRhs R)`. -/
def weylQuotientBasis (R : Type*) [CommRing R] :
    Module.Basis {U : FreeMonoid Bool // FreeMonoid.IsIrreducibleWord weylRuleWord U} R
      (MonoidAlgebra R (FreeMonoid Bool) ⧸ ruleSubmodule R weylRuleWord (weylRuleRhs R)) :=
  basisQuotientRuleSubmodule (isCompl_weylRule R)

/-- Evaluating `MonoidAlgebra.weylQuotientBasis` at an irreducible word `u` yields the quotient
coset of `single u.1 1`. -/
@[simp, grind =]
lemma weylQuotientBasis_apply (R : Type*) [CommRing R]
    (u : {U : FreeMonoid Bool // FreeMonoid.IsIrreducibleWord weylRuleWord U}) :
    weylQuotientBasis R u = Submodule.Quotient.mk (single u.1 1) :=
  basisQuotientRuleSubmodule_apply (isCompl_weylRule R) u

/-- Over any nontrivial commutative ring `R`, the first Weyl algebra quotient is nontrivial. -/
theorem nontrivial_quotient_weylRule (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial
      (MonoidAlgebra R (FreeMonoid Bool) ⧸ ruleSubmodule R weylRuleWord (weylRuleRhs R)) := by
  have h1 : FreeMonoid.IsIrreducibleWord weylRuleWord 1 :=
    isIrreducibleWord_weylRuleWord_iff.mpr ⟨0, 0, by simp⟩
  exact ⟨weylQuotientBasis R ⟨1, h1⟩, 0, (weylQuotientBasis R).ne_zero ⟨1, h1⟩⟩

/-- Left-hand rule words `false ↦ x^3` and `true ↦ x^2` on `FreeMonoid Unit` (`x = of ()`) for
the non-confluent separation system. -/
@[expose]
def nonConfluentWord : Bool → FreeMonoid Unit
  | false => FreeMonoid.of () ^ 3
  | true => FreeMonoid.of () ^ 2

/-- Definitional unfolding of `MonoidAlgebra.nonConfluentWord`. -/
lemma nonConfluentWord_def (b : Bool) :
    nonConfluentWord b = if b then FreeMonoid.of () ^ 2 else FreeMonoid.of () ^ 3 := by
  cases b <;> rfl

/-- Evaluation of `MonoidAlgebra.nonConfluentWord` at `false` (`x^3`). -/
@[simp, grind =]
lemma nonConfluentWord_false : nonConfluentWord false = FreeMonoid.of () ^ 3 := by rfl

/-- Evaluation of `MonoidAlgebra.nonConfluentWord` at `true` (`x^2`). -/
@[simp, grind =]
lemma nonConfluentWord_true : nonConfluentWord true = FreeMonoid.of () ^ 2 := by rfl

/-- Right-hand sides `false ↦ 0` and `true ↦ 1` for `{x^3 ↦ 0, x^2 ↦ 1}`. -/
@[expose]
def nonConfluentRhs (R : Type*) [CommSemiring R] : Bool → MonoidAlgebra R (FreeMonoid Unit)
  | false => 0
  | true => 1

/-- Definitional unfolding of `MonoidAlgebra.nonConfluentRhs`. -/
lemma nonConfluentRhs_def (R : Type*) [CommSemiring R] (b : Bool) :
    nonConfluentRhs R b = if b then 1 else 0 := by
  cases b <;> rfl

/-- Evaluation of `MonoidAlgebra.nonConfluentRhs` at `false` (`0`). -/
@[simp, grind =]
lemma nonConfluentRhs_false (R : Type*) [CommSemiring R] : nonConfluentRhs R false = 0 := by rfl

/-- Evaluation of `MonoidAlgebra.nonConfluentRhs` at `true` (`1`). -/
@[simp, grind =]
lemma nonConfluentRhs_true (R : Type*) [CommSemiring R] : nonConfluentRhs R true = 1 := by rfl

/-- Under `FreeMonoid.DegLex Unit`, the system `{x^3 ↦ 0, x^2 ↦ 1}` satisfies
`IsCompatibleSemigroupOrder` over any commutative semiring `R`. -/
theorem isCompatibleSemigroupOrder_nonConfluent (R : Type*) [CommSemiring R] :
    IsCompatibleSemigroupOrder nonConfluentWord (nonConfluentRhs R) := by
  rw [isCompatibleSemigroupOrder_iff]
  refine ⟨fun A B B' C h ↦ FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both A C h, fun b U hU ↦ ?_⟩
  cases b with
  | false => simp at hU
  | true =>
    rw [nonConfluentRhs_true, one_def] at hU
    obtain rfl : U = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hU)
    rw [nonConfluentWord_true, FreeMonoid.DegLex.freeMonoid_lt_iff]
    left
    rw [toList_of_pow]
    decide

private lemma isIrreducibleWord_nonConfluent_of :
    FreeMonoid.IsIrreducibleWord nonConfluentWord (FreeMonoid.of ()) := by
  rw [FreeMonoid.isIrreducibleWord_iff]
  intro A C b hEq
  have hlen := congr_arg (fun u : FreeMonoid Unit ↦ u.toList.length) hEq
  cases b <;>
    simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul,
      List.length_append, nonConfluentWord_false, nonConfluentWord_true, toList_of_pow,
      List.length_replicate] at hlen <;>
    omega

/-- Over any nontrivial commutative ring `R`, the compatible well-ordered system
`{x^3 ↦ 0, x^2 ↦ 1}` fails `IsInclusionResolvable`
(at the inclusion $x^3 = 1 \cdot x^2 \cdot x$). -/
theorem not_isInclusionResolvable_nonConfluent (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsInclusionResolvable nonConfluentWord (nonConfluentRhs R) := by
  intro hincl
  have hcube : nonConfluentWord false = 1 * nonConfluentWord true * FreeMonoid.of () := by
    simp [pow_succ, mul_assoc]
  obtain ⟨z, hz₀, hzx⟩ :=
    isInclusionResolvable_iff.mp hincl false true 1 (FreeMonoid.of ()) Bool.false_ne_true hcube
  rw [nonConfluentRhs_false] at hz₀
  have hz_eq_zero : z = 0 := eq_of_mem_irreducibleSubmodule_of_reducesTo (zero_mem _) hz₀
  have hprod : single (1 : FreeMonoid Unit) (1 : R) * nonConfluentRhs R true *
      single (FreeMonoid.of ()) 1 = single (FreeMonoid.of ()) 1 := by
    simp [← one_def]
  rw [hprod] at hzx
  have hx_irr : single (FreeMonoid.of ()) (1 : R) ∈ irreducibleSubmodule R nonConfluentWord :=
    single_mem_irreducibleSubmodule_of_isIrreducibleWord isIrreducibleWord_nonConfluent_of 1
  have hz_eq_x : z = single (FreeMonoid.of ()) 1 :=
    eq_of_mem_irreducibleSubmodule_of_reducesTo hx_irr hzx
  exact single_ne_zero.mpr one_ne_zero (hz_eq_x.symm.trans hz_eq_zero)

/-- Over any nontrivial commutative ring `R`, $x^3$ fails `IsReductionUnique` under
`{x^3 ↦ 0, x^2 ↦ 1}` since $x^3 \to 0$ and $x^3 = x^2 \cdot x \to x$ are distinct irreducible
normal forms. -/
theorem not_isReductionUnique_nonConfluent_cube (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsReductionUnique nonConfluentWord (nonConfluentRhs R)
        (single (FreeMonoid.of () ^ 3) (1 : R)) := by
  intro huniq
  have hred₀ : ReducesTo nonConfluentWord (nonConfluentRhs R)
      (single (FreeMonoid.of () ^ 3) 1) 0 := by
    have h := ReducesTo.elemReduce nonConfluentWord (nonConfluentRhs R) 1 false 1
      (single (1 * nonConfluentWord false * 1) 1)
    rw [elemReduce_single_eq, nonConfluentWord_false, nonConfluentRhs_false, mul_zero, zero_mul,
      smul_zero, one_mul, mul_one] at h
    exact h
  have hred_x : ReducesTo nonConfluentWord (nonConfluentRhs R)
      (single (FreeMonoid.of () ^ 3) 1) (single (FreeMonoid.of ()) 1) := by
    have h := ReducesTo.elemReduce nonConfluentWord (nonConfluentRhs R) 1 true (FreeMonoid.of ())
      (single (1 * nonConfluentWord true * FreeMonoid.of ()) 1)
    rw [elemReduce_single_eq, one_smul, nonConfluentWord_true, nonConfluentRhs_true,
      ← one_def, one_mul, one_mul, one_mul, ← pow_succ] at h
    exact h
  have hx_irr : single (FreeMonoid.of ()) (1 : R) ∈ irreducibleSubmodule R nonConfluentWord :=
    single_mem_irreducibleSubmodule_of_isIrreducibleWord isIrreducibleWord_nonConfluent_of 1
  have h0x : (0 : MonoidAlgebra R (FreeMonoid Unit)) = single (FreeMonoid.of ()) 1 :=
    (isReductionUnique_iff.mp huniq).unique ⟨zero_mem _, hred₀⟩ ⟨hx_irr, hred_x⟩
  exact single_ne_zero.mpr one_ne_zero h0x.symm

end WeylAndSeparation

end MonoidAlgebra

end
