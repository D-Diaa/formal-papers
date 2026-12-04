module

public import PaperLib.RingTheory.Groebner.DiamondLemma.Basic
public import PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis

/-!
# Free Associative Algebra Modulo a Square-Zero Generator via Bergman's Diamond Lemma

This module formalizes the free associative `R`-algebra on two generators `x, y` modulo the
single square-zero relation `x ^ 2 = 0`, modeled via the reduction system `false * false ↦ 0` on
`FreeMonoid Bool` (`false` representing `x` and `true` representing `y`):

1. **Reduction system and Diamond Lemma**: `MonoidAlgebra.squareZeroRuleWord` and
   `MonoidAlgebra.squareZeroRuleRhs` form a compatible, overlap-resolvable, and
   inclusion-resolvable reduction system with respect to the degree-lexicographic order on
   `FreeMonoid Bool`, yielding unique reduction (`MonoidAlgebra.isReductionUnique_squareZeroRule`)
   and the direct-sum decomposition
   `IsCompl (irreducibleSubmodule R squareZeroRuleWord) (ruleSubmodule R squareZeroRuleWord
   (squareZeroRuleRhs R))`.
2. **Quotient algebra and normal basis**: `FreeAlgebra.SquareZeroQuotient R` with generators
   `FreeAlgebra.SquareZeroQuotient.x`, `FreeAlgebra.SquareZeroQuotient.y`, the defining relation
   `FreeAlgebra.SquareZeroQuotient.x_sq`, and the free `R`-module basis
   `FreeAlgebra.SquareZeroQuotient.basis` indexed by words without adjacent `false` letters.

See `PaperLib.RingTheory.Groebner.DiamondLemma.SquareZeroUnits` for the unit-group
characterization, semiprimitivity, and modular specializations over fields.

## Main declarations

- `MonoidAlgebra.squareZeroRuleWord`, `MonoidAlgebra.squareZeroRuleRhs`: single-rule reduction
  system `false * false ↦ 0` on `FreeMonoid Bool`.
- `MonoidAlgebra.isCompatibleSemigroupOrder_squareZeroRule`,
  `MonoidAlgebra.isOverlapResolvable_squareZeroRule`,
  `MonoidAlgebra.isInclusionResolvable_squareZeroRule`,
  `MonoidAlgebra.isReductionUnique_squareZeroRule`,
  `MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_squareZeroRule`: Bergman's diamond
  lemma and direct-sum decomposition for `x ^ 2 = 0`.
- `MonoidAlgebra.isIrreducibleWord_squareZeroRule_iff`,
  `MonoidAlgebra.isIrreducibleWord_squareZeroRule_mul_iff`: combinatorial characterization of
  irreducible words and concatenation closure.
- `FreeAlgebra.SquareZeroQuotient`, `FreeAlgebra.SquareZeroQuotient.mkAlgHom`,
  `FreeAlgebra.SquareZeroQuotient.x`, `FreeAlgebra.SquareZeroQuotient.y`,
  `FreeAlgebra.SquareZeroQuotient.x_sq`, `FreeAlgebra.SquareZeroQuotient.basis`,
  `FreeAlgebra.SquareZeroQuotient.instNontrivial`: quotient algebra `R⟨x, y | x^2 = 0⟩`, normal
  basis, and nontriviality.
-/

public section

noncomputable section

namespace MonoidAlgebra

section ReductionSystem

/-- The single reduction rule word `false * false` (`x ^ 2`) on `FreeMonoid Bool`. -/
@[expose] def squareZeroRuleWord : Unit → FreeMonoid Bool :=
  fun _ ↦ FreeMonoid.of false * FreeMonoid.of false

/-- Definitional unfolding of `MonoidAlgebra.squareZeroRuleWord`. -/
lemma squareZeroRuleWord_def :
    squareZeroRuleWord = fun _ ↦ FreeMonoid.of false * FreeMonoid.of false :=
  rfl

/-- Evaluation of `MonoidAlgebra.squareZeroRuleWord` at any index `i : Unit`. -/
@[simp, grind =]
lemma squareZeroRuleWord_apply (i : Unit) :
    squareZeroRuleWord i = FreeMonoid.of false * FreeMonoid.of false :=
  rfl

/-- The right-hand side `0` of the square-zero reduction rule `x ^ 2 ↦ 0`. -/
@[expose] def squareZeroRuleRhs (R : Type*) [CommSemiring R] :
    Unit → MonoidAlgebra R (FreeMonoid Bool) :=
  fun _ ↦ 0

/-- Definitional unfolding of `MonoidAlgebra.squareZeroRuleRhs`. -/
lemma squareZeroRuleRhs_def (R : Type*) [CommSemiring R] :
    squareZeroRuleRhs R = fun _ ↦ (0 : MonoidAlgebra R (FreeMonoid Bool)) :=
  rfl

/-- Evaluation of `MonoidAlgebra.squareZeroRuleRhs` at any index `i : Unit`. -/
@[simp, grind =]
lemma squareZeroRuleRhs_apply (R : Type*) [CommSemiring R] (i : Unit) :
    squareZeroRuleRhs R i = 0 :=
  rfl

/-- Degree-lexicographic linear order on `FreeMonoid Bool`. -/
local instance instLinearOrderFreeMonoidBool : LinearOrder (FreeMonoid Bool) :=
  FreeMonoid.DegLex.linearOrderFreeMonoid Bool

/-- Well-foundedness of the degree-lexicographic order on `FreeMonoid Bool`. -/
local instance instWellFoundedLTFreeMonoidBool : WellFoundedLT (FreeMonoid Bool) :=
  FreeMonoid.DegLex.wellFoundedLT_freeMonoid Bool

/-- The degree-lexicographic order on `FreeMonoid Bool` is compatible with the reduction system
`(squareZeroRuleWord, squareZeroRuleRhs R)`. -/
theorem isCompatibleSemigroupOrder_squareZeroRule (R : Type*) [CommSemiring R] :
    IsCompatibleSemigroupOrder squareZeroRuleWord (squareZeroRuleRhs R) := by
  rw [isCompatibleSemigroupOrder_iff]
  refine ⟨fun A B B' C hBB' ↦ FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both A C hBB', ?_⟩
  intro i U hU
  simp [squareZeroRuleRhs_apply] at hU

/-- The single self-overlap `false * false * false` of `squareZeroRuleWord` resolves to `0`. -/
theorem isOverlapResolvable_squareZeroRule (R : Type*) [CommRing R] :
    IsOverlapResolvable squareZeroRuleWord (squareZeroRuleRhs R) := by
  rw [isOverlapResolvable_iff]
  intro i j A B C _ _ _ _ _
  refine ⟨0, ?_, ?_⟩
  · simp [squareZeroRuleRhs_apply, ReducesTo.refl]
  · simp [squareZeroRuleRhs_apply, ReducesTo.refl]

/-- There are no proper rule inclusions for `squareZeroRuleWord` since its index type `Unit` is
subsingleton. -/
theorem isInclusionResolvable_squareZeroRule (R : Type*) [CommRing R] :
    IsInclusionResolvable squareZeroRuleWord (squareZeroRuleRhs R) := by
  rw [isInclusionResolvable_iff]
  intro i j _ _ hij
  exact False.elim (hij (Subsingleton.elim i j))

/-- Every element of `MonoidAlgebra R (FreeMonoid Bool)` has a unique irreducible normal form
under `(squareZeroRuleWord, squareZeroRuleRhs R)`. -/
theorem isReductionUnique_squareZeroRule (R : Type*) [CommRing R]
    (a : MonoidAlgebra R (FreeMonoid Bool)) :
    IsReductionUnique squareZeroRuleWord (squareZeroRuleRhs R) a := by
  have hcompat := isCompatibleSemigroupOrder_squareZeroRule R
  exact isReductionUnique_of_trivialModLT hcompat
    (isOverlapTrivialModLT_of_resolvable hcompat (isOverlapResolvable_squareZeroRule R))
    (isInclusionTrivialModLT_of_resolvable hcompat (isInclusionResolvable_squareZeroRule R)) a

/-- Direct-sum decomposition `MonoidAlgebra R (FreeMonoid Bool) = irreducibleSubmodule ⊕
ruleSubmodule` for the square-zero reduction system. -/
theorem isCompl_irreducibleSubmodule_ruleSubmodule_squareZeroRule (R : Type*) [CommRing R] :
    IsCompl (irreducibleSubmodule R squareZeroRuleWord)
      (ruleSubmodule R squareZeroRuleWord (squareZeroRuleRhs R)) := by
  have hcompat := isCompatibleSemigroupOrder_squareZeroRule R
  exact isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT hcompat
    (isOverlapTrivialModLT_of_resolvable hcompat (isOverlapResolvable_squareZeroRule R))
    (isInclusionTrivialModLT_of_resolvable hcompat (isInclusionResolvable_squareZeroRule R))

private def noAdjFalse : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => ¬(a = false ∧ b = false) ∧ noAdjFalse (b :: l)

private lemma noAdjFalse_append_iff (l₁ l₂ : List Bool) :
    noAdjFalse (l₁ ++ l₂) ↔
      noAdjFalse l₁ ∧ noAdjFalse l₂ ∧ ¬(l₁.getLast? = some false ∧ l₂.head? = some false) := by
  induction l₁ with
  | nil => simp [noAdjFalse]
  | cons a l₁ _ =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp [noAdjFalse]
      | cons b l₂ =>
        simp only [List.singleton_append, noAdjFalse, List.getLast?_singleton, List.head?_cons,
          Option.some.injEq, true_and]
        tauto
    | cons c l₁ =>
      simp only [List.cons_append, noAdjFalse, List.getLast?_cons_cons]
      tauto

private lemma exists_append_false_false_of_not_noAdjFalse :
    ∀ {l : List Bool}, ¬noAdjFalse l → ∃ l₁ l₂ : List Bool, l = l₁ ++ false :: false :: l₂
  | [], h => False.elim (h trivial)
  | [_], h => False.elim (h trivial)
  | a :: b :: l, h => by
    simp only [noAdjFalse, not_and] at h
    by_cases hab : a = false ∧ b = false
    · rcases hab with ⟨rfl, rfl⟩
      exact ⟨[], l, rfl⟩
    · rcases exists_append_false_false_of_not_noAdjFalse (h (not_and.mp hab)) with ⟨l₁, l₂, hl⟩
      exact ⟨a :: l₁, l₂, by simp [hl]⟩

/-- A word `U : FreeMonoid Bool` is irreducible for `squareZeroRuleWord` if and only if its
underlying list has no two adjacent `false` entries. -/
theorem isIrreducibleWord_squareZeroRule_iff (U : FreeMonoid Bool) :
    FreeMonoid.IsIrreducibleWord squareZeroRuleWord U ↔
      ∀ l₁ l₂ : List Bool, U.toList ≠ l₁ ++ false :: false :: l₂ := by
  rw [FreeMonoid.isIrreducibleWord_iff]
  constructor
  · intro h l₁ l₂ hl
    apply h (FreeMonoid.ofList l₁) (FreeMonoid.ofList l₂) ()
    exact FreeMonoid.ext_iff.mpr (by simpa [squareZeroRuleWord] using hl)
  · intro h A C i hU
    apply h A.toList C.toList
    have := congrArg FreeMonoid.toList hU
    simpa [squareZeroRuleWord] using this

private lemma isIrreducibleWord_squareZeroRule_iff_noAdjFalse (U : FreeMonoid Bool) :
    FreeMonoid.IsIrreducibleWord squareZeroRuleWord U ↔ noAdjFalse U.toList := by
  rw [isIrreducibleWord_squareZeroRule_iff]
  constructor
  · intro h
    by_contra hno
    rcases exists_append_false_false_of_not_noAdjFalse hno with ⟨l₁, l₂, hl⟩
    exact h l₁ l₂ hl
  · intro h l₁ l₂ hl
    rw [hl, noAdjFalse_append_iff] at h
    rcases h with ⟨_, h2, _⟩
    simp [noAdjFalse] at h2

/-- Concatenation of two irreducible words `U, V : FreeMonoid Bool` is irreducible if and only if
`U` does not end with `false` while `V` starts with `false`. -/
theorem isIrreducibleWord_squareZeroRule_mul_iff {U V : FreeMonoid Bool}
    (hU : FreeMonoid.IsIrreducibleWord squareZeroRuleWord U)
    (hV : FreeMonoid.IsIrreducibleWord squareZeroRuleWord V) :
    FreeMonoid.IsIrreducibleWord squareZeroRuleWord (U * V) ↔
      ¬(U.toList.getLast? = some false ∧ V.toList.head? = some false) := by
  rw [isIrreducibleWord_squareZeroRule_iff_noAdjFalse] at hU hV ⊢
  simp only [FreeMonoid.toList_mul, noAdjFalse_append_iff, hU, hV, true_and]

end ReductionSystem

end MonoidAlgebra

namespace FreeAlgebra

section QuotientAlgebra

/-- The free associative `R`-algebra on two generators `x` (`false`) and `y` (`true`) modulo
the single relation `x ^ 2 = 0`. -/
abbrev SquareZeroQuotient (R : Type*) [CommRing R] :=
  RingQuot (FreeAlgebra.RuleRel MonoidAlgebra.squareZeroRuleWord
    (MonoidAlgebra.squareZeroRuleRhs R))

namespace SquareZeroQuotient

/-- Canonical `R`-algebra quotient map `FreeAlgebra R Bool →ₐ[R] SquareZeroQuotient R`. -/
def mkAlgHom (R : Type*) [CommRing R] : FreeAlgebra R Bool →ₐ[R] SquareZeroQuotient R :=
  RingQuot.mkAlgHom R (FreeAlgebra.RuleRel MonoidAlgebra.squareZeroRuleWord
    (MonoidAlgebra.squareZeroRuleRhs R))

/-- Definitional unfolding of `SquareZeroQuotient.mkAlgHom`. -/
lemma mkAlgHom_def (R : Type*) [CommRing R] :
    mkAlgHom R = RingQuot.mkAlgHom R (FreeAlgebra.RuleRel MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs R)) := by
  unfold mkAlgHom; rfl

/-- The square-zero generator `x` (`false`) of `SquareZeroQuotient R`. -/
@[expose] def x {R : Type*} [CommRing R] : SquareZeroQuotient R :=
  mkAlgHom R (FreeAlgebra.ι R false)

/-- The free generator `y` (`true`) of `SquareZeroQuotient R`. -/
@[expose] def y {R : Type*} [CommRing R] : SquareZeroQuotient R :=
  mkAlgHom R (FreeAlgebra.ι R true)

/-- Definitional unfolding of `SquareZeroQuotient.x`. -/
lemma x_def {R : Type*} [CommRing R] :
    (x : SquareZeroQuotient R) = mkAlgHom R (FreeAlgebra.ι R false) :=
  rfl

/-- Definitional unfolding of `SquareZeroQuotient.y`. -/
lemma y_def {R : Type*} [CommRing R] :
    (y : SquareZeroQuotient R) = mkAlgHom R (FreeAlgebra.ι R true) :=
  rfl

/-- The defining square-zero identity `x ^ 2 = 0` in `SquareZeroQuotient R`. -/
@[simp]
theorem x_sq (R : Type*) [CommRing R] : (x : SquareZeroQuotient R) ^ 2 = 0 := by
  rw [sq, x_def, ← map_mul]
  have hrel : FreeAlgebra.RuleRel MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs R)
      (FreeAlgebra.ι R false * FreeAlgebra.ι R false) 0 := by
    rw [FreeAlgebra.ruleRel_iff]
    refine ⟨(), ?_, ?_⟩
    · simp [MonoidAlgebra.squareZeroRuleWord, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    · simp [MonoidAlgebra.squareZeroRuleRhs]
  rw [mkAlgHom, RingQuot.mkAlgHom_rel R hrel, map_zero]

/-- Free `R`-module basis of `SquareZeroQuotient R` indexed by irreducible words in
`FreeMonoid Bool`. -/
def basis (R : Type*) [CommRing R] :
    Module.Basis {U : FreeMonoid Bool // FreeMonoid.IsIrreducibleWord
      MonoidAlgebra.squareZeroRuleWord U} R (SquareZeroQuotient R) :=
  FreeAlgebra.basisRingQuot
    (MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_squareZeroRule R)

/-- Evaluating `SquareZeroQuotient.basis R` at an irreducible word `u` yields the quotient image
of `FreeMonoid.lift (FreeAlgebra.ι R) u.1`. -/
@[simp, grind =]
lemma basis_apply (R : Type*) [CommRing R]
    (u : {U : FreeMonoid Bool // FreeMonoid.IsIrreducibleWord
      MonoidAlgebra.squareZeroRuleWord U}) :
    basis R u = mkAlgHom R (FreeMonoid.lift (FreeAlgebra.ι R) u.1) :=
  FreeAlgebra.basisRingQuot_apply
    (MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_squareZeroRule R) u

/-- `SquareZeroQuotient R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (SquareZeroQuotient R) := by
  let u₀ : {U : FreeMonoid Bool //
      FreeMonoid.IsIrreducibleWord MonoidAlgebra.squareZeroRuleWord U} :=
    ⟨1, FreeMonoid.isIrreducibleWord_one_of_ne_one (by simp)⟩
  refine ⟨⟨basis R u₀, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun z ↦ (basis R).repr z u₀) h
  rw [Module.Basis.repr_self, map_zero] at h1
  simp at h1

end SquareZeroQuotient

end QuotientAlgebra

end FreeAlgebra

end
