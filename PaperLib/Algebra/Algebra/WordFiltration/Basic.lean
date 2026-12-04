module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import TauCeti.Algebra.WordFiltration.AssociatedGraded

import TauCeti.Algebra.WordFiltration.Domain
import TauCeti.Algebra.WordFiltration.Noetherian
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Exhaustive Word Filtrations, Word Degree, Opposite Symmetry, and Graded Compatibility

Given an associative `R`-algebra `A` and an `R`-linear generator family `f : M →ₗ[R] A`,
`TauCeti.Algebra.wordFiltration f k = (1 ⊔ LinearMap.range f) ^ k` filters `A` by products of at
most `k` elements of `LinearMap.range f`, with associated graded `R`-algebra
`TauCeti.Algebra.wordFiltration.AssociatedGraded f = ⨁ k, GradedPiece f k`.

This module develops five pillars extending `TauCeti.Algebra.WordFiltration`:

1. **Invariance, finite generation, opposite symmetry, and right-Noetherian transfer**: invariance
   under generator-range equality and surjective linear precomposition; finite generation of steps
   and graded pieces when `Module.Finite R M`; opposite transport along `opLinearMap f`, piece
   equivalences `opGradedPieceEquiv`, the algebra isomorphism
   `associatedGradedOpAlgEquiv : AssociatedGraded (opLinearMap f) ≃ₐ[R] (AssociatedGraded f)ᵐᵒᵖ`,
   and right-Noetherian filtered-to-graded transfer.
2. **Exhaustive word filtrations (`_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)`)**:
   using the canonical exhaustivity typeclass `_root_.Algebra.Filtration.IsExhaustive` from
   `PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive`, equivalence with
   `_root_.Algebra.adjoin R (Set.range f) = ⊤`, opposite symmetry, and surjective pushforward.
3. **Word-filtration degree and leading symbols (`wordDegree`, `leadingSymbol`)**: the minimal step
   index `wordDegree f a = sInf {k | a ∈ wordFiltration f k}`, its unique leading-step
   characterization for nonzero `a`, ultrametric and submultiplicative laws, and multiplicativity of
   `leadingSymbol` when `AssociatedGraded f` has no zero divisors.
4. **Comparison with internally `ℕ`-graded algebras**: when `A` is internally graded by `𝒜` with
   `LinearMap.range f ^ n = 𝒜 n` for all `n`, the filtration equals cumulative grade sums, `f` is
   exhaustive, `GradedPiece f n ≃ₗ[R] 𝒜 n`, and `AssociatedGraded f ≃ₐ[R] A`.
5. **Polynomial degree filtration and witnesses**: for `polyGenLinearMap R = Polynomial.monomial 1`,
   membership in step `k` is `p.degree ≤ k`, `wordDegree` recovers `Polynomial.natDegree` over
   every commutative semiring `R`, and `ℤ[X]` furnishes positive and negative exhaustivity
   witnesses.

## Main definitions

* `PaperLib.Algebra.opLinearMap`: opposite `R`-linear generator map `M →ₗ[R] Aᵐᵒᵖ`.
* `PaperLib.Algebra.wordFiltration.opGradedPieceEquiv`,
  `PaperLib.Algebra.wordFiltration.associatedGradedOpAlgEquiv`: opposite graded-piece linear
  equivalence and associated-graded `R`-algebra isomorphism.
* `PaperLib.Algebra.wordDegree`: minimal word-filtration step index of an element.
* `PaperLib.Algebra.leadingSymbol`: homogeneous leading symbol in `AssociatedGraded f`.
* `PaperLib.Algebra.wordFiltration.gradedPieceEquivGrade`,
  `PaperLib.Algebra.wordFiltration.associatedGradedAlgEquiv`: graded-piece and associated-graded
  isomorphisms with an internally `ℕ`-graded algebra.
* `PaperLib.Algebra.polyGenLinearMap`: generator map `Polynomial.monomial 1 : R →ₗ[R] R[X]` for
  the polynomial degree filtration.

## Main results

* `PaperLib.Algebra.wordFiltration_congr_range`,
  `PaperLib.Algebra.wordFiltrationPrevious_congr_range`,
  `PaperLib.Algebra.wordFiltration_zero_map`, `PaperLib.Algebra.wordFiltration_comp_surjective`:
  generator-range invariance, zero generator map, and surjective linear precomposition.
* `PaperLib.Algebra.fg_wordFiltration`, `PaperLib.Algebra.fg_wordFiltrationPrevious`,
  `PaperLib.Algebra.wordFiltration.finite_gradedPiece`: finite generation of filtration steps and
  graded pieces when `Module.Finite R M`.
* `PaperLib.Algebra.map_op_wordFiltration`, `PaperLib.Algebra.mem_wordFiltration_opLinearMap_iff`:
  opposite transport of word-filtration steps.
* `PaperLib.Algebra.wordFiltration.isNoetherianRing_of_isExhaustive`,
  `PaperLib.Algebra.wordFiltration.isNoetherianRing_mulOpposite_of_isExhaustive`, and
  `wordFiltration.isNoetherianRing_mulOpposite_of_isNoetherianRing_associatedGraded_mulOpposite`
  (in `PaperLib.Algebra`): left- and right-Noetherian filtered-to-graded transfer.
* `PaperLib.Algebra.wordFiltration.isExhaustive_iff_adjoin_range_eq_top`,
  `PaperLib.Algebra.wordFiltration.isExhaustive_opLinearMap_iff`,
  `PaperLib.Algebra.wordFiltration.instIsExhaustiveOpLinearMap`,
  `PaperLib.Algebra.wordFiltration.isExhaustive_of_surjective`: exhaustive word filtrations (on
  `_root_.Algebra.Filtration.IsExhaustive`).
* `PaperLib.Algebra.wordDegree_eq_iff`, `PaperLib.Algebra.wordDegree_add_le`,
  `PaperLib.Algebra.wordDegree_smul_le`, `PaperLib.Algebra.wordDegree_mul_le`,
  `PaperLib.Algebra.wordDegree_sub_le`, `PaperLib.Algebra.wordDegree_mul`,
  `PaperLib.Algebra.leadingSymbol_eq_zero_iff`, `PaperLib.Algebra.leadingSymbol_mul`: exact word
  degree, ultrametric laws, and multiplicativity.
* `PaperLib.Algebra.range_pow_eq_of_gradedAlgebra`,
  `PaperLib.Algebra.wordFiltration_eq_iSup_grade`,
  `PaperLib.Algebra.coe_decompose_eq_zero_of_mem_wordFiltration`,
  `PaperLib.Algebra.disjoint_grade_wordFiltrationPrevious`,
  `PaperLib.Algebra.isExhaustive_of_range_pow_eq`: comparison with internally `ℕ`-graded algebras.
* `PaperLib.Algebra.mem_wordFiltration_polyGenLinearMap_iff`,
  `PaperLib.Algebra.instIsExhaustivePolyGenLinearMap`,
  `PaperLib.Algebra.wordDegree_polyGenLinearMap`,
  `PaperLib.Algebra.isExhaustive_polyGenLinearMap_int`,
  `PaperLib.Algebra.not_isExhaustive_zero_poly_int`: polynomial degree filtration and nontrivial
  witnesses.

## References

* John C. McConnell and J. Chris Robson, *Noncommutative Noetherian Rings*,
  American Mathematical Society, 2001, `doi:10.1090/gsm/030`.
* Constantin Năstăsescu and Freddy Van Oystaeyen, *Methods of Graded Rings*,
  Springer, 2004, `doi:10.1007/b94904`.
* Huishi Li and Freddy Van Oystaeyen, *Zariskian Filtrations*,
  Kluwer Academic Publishers, 1996, `doi:10.1007/978-94-015-8759-4`.
-/

public section

open scoped DirectSum
open Polynomial

namespace PaperLib.Algebra

open TauCeti.Algebra TauCeti.Algebra.wordFiltration

/-! ### Generator-range invariance, finite generation, and opposite transport -/

section Semiring

variable {R M A : Type*} [CommSemiring R] [Semiring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Two `R`-linear maps into `A` with the same range generate the same `k`-th word-filtration
step. -/
theorem wordFiltration_congr_range {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] A} {f' : M' →ₗ[R] A}
    (h : LinearMap.range f = LinearMap.range f') (k : ℕ) :
    wordFiltration f k = wordFiltration f' k := by
  rw [wordFiltration_eq_pow, wordFiltration_eq_pow, h]

/-- Two `R`-linear maps into `A` with the same range have the same preceding word-filtration
steps. -/
theorem wordFiltrationPrevious_congr_range {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] A} {f' : M' →ₗ[R] A}
    (h : LinearMap.range f = LinearMap.range f') (k : ℕ) :
    wordFiltrationPrevious f k = wordFiltrationPrevious f' k := by
  cases k with
  | zero => simp
  | succ k => simp [wordFiltration_congr_range h]

/-- Every word-filtration step of `0 : M →ₗ[R] A` equals the scalar submodule `1`. -/
@[simp]
theorem wordFiltration_zero_map (k : ℕ) :
    wordFiltration (0 : M →ₗ[R] A) k = 1 := by
  rw [wordFiltration_eq_pow, LinearMap.range_zero, sup_bot_eq, one_pow]

/-- In positive degree, the preceding word-filtration step of `0 : M →ₗ[R] A` equals `1`. -/
theorem wordFiltrationPrevious_zero_map_succ (k : ℕ) :
    wordFiltrationPrevious (0 : M →ₗ[R] A) (k + 1) = 1 := by simp

/-- Precomposing `f : M →ₗ[R] A` with a surjective `R`-linear map `q : N →ₗ[R] M` leaves every
word-filtration step unchanged. -/
theorem wordFiltration_comp_surjective {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] A) {q : N →ₗ[R] M} (hq : Function.Surjective q) (k : ℕ) :
    wordFiltration (f.comp q) k = wordFiltration f k :=
  wordFiltration_congr_range
    (by rw [LinearMap.range_comp, LinearMap.range_eq_top_of_surjective q hq, Submodule.map_top]) k

/-- Precomposing `f : M →ₗ[R] A` with a surjective `R`-linear map `q : N →ₗ[R] M` leaves every
preceding word-filtration step unchanged. -/
theorem wordFiltrationPrevious_comp_surjective {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] A) {q : N →ₗ[R] M} (hq : Function.Surjective q) (k : ℕ) :
    wordFiltrationPrevious (f.comp q) k = wordFiltrationPrevious f k :=
  wordFiltrationPrevious_congr_range
    (by rw [LinearMap.range_comp, LinearMap.range_eq_top_of_surjective q hq, Submodule.map_top]) k

/-- If `M` is a finitely generated `R`-module, then every word-filtration step `wordFiltration f k`
is a finitely generated `R`-submodule of `A`. -/
theorem fg_wordFiltration [Module.Finite R M] (f : M →ₗ[R] A) (k : ℕ) :
    (wordFiltration f k).FG := by
  rw [wordFiltration_eq_pow]
  have h1 : (1 : Submodule R A).FG := by
    simpa only [_root_.Algebra.toSubmodule_bot] using
      Subalgebra.fg_bot_toSubmodule (R := R) (A := A)
  exact (h1.sup (Submodule.fg_range f)).pow k

/-- If `M` is a finitely generated `R`-module, then every preceding step
`wordFiltrationPrevious f k` is a finitely generated `R`-submodule of `A`. -/
theorem fg_wordFiltrationPrevious [Module.Finite R M] (f : M →ₗ[R] A) (k : ℕ) :
    (wordFiltrationPrevious f k).FG := by
  cases k with
  | zero => exact (wordFiltrationPrevious_zero f).symm ▸ Submodule.fg_bot
  | succ k => exact (wordFiltrationPrevious_succ f k).symm ▸ fg_wordFiltration f k

/-- The opposite `R`-linear generator map `M →ₗ[R] Aᵐᵒᵖ` sending `m` to `MulOpposite.op (f m)`. -/
def opLinearMap (f : M →ₗ[R] A) : M →ₗ[R] Aᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv R).toLinearMap.comp f

/-- Definitional equation for `PaperLib.Algebra.opLinearMap`. -/
theorem opLinearMap_def (f : M →ₗ[R] A) :
    opLinearMap f = (MulOpposite.opLinearEquiv R).toLinearMap.comp f := by rfl

/-- Evaluating `opLinearMap f` at `m` yields `MulOpposite.op (f m)`. -/
@[simp, grind =]
theorem opLinearMap_apply (f : M →ₗ[R] A) (m : M) :
    opLinearMap f m = MulOpposite.op (f m) := by rfl

/-- Mapping the `k`-th word-filtration step of `f` to `Aᵐᵒᵖ` via `MulOpposite.opLinearEquiv R`
gives `wordFiltration (opLinearMap f) k`. -/
theorem map_op_wordFiltration (f : M →ₗ[R] A) (k : ℕ) :
    (wordFiltration f k).map (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toLinearMap =
      wordFiltration (opLinearMap f) k := by
  rw [wordFiltration_eq_pow, wordFiltration_eq_pow, Submodule.map_op_pow, Submodule.map_sup,
    Submodule.map_op_one, opLinearMap_def, LinearMap.range_comp]

/-- `MulOpposite.op a` belongs to `wordFiltration (opLinearMap f) k` iff
`a ∈ wordFiltration f k`. -/
@[simp, grind =]
theorem mem_wordFiltration_opLinearMap_iff (f : M →ₗ[R] A) {k : ℕ} {a : A} :
    MulOpposite.op a ∈ wordFiltration (opLinearMap f) k ↔ a ∈ wordFiltration f k := by
  rw [← map_op_wordFiltration, Submodule.mem_map_equiv]
  rfl

/-- Unwrapping `x : Aᵐᵒᵖ` preserves word-filtration membership at every degree `k`. -/
theorem unop_mem_wordFiltration_iff (f : M →ₗ[R] A) {k : ℕ} {x : Aᵐᵒᵖ} :
    MulOpposite.unop x ∈ wordFiltration f k ↔ x ∈ wordFiltration (opLinearMap f) k := by
  induction x with
  | h a => exact (mem_wordFiltration_opLinearMap_iff f).symm

/-- Mapping the `k`-th preceding word-filtration step of `f` to `Aᵐᵒᵖ` via
`MulOpposite.opLinearEquiv R` gives `wordFiltrationPrevious (opLinearMap f) k`. -/
theorem map_op_wordFiltrationPrevious (f : M →ₗ[R] A) (k : ℕ) :
    (wordFiltrationPrevious f k).map (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toLinearMap =
      wordFiltrationPrevious (opLinearMap f) k := by
  cases k with
  | zero => simp
  | succ k => simp [map_op_wordFiltration]

/-- `MulOpposite.op a` belongs to `wordFiltrationPrevious (opLinearMap f) k` iff
`a ∈ wordFiltrationPrevious f k`. -/
@[simp, grind =]
theorem mem_wordFiltrationPrevious_opLinearMap_iff (f : M →ₗ[R] A) {k : ℕ} {a : A} :
    MulOpposite.op a ∈ wordFiltrationPrevious (opLinearMap f) k ↔
      a ∈ wordFiltrationPrevious f k := by
  rw [← map_op_wordFiltrationPrevious, Submodule.mem_map_equiv]
  rfl

end Semiring

/-! ### Exhaustive word filtrations -/

namespace wordFiltration

section Exhaustive

variable {R M A : Type*} [CommSemiring R] [Semiring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- `wordFiltration f` is exhaustive iff `Set.range f` generates `A` as an `R`-algebra. -/
theorem isExhaustive_iff_adjoin_range_eq_top (f : M →ₗ[R] A) :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration f) ↔
      _root_.Algebra.adjoin R (Set.range f) = ⊤ := by
  rw [_root_.Algebra.Filtration.isExhaustive_def, iSup_wordFiltration_eq_adjoin,
    _root_.Algebra.toSubmodule_eq_top]

/-- `wordFiltration (opLinearMap f)` is exhaustive if and only if `wordFiltration f` is
exhaustive. -/
theorem isExhaustive_opLinearMap_iff (f : M →ₗ[R] A) :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration (opLinearMap f)) ↔
      _root_.Algebra.Filtration.IsExhaustive (wordFiltration f) := by
  rw [_root_.Algebra.Filtration.isExhaustive_iff_forall_exists_mem
      (wordFiltration_mono (opLinearMap f)),
    _root_.Algebra.Filtration.isExhaustive_iff_forall_exists_mem (wordFiltration_mono f)]
  refine ⟨fun h a ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h (MulOpposite.op a)
    exact ⟨k, (mem_wordFiltration_opLinearMap_iff f).mp hk⟩
  · induction x with
    | h a =>
      obtain ⟨k, hk⟩ := h a
      exact ⟨k, (mem_wordFiltration_opLinearMap_iff f).mpr hk⟩

/-- Exhaustivity of a word filtration is preserved upon passing to the opposite algebra `Aᵐᵒᵖ`. -/
instance instIsExhaustiveOpLinearMap {f : M →ₗ[R] A}
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration (opLinearMap f)) :=
  (isExhaustive_opLinearMap_iff f).mpr inferInstance

/-- Pushforward of exhaustivity along a surjective `R`-algebra homomorphism `g : A →ₐ[R] B`
carrying every generator `f m` into `wordFiltration f' 1`. -/
theorem isExhaustive_of_surjective {N B : Type*} [Semiring B] [_root_.Algebra R B]
    [AddCommMonoid N] [Module R N] {f : M →ₗ[R] A}
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)]
    {g : A →ₐ[R] B} (hg : Function.Surjective g) {f' : N →ₗ[R] B}
    (hf' : ∀ m, g (f m) ∈ wordFiltration f' 1) :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration f') := by
  rw [_root_.Algebra.Filtration.isExhaustive_iff_forall_exists_mem (wordFiltration_mono f')]
  intro b
  obtain ⟨a, rfl⟩ := hg b
  obtain ⟨k, hk⟩ :=
    _root_.Algebra.Filtration.IsExhaustive.exists_mem_of_monotone (wordFiltration_mono f) a
  exact ⟨k, map_mem_wordFiltration f g f' hf' hk⟩

end Exhaustive

/-! ### Graded-piece finiteness, opposite associated graded, and right-Noetherian transfer -/

section OppositeAndNoetherian

variable {R M A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- When `M` is module-finite over `R`, every graded piece `GradedPiece f k` is module-finite over
`R`. -/
scoped instance finite_gradedPiece [Module.Finite R M] (f : M →ₗ[R] A) (k : ℕ) :
    Module.Finite R (GradedPiece f k) := by
  have : Module.Finite R (wordFiltration f k) := Module.Finite.iff_fg.mpr (fg_wordFiltration f k)
  exact Module.Finite.quotient R (previousRestricted f k)

private noncomputable def opStepLinearEquiv (f : M →ₗ[R] A) (k : ℕ) :
    wordFiltration (opLinearMap f) k ≃ₗ[R] wordFiltration f k :=
  ((MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).ofSubmodules
    (wordFiltration f k) (wordFiltration (opLinearMap f) k)
    (map_op_wordFiltration f k)).symm

private theorem map_previousRestricted_opStepLinearEquiv (f : M →ₗ[R] A) (k : ℕ) :
    (previousRestricted (opLinearMap f) k).map (opStepLinearEquiv f k).toLinearMap =
      previousRestricted f k := by
  ext x
  rw [Submodule.mem_map_equiv, mem_previousRestricted_iff, mem_previousRestricted_iff]
  exact mem_wordFiltrationPrevious_opLinearMap_iff f

/-- The `R`-linear equivalence `GradedPiece (opLinearMap f) k ≃ₗ[R] GradedPiece f k` induced by
`MulOpposite.unop` on filtration representatives. -/
noncomputable def opGradedPieceEquiv (f : M →ₗ[R] A) (k : ℕ) :
    GradedPiece (opLinearMap f) k ≃ₗ[R] GradedPiece f k :=
  Submodule.Quotient.equiv _ _ (opStepLinearEquiv f k)
    (map_previousRestricted_opStepLinearEquiv f k)

/-- `opGradedPieceEquiv f k` sends a quotient class in `GradedPiece (opLinearMap f) k` to the class
of its unwrapped representative in `GradedPiece f k`. -/
@[simp]
theorem opGradedPieceEquiv_apply_mk_unop (f : M →ₗ[R] A) (k : ℕ)
    (x : wordFiltration (opLinearMap f) k) :
    opGradedPieceEquiv f k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨MulOpposite.unop (x : Aᵐᵒᵖ),
        (unop_mem_wordFiltration_iff f).mpr x.property⟩ := by rfl

/-- `opGradedPieceEquiv f k` sends the class of `MulOpposite.op a` to the class of `a`. -/
theorem opGradedPieceEquiv_apply_mk (f : M →ₗ[R] A) (k : ℕ) (a : A)
    (ha : MulOpposite.op a ∈ wordFiltration (opLinearMap f) k) :
    opGradedPieceEquiv f k (Submodule.Quotient.mk ⟨MulOpposite.op a, ha⟩) =
      Submodule.Quotient.mk ⟨a, (mem_wordFiltration_opLinearMap_iff f).mp ha⟩ := by rfl

/-- The inverse `(opGradedPieceEquiv f k).symm` sends the class of `a` to the class of
`MulOpposite.op a`. -/
@[simp]
theorem opGradedPieceEquiv_symm_apply_mk (f : M →ₗ[R] A) (k : ℕ) (a : A)
    (ha : a ∈ wordFiltration f k) :
    (opGradedPieceEquiv f k).symm (Submodule.Quotient.mk ⟨a, ha⟩) =
      Submodule.Quotient.mk ⟨MulOpposite.op a,
        (mem_wordFiltration_opLinearMap_iff f).mpr ha⟩ := by rfl

/-- Under `opGradedPieceEquiv`, homogeneous multiplication in `AssociatedGraded (opLinearMap f)`
corresponds to reversed homogeneous multiplication in `AssociatedGraded f` up to `Nat.add_comm`. -/
theorem opGradedPieceEquiv_gradedMul (f : M →ₗ[R] A) (i j : ℕ)
    (x : GradedPiece (opLinearMap f) i) (y : GradedPiece (opLinearMap f) j) :
    opGradedPieceEquiv f (i + j) (gradedMul (opLinearMap f) i j x y) =
      cast (congrArg (GradedPiece f) (Nat.add_comm j i))
        (gradedMul f j i (opGradedPieceEquiv f j y) (opGradedPieceEquiv f i x)) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      rw [gradedMul_apply_mk, opGradedPieceEquiv_apply_mk_unop, opGradedPieceEquiv_apply_mk_unop,
        opGradedPieceEquiv_apply_mk_unop, gradedMul_apply_mk,
        gradedPiece_cast_mk f (Nat.add_comm j i)]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      rw [coe_cast f (Nat.add_comm j i)]
      exact MulOpposite.unop_mul (x : Aᵐᵒᵖ) (y : Aᵐᵒᵖ)

private noncomputable def lmapLinearEquiv {ι : Type*} (M₁ M₂ : ι → Type*)
    [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (e : ∀ i, M₁ i ≃ₗ[R] M₂ i) : (⨁ i, M₁ i) ≃ₗ[R] ⨁ i, M₂ i :=
  LinearEquiv.ofLinearMap
    (DirectSum.lmap fun i ↦ (e i).toLinearMap)
    (DirectSum.lmap fun i ↦ (e i).symm.toLinearMap)
    (LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ (e i).apply_symm_apply (x i))
    (LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ (e i).symm_apply_apply (x i))

private theorem lmapLinearEquiv_of {ι : Type*} [DecidableEq ι] (M₁ M₂ : ι → Type*)
    [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (e : ∀ i, M₁ i ≃ₗ[R] M₂ i) (i : ι) (x : M₁ i) :
    lmapLinearEquiv M₁ M₂ e (DirectSum.of M₁ i x) = DirectSum.of M₂ i (e i x) := by
  simp [lmapLinearEquiv]

private theorem directSum_of_cast {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, AddCommMonoid (G i)] {m n : ι} (h : m = n) (z : G m) :
    DirectSum.of G n (cast (congrArg G h) z) = DirectSum.of G m z := by
  subst h
  rfl

private noncomputable def associatedGradedOpLinearEquiv (f : M →ₗ[R] A) :
    AssociatedGraded (opLinearMap f) ≃ₗ[R] (AssociatedGraded f)ᵐᵒᵖ :=
  (lmapLinearEquiv _ _ (opGradedPieceEquiv f)).trans (MulOpposite.opLinearEquiv R)

private theorem associatedGradedOpLinearEquiv_of (f : M →ₗ[R] A) (k : ℕ)
    (x : GradedPiece (opLinearMap f) k) :
    associatedGradedOpLinearEquiv f (DirectSum.of (GradedPiece (opLinearMap f)) k x) =
      MulOpposite.op (DirectSum.of (GradedPiece f) k (opGradedPieceEquiv f k x)) := by
  simp [associatedGradedOpLinearEquiv, lmapLinearEquiv_of]

private theorem associatedGradedOpLinearEquiv_one (f : M →ₗ[R] A) :
    associatedGradedOpLinearEquiv f 1 = 1 := by
  rw [← associatedGraded_of_gradedOne, associatedGradedOpLinearEquiv_of, gradedOne_def,
    opGradedPieceEquiv_apply_mk_unop]
  simp [← associatedGraded_of_gradedOne, ← mk_one_eq_gradedOne]

private theorem associatedGradedOpLinearEquiv_mul (f : M →ₗ[R] A)
    (x y : AssociatedGraded (opLinearMap f)) :
    associatedGradedOpLinearEquiv f (x * y) =
      associatedGradedOpLinearEquiv f x * associatedGradedOpLinearEquiv f y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
    | of j y =>
      rw [associatedGraded_of_mul_of, associatedGradedOpLinearEquiv_of,
        associatedGradedOpLinearEquiv_of, associatedGradedOpLinearEquiv_of,
        ← MulOpposite.op_mul, associatedGraded_of_mul_of, opGradedPieceEquiv_gradedMul,
        directSum_of_cast _ (Nat.add_comm j i)]

/-- The associated graded `R`-algebra of `opLinearMap f` is canonically isomorphic as an
`R`-algebra to `(AssociatedGraded f)ᵐᵒᵖ`. -/
noncomputable def associatedGradedOpAlgEquiv (f : M →ₗ[R] A) :
    AssociatedGraded (opLinearMap f) ≃ₐ[R] (AssociatedGraded f)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv (associatedGradedOpLinearEquiv f)
    (associatedGradedOpLinearEquiv_one f)
    (associatedGradedOpLinearEquiv_mul f)

/-- On a homogeneous element in degree `k`, `associatedGradedOpAlgEquiv f` applies
`opGradedPieceEquiv f k` and wraps the result in `MulOpposite.op`. -/
@[simp]
theorem associatedGradedOpAlgEquiv_of (f : M →ₗ[R] A) (k : ℕ)
    (x : GradedPiece (opLinearMap f) k) :
    associatedGradedOpAlgEquiv f (DirectSum.of (GradedPiece (opLinearMap f)) k x) =
      MulOpposite.op (DirectSum.of (GradedPiece f) k (opGradedPieceEquiv f k x)) :=
  associatedGradedOpLinearEquiv_of f k x

/-- On the opposite of a homogeneous element in degree `k`, `(associatedGradedOpAlgEquiv f).symm`
applies `(opGradedPieceEquiv f k).symm`. -/
@[simp]
theorem associatedGradedOpAlgEquiv_symm_op_of (f : M →ₗ[R] A) (k : ℕ)
    (x : GradedPiece f k) :
    (associatedGradedOpAlgEquiv f).symm (MulOpposite.op (DirectSum.of (GradedPiece f) k x)) =
      DirectSum.of (GradedPiece (opLinearMap f)) k ((opGradedPieceEquiv f k).symm x) := by
  apply (associatedGradedOpAlgEquiv f).injective
  simp

/-- **Left-Noetherian transfer for exhaustive word filtrations**: if `wordFiltration f` is
exhaustive and `AssociatedGraded f` is left Noetherian, then `A` is left Noetherian. -/
theorem isNoetherianRing_of_isExhaustive (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)]
    [IsNoetherianRing (AssociatedGraded f)] :
    IsNoetherianRing A :=
  isNoetherianRing_of_isNoetherianRing_associatedGraded f
    (_root_.Algebra.Filtration.IsExhaustive.exists_mem_of_monotone (wordFiltration_mono f))

/-- **Right-Noetherian filtered-to-graded transfer**: if `(AssociatedGraded f)ᵐᵒᵖ` is left
Noetherian and `wordFiltration f` exhausts `A` elementwise, then `Aᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isNoetherianRing_associatedGraded_mulOpposite
    (f : M →ₗ[R] A) [IsNoetherianRing (AssociatedGraded f)ᵐᵒᵖ]
    (hex : ∀ a : A, ∃ k, a ∈ wordFiltration f k) :
    IsNoetherianRing Aᵐᵒᵖ := by
  have : IsNoetherianRing (AssociatedGraded (opLinearMap f)) :=
    isNoetherianRing_of_ringEquiv (AssociatedGraded f)ᵐᵒᵖ
      (associatedGradedOpAlgEquiv f).symm.toRingEquiv
  refine isNoetherianRing_of_isNoetherianRing_associatedGraded (opLinearMap f) fun x ↦ ?_
  induction x with
  | h a =>
    obtain ⟨k, hk⟩ := hex a
    exact ⟨k, (mem_wordFiltration_opLinearMap_iff f).mpr hk⟩

/-- **Right-Noetherian transfer for exhaustive word filtrations**: if `wordFiltration f` is
exhaustive and `(AssociatedGraded f)ᵐᵒᵖ` is left Noetherian, then `Aᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isExhaustive (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)]
    [IsNoetherianRing (AssociatedGraded f)ᵐᵒᵖ] :
    IsNoetherianRing Aᵐᵒᵖ :=
  isNoetherianRing_mulOpposite_of_isNoetherianRing_associatedGraded_mulOpposite f
    (_root_.Algebra.Filtration.IsExhaustive.exists_mem_of_monotone (wordFiltration_mono f))

end OppositeAndNoetherian

end wordFiltration

/-! ### Exact word-filtration degree and leading symbols -/

section WordDegreeSemiring

variable {R M A : Type*} [CommSemiring R] [Semiring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- The exact word-filtration degree of `a : A` with respect to `f : M →ₗ[R] A`, defined as the
least `k : ℕ` with `a ∈ wordFiltration f k` (`0` if `a` lies in no step). -/
noncomputable def wordDegree (f : M →ₗ[R] A) (a : A) : ℕ :=
  sInf {k : ℕ | a ∈ wordFiltration f k}

/-- Definitional equation for `PaperLib.Algebra.wordDegree`. -/
theorem wordDegree_def (f : M →ₗ[R] A) (a : A) :
    wordDegree f a = sInf {k : ℕ | a ∈ wordFiltration f k} := by rfl

/-- The word-filtration degree of `0` is `0`. -/
@[simp, grind =]
theorem wordDegree_zero (f : M →ₗ[R] A) : wordDegree f 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (Submodule.zero_mem (wordFiltration f 0)))

/-- The word-filtration degree of `1` is `0`. -/
@[simp, grind =]
theorem wordDegree_one (f : M →ₗ[R] A) : wordDegree f 1 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (one_mem_wordFiltration f 0))

/-- Every scalar `algebraMap R A r` has word-filtration degree `0`. -/
@[simp]
theorem wordDegree_algebraMap (f : M →ₗ[R] A) (r : R) :
    wordDegree f (algebraMap R A r) = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (algebraMap_mem_wordFiltration f r 0))

/-- If `a` lies in at least one filtration step, then `a ∈ wordFiltration f (wordDegree f a)`. -/
theorem mem_wordFiltration_wordDegree_of_exists (f : M →ₗ[R] A) {a : A}
    (hex : ∃ k, a ∈ wordFiltration f k) :
    a ∈ wordFiltration f (wordDegree f a) :=
  Nat.sInf_mem (s := {k : ℕ | a ∈ wordFiltration f k}) hex

/-- For an exhaustive word filtration, every `a : A` belongs to
`wordFiltration f (wordDegree f a)`. -/
theorem mem_wordFiltration_wordDegree (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a : A) :
    a ∈ wordFiltration f (wordDegree f a) :=
  mem_wordFiltration_wordDegree_of_exists f
    (_root_.Algebra.Filtration.IsExhaustive.exists_mem_of_monotone (wordFiltration_mono f) a)

/-- If `a ∈ wordFiltration f k`, then `wordDegree f a ≤ k`. -/
theorem wordDegree_le_of_mem (f : M →ₗ[R] A) {a : A} {k : ℕ}
    (ha : a ∈ wordFiltration f k) : wordDegree f a ≤ k :=
  Nat.sInf_le (s := {n : ℕ | a ∈ wordFiltration f n}) ha

/-- For an exhaustive word filtration, `wordDegree f a ≤ k ↔ a ∈ wordFiltration f k`. -/
theorem wordDegree_le_iff (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] {a : A} {k : ℕ} :
    wordDegree f a ≤ k ↔ a ∈ wordFiltration f k :=
  ⟨fun h ↦ wordFiltration_mono f h (mem_wordFiltration_wordDegree f a),
    wordDegree_le_of_mem f⟩

/-- No filtration step strictly below `wordDegree f a` contains `a`. -/
theorem notMem_wordFiltration_of_lt_wordDegree (f : M →ₗ[R] A) {a : A} {k : ℕ}
    (hk : k < wordDegree f a) : a ∉ wordFiltration f k :=
  Nat.notMem_of_lt_sInf (s := {n : ℕ | a ∈ wordFiltration f n}) hk

/-- Every nonzero element `a ≠ 0` misses the preceding step at its own `wordDegree`. -/
theorem notMem_wordFiltrationPrevious_wordDegree (f : M →ₗ[R] A) {a : A} (ha : a ≠ 0) :
    a ∉ wordFiltrationPrevious f (wordDegree f a) := by
  rcases eq_or_ne (wordDegree f a) 0 with h0 | hpos
  · rw [h0, wordFiltrationPrevious_zero, Submodule.mem_bot]
    exact ha
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hlt : k < wordDegree f a := by omega
    rw [hk, wordFiltrationPrevious_succ]
    exact notMem_wordFiltration_of_lt_wordDegree f hlt

/-- **Unique leading-degree characterization**: for an exhaustive word filtration and `a ≠ 0`,
`wordDegree f a = k ↔ a ∈ wordFiltration f k ∧ a ∉ wordFiltrationPrevious f k`. -/
theorem wordDegree_eq_iff (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] {a : A} (ha : a ≠ 0) {k : ℕ} :
    wordDegree f a = k ↔
      a ∈ wordFiltration f k ∧ a ∉ wordFiltrationPrevious f k := by
  constructor
  · rintro rfl
    exact ⟨mem_wordFiltration_wordDegree f a, notMem_wordFiltrationPrevious_wordDegree f ha⟩
  · rintro ⟨hak, hprev⟩
    refine le_antisymm (wordDegree_le_of_mem f hak) ?_
    by_contra hlt
    push Not at hlt
    cases k with
    | zero => omega
    | succ m =>
      rw [wordFiltrationPrevious_succ] at hprev
      exact hprev (wordFiltration_mono f (Nat.lt_succ_iff.mp hlt)
        (mem_wordFiltration_wordDegree f a))

/-- Ultrametric inequality for `wordDegree` under addition in an exhaustive word filtration. -/
theorem wordDegree_add_le (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a b : A) :
    wordDegree f (a + b) ≤ max (wordDegree f a) (wordDegree f b) := by
  rw [wordDegree_le_iff]
  exact Submodule.add_mem _
    (wordFiltration_mono f (le_max_left _ _) (mem_wordFiltration_wordDegree f a))
    (wordFiltration_mono f (le_max_right _ _) (mem_wordFiltration_wordDegree f b))

/-- Scalar multiplication does not increase `wordDegree` in an exhaustive word filtration. -/
theorem wordDegree_smul_le (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (r : R) (a : A) :
    wordDegree f (r • a) ≤ wordDegree f a := by
  rw [wordDegree_le_iff]
  exact Submodule.smul_mem _ r (mem_wordFiltration_wordDegree f a)

/-- Subadditivity of `wordDegree` under multiplication in an exhaustive word filtration. -/
theorem wordDegree_mul_le (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a b : A) :
    wordDegree f (a * b) ≤ wordDegree f a + wordDegree f b :=
  wordDegree_le_of_mem f
    (mul_mem_wordFiltration f (mem_wordFiltration_wordDegree f a)
      (mem_wordFiltration_wordDegree f b))

/-- Passing to the opposite algebra preserves `wordDegree`. -/
@[simp]
theorem wordDegree_opLinearMap (f : M →ₗ[R] A) (a : A) :
    wordDegree (opLinearMap f) (MulOpposite.op a) = wordDegree f a := by
  simp only [wordDegree_def, mem_wordFiltration_opLinearMap_iff]

end WordDegreeSemiring

section WordDegreeRing

open wordFiltration

variable {R M A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Negation preserves `wordDegree`. -/
@[simp]
theorem wordDegree_neg (f : M →ₗ[R] A) (a : A) :
    wordDegree f (-a) = wordDegree f a := by
  simp only [wordDegree_def, neg_mem_iff]

/-- Ultrametric inequality for `wordDegree` under subtraction in an exhaustive word filtration. -/
theorem wordDegree_sub_le (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a b : A) :
    wordDegree f (a - b) ≤ max (wordDegree f a) (wordDegree f b) := by
  rw [sub_eq_add_neg, ← wordDegree_neg f b]
  exact wordDegree_add_le f a (-b)

/-- The homogeneous **leading symbol** of `a : A` in `AssociatedGraded f` at degree
`wordDegree f a`, for an exhaustive word filtration `f`. -/
noncomputable def leadingSymbol (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a : A) :
    AssociatedGraded f :=
  DirectSum.of (GradedPiece f) (wordDegree f a)
    (Submodule.Quotient.mk ⟨a, mem_wordFiltration_wordDegree f a⟩)

/-- Definitional equation for `PaperLib.Algebra.leadingSymbol`. -/
theorem leadingSymbol_def (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a : A) :
    leadingSymbol f a =
      DirectSum.of (GradedPiece f) (wordDegree f a)
        (Submodule.Quotient.mk ⟨a, mem_wordFiltration_wordDegree f a⟩) := by rfl

/-- The leading symbol of `0` in `AssociatedGraded f` is `0`. -/
@[simp]
theorem leadingSymbol_zero (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] :
    leadingSymbol f 0 = 0 := by
  rw [leadingSymbol_def]
  have h0 : (Submodule.Quotient.mk ⟨0, mem_wordFiltration_wordDegree f 0⟩ :
      GradedPiece f (wordDegree f 0)) = 0 :=
    (gradedPiece_mk_eq_zero_iff f _).mpr (Submodule.zero_mem _)
  rw [h0, map_zero]

/-- The leading symbol of `a` in `AssociatedGraded f` vanishes if and only if `a = 0`. -/
@[simp]
theorem leadingSymbol_eq_zero_iff (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)] (a : A) :
    leadingSymbol f a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ leadingSymbol_zero f⟩
  by_contra ha
  rw [leadingSymbol_def] at h
  have hmk : (Submodule.Quotient.mk ⟨a, mem_wordFiltration_wordDegree f a⟩ :
      GradedPiece f (wordDegree f a)) = 0 :=
    DirectSum.of_injective (wordDegree f a) (h.trans (map_zero _).symm)
  exact notMem_wordFiltrationPrevious_wordDegree f ha
    ((gradedPiece_mk_eq_zero_iff f _).mp hmk)

/-- When `AssociatedGraded f` has no zero divisors, `wordDegree f` is additive on nonzero
factors. -/
theorem wordDegree_mul (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)]
    [NoZeroDivisors (AssociatedGraded f)] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    wordDegree f (a * b) = wordDegree f a + wordDegree f b := by
  have hmem : a * b ∈ wordFiltration f (wordDegree f a + wordDegree f b) :=
    mul_mem_wordFiltration f (mem_wordFiltration_wordDegree f a)
      (mem_wordFiltration_wordDegree f b)
  have hprev : a * b ∉ wordFiltrationPrevious f (wordDegree f a + wordDegree f b) :=
    mul_notMem_wordFiltrationPrevious f
      (fun _ _ _ _ hx hy ↦ gradedMul_ne_zero_of_noZeroDivisors f hx hy)
      (mem_wordFiltration_wordDegree f a) (notMem_wordFiltrationPrevious_wordDegree f ha)
      (mem_wordFiltration_wordDegree f b) (notMem_wordFiltrationPrevious_wordDegree f hb)
  have hab : a * b ≠ 0 := fun h0 ↦ hprev (h0 ▸ Submodule.zero_mem _)
  exact (wordDegree_eq_iff f hab).mpr ⟨hmem, hprev⟩

private theorem of_gradedPiece_mk_eq {f : M →ₗ[R] A} {m n : ℕ} (h : m = n) (a : A)
    (hm : a ∈ wordFiltration f m) (hn : a ∈ wordFiltration f n) :
    DirectSum.of (GradedPiece f) m (Submodule.Quotient.mk ⟨a, hm⟩) =
      DirectSum.of (GradedPiece f) n (Submodule.Quotient.mk ⟨a, hn⟩) := by
  subst h
  rfl

/-- When `AssociatedGraded f` has no zero divisors, `leadingSymbol f` is multiplicative on all
`a, b : A`. -/
theorem leadingSymbol_mul (f : M →ₗ[R] A)
    [_root_.Algebra.Filtration.IsExhaustive (wordFiltration f)]
    [NoZeroDivisors (AssociatedGraded f)] (a b : A) :
    leadingSymbol f (a * b) = leadingSymbol f a * leadingSymbol f b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [leadingSymbol_def, leadingSymbol_def, leadingSymbol_def, associatedGraded_of_mul_of,
    gradedMul_apply_mk]
  exact of_gradedPiece_mk_eq (wordDegree_mul f ha hb) (a * b) _ _

end WordDegreeRing

/-! ### Comparison with internally `ℕ`-graded algebras -/

section GradedComparison

variable {R M A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- If `𝒜 0 = 1`, `LinearMap.range f = 𝒜 1`, and `𝒜 (n + 1) = 𝒜 1 * 𝒜 n` for all `n`, then
`LinearMap.range f ^ n = 𝒜 n` for every `n : ℕ`. -/
theorem range_pow_eq_of_gradedAlgebra {𝒜 : ℕ → Submodule R A} {f : M →ₗ[R] A}
    (h0 : 𝒜 0 = 1) (h1 : LinearMap.range f = 𝒜 1)
    (hsucc : ∀ n, 𝒜 (n + 1) = 𝒜 1 * 𝒜 n) :
    ∀ n, LinearMap.range f ^ n = 𝒜 n
  | 0 => by rw [pow_zero, h0]
  | n + 1 => by
    rw [pow_succ', range_pow_eq_of_gradedAlgebra h0 h1 hsucc n, hsucc, ← h1]

/-- When `LinearMap.range f ^ n = 𝒜 n` for all `n`, the `k`-th word-filtration step is the supremum
of `𝒜 i` for `i ≤ k`. -/
theorem wordFiltration_eq_iSup_grade {𝒜 : ℕ → Submodule R A} {f : M →ₗ[R] A}
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (k : ℕ) :
    wordFiltration f k = ⨆ i : {i : ℕ // i ≤ k}, 𝒜 (i : ℕ) := by
  rw [wordFiltration_eq_iSup_pow]
  exact iSup_congr fun i ↦ hpow i

private theorem wordFiltration_eq_grade_sup_previous {𝒜 : ℕ → Submodule R A} {f : M →ₗ[R] A}
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) :
    wordFiltration f n = 𝒜 n ⊔ wordFiltrationPrevious f n := by
  cases n with
  | zero =>
    rw [wordFiltration_zero, wordFiltrationPrevious_zero, sup_bot_eq, ← hpow 0, pow_zero]
  | succ k =>
    rw [wordFiltrationPrevious_succ, wordFiltration_succ_eq_sup, hpow (k + 1), sup_comm]

section WithGradedAlgebra

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {f : M →ₗ[R] A}

/-- In an internally `ℕ`-graded algebra `A` with `LinearMap.range f ^ n = 𝒜 n`, every element of
`wordFiltration f k` has zero homogeneous component in every degree `n > k`. -/
theorem coe_decompose_eq_zero_of_mem_wordFiltration
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) {k n : ℕ} (hkn : k < n)
    {x : A} (hx : x ∈ wordFiltration f k) :
    (DirectSum.decompose 𝒜 x n : A) = 0 := by
  rw [wordFiltration_eq_iSup_grade hpow] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i y hy => exact DirectSum.decompose_of_mem_ne 𝒜 hy (i.2.trans_lt hkn).ne
  | zero => simp
  | add y z _ _ hy hz => simp [DirectSum.decompose_add, hy, hz]

/-- In an internally `ℕ`-graded algebra `A` with `LinearMap.range f ^ n = 𝒜 n`, `𝒜 n` is disjoint
from `wordFiltrationPrevious f n`. -/
theorem disjoint_grade_wordFiltrationPrevious
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) :
    Disjoint (𝒜 n) (wordFiltrationPrevious f n) := by
  refine Submodule.disjoint_def.mpr fun x hxn hx ↦ ?_
  cases n with
  | zero => rwa [wordFiltrationPrevious_zero, Submodule.mem_bot] at hx
  | succ k =>
    rw [wordFiltrationPrevious_succ] at hx
    rw [← DirectSum.decompose_of_mem_same 𝒜 hxn]
    exact coe_decompose_eq_zero_of_mem_wordFiltration hpow (Nat.lt_succ_self k) hx

/-- In an internally `ℕ`-graded algebra `A` with `LinearMap.range f ^ n = 𝒜 n` for all `n`, the
word filtration generated by `f` is exhaustive. -/
theorem isExhaustive_of_range_pow_eq (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration f) := by
  classical
  refine ⟨top_unique fun x _ ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_
  exact range_pow_le_wordFiltration f n ((hpow n).symm ▸ (DirectSum.decompose 𝒜 x n).2)

namespace wordFiltration

/-- When `A` is internally graded by `𝒜` and `LinearMap.range f ^ n = 𝒜 n` for all `n`,
`GradedPiece f n` is canonically `R`-linearly equivalent to `𝒜 n`. -/
noncomputable def gradedPieceEquivGrade
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) :
    GradedPiece f n ≃ₗ[R] 𝒜 n :=
  Submodule.quotientEquivOfEqSup (wordFiltration f n) (𝒜 n) (wordFiltrationPrevious f n)
    (wordFiltration_eq_grade_sup_previous hpow n)
    (disjoint_grade_wordFiltrationPrevious hpow n)

/-- The inverse `(gradedPieceEquivGrade hpow n).symm` sends a homogeneous element of `𝒜 n` to its
quotient class in `GradedPiece f n`. -/
@[simp]
theorem gradedPieceEquivGrade_symm_apply
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) (x : 𝒜 n) :
    (gradedPieceEquivGrade hpow n).symm x =
      Submodule.Quotient.mk ⟨x, range_pow_le_wordFiltration f n ((hpow n).symm ▸ x.2)⟩ :=
  Submodule.quotientEquivOfEqSup_symm_apply _ _ _ _ _ x

/-- On a class represented by an element of `𝒜 n`, `gradedPieceEquivGrade hpow n` recovers that
element of `𝒜 n`. -/
@[simp]
theorem gradedPieceEquivGrade_apply_mk
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) (y : wordFiltration f n)
    (hy : (y : A) ∈ 𝒜 n) :
    gradedPieceEquivGrade hpow n (Submodule.Quotient.mk y) = ⟨y, hy⟩ :=
  Submodule.quotientEquivOfEqSup_apply_mk _ _ _ _ _ y hy

private noncomputable def associatedGradedLinearEquiv
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) :
    AssociatedGraded f ≃ₗ[R] A :=
  (lmapLinearEquiv _ _ (gradedPieceEquivGrade hpow)).trans
    (DirectSum.decomposeAlgEquiv 𝒜).symm.toLinearEquiv

private theorem associatedGradedLinearEquiv_of
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) (x : GradedPiece f n) :
    associatedGradedLinearEquiv hpow (DirectSum.of (GradedPiece f) n x) =
      (gradedPieceEquivGrade hpow n x : A) := by
  simp [associatedGradedLinearEquiv, lmapLinearEquiv_of]

private theorem associatedGradedLinearEquiv_one
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) :
    associatedGradedLinearEquiv hpow 1 = 1 := by
  rw [← associatedGraded_of_gradedOne, associatedGradedLinearEquiv_of, gradedOne_def]
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  rw [gradedPieceEquivGrade_apply_mk hpow 0 _ h1]

private theorem associatedGradedLinearEquiv_mul
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (x y : AssociatedGraded f) :
    associatedGradedLinearEquiv hpow (x * y) =
      associatedGradedLinearEquiv hpow x * associatedGradedLinearEquiv hpow y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
    | of j y =>
      obtain ⟨a, rfl⟩ := (gradedPieceEquivGrade hpow i).symm.surjective x
      obtain ⟨b, rfl⟩ := (gradedPieceEquivGrade hpow j).symm.surjective y
      rw [associatedGraded_of_mul_of, associatedGradedLinearEquiv_of,
        associatedGradedLinearEquiv_of, associatedGradedLinearEquiv_of,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        gradedPieceEquivGrade_symm_apply, gradedPieceEquivGrade_symm_apply,
        gradedMul_apply_mk]
      have hab : (a : A) * (b : A) ∈ 𝒜 (i + j) := SetLike.GradedMul.mul_mem a.2 b.2
      rw [gradedPieceEquivGrade_apply_mk hpow (i + j) _ hab]

/-- **Comparison with internally `ℕ`-graded algebras**: when `A` is internally graded by `𝒜` and
`LinearMap.range f ^ n = 𝒜 n` for every `n`, `AssociatedGraded f` is canonically isomorphic as an
`R`-algebra to `A`. -/
noncomputable def associatedGradedAlgEquiv
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) :
    AssociatedGraded f ≃ₐ[R] A :=
  AlgEquiv.ofLinearEquiv (associatedGradedLinearEquiv hpow)
    (associatedGradedLinearEquiv_one hpow)
    (associatedGradedLinearEquiv_mul hpow)

/-- On a homogeneous element in degree `n`, `associatedGradedAlgEquiv hpow` evaluates via
`gradedPieceEquivGrade hpow n`. -/
@[simp]
theorem associatedGradedAlgEquiv_of
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) (n : ℕ) (x : GradedPiece f n) :
    associatedGradedAlgEquiv hpow (DirectSum.of (GradedPiece f) n x) =
      (gradedPieceEquivGrade hpow n x : A) :=
  associatedGradedLinearEquiv_of hpow n x

/-- On an element `a ∈ 𝒜 n`, `(associatedGradedAlgEquiv hpow).symm` sends `a` to its degree-`n`
class in `AssociatedGraded f`. -/
theorem associatedGradedAlgEquiv_symm_of_mem
    (hpow : ∀ n, LinearMap.range f ^ n = 𝒜 n) {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    (associatedGradedAlgEquiv hpow).symm a =
      DirectSum.of (GradedPiece f) n
        (Submodule.Quotient.mk ⟨a, range_pow_le_wordFiltration f n ((hpow n).symm ▸ ha)⟩) := by
  apply (associatedGradedAlgEquiv hpow).injective
  rw [AlgEquiv.apply_symm_apply, associatedGradedAlgEquiv_of,
    gradedPieceEquivGrade_apply_mk _ _ _ ha]

end wordFiltration

end WithGradedAlgebra

end GradedComparison

/-! ### Polynomial generator witness and non-vacuity -/

section PolynomialWitness

/-- The `R`-linear generator map `r ↦ Polynomial.monomial 1 r` on univariate polynomials `R[X]`. -/
noncomputable def polyGenLinearMap (R : Type*) [CommSemiring R] : R →ₗ[R] R[X] :=
  Polynomial.monomial 1

/-- Definitional equation for `PaperLib.Algebra.polyGenLinearMap`. -/
theorem polyGenLinearMap_def (R : Type*) [CommSemiring R] :
    polyGenLinearMap R = Polynomial.monomial 1 := by rfl

/-- Evaluating `polyGenLinearMap R` at `r` yields `Polynomial.monomial 1 r`. -/
@[simp, grind =]
theorem polyGenLinearMap_apply {R : Type*} [CommSemiring R] (r : R) :
    polyGenLinearMap R r = Polynomial.monomial 1 r := by rfl

private theorem prod_map_polyGenLinearMap {R : Type*} [CommSemiring R] (l : List R) :
    (l.map (polyGenLinearMap R)).prod = Polynomial.monomial l.length l.prod := by
  induction l with
  | nil => simp [Polynomial.monomial_zero_left]
  | cons r l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.prod_cons, ih,
      polyGenLinearMap_apply, Polynomial.monomial_mul_monomial, Nat.add_comm 1 l.length]

/-- A polynomial `p : R[X]` belongs to `wordFiltration (polyGenLinearMap R) k` iff
`p.degree ≤ k`. -/
@[simp, grind =]
theorem mem_wordFiltration_polyGenLinearMap_iff {R : Type*} [CommSemiring R]
    {p : R[X]} {k : ℕ} :
    p ∈ wordFiltration (polyGenLinearMap R) k ↔ p.degree ≤ k := by
  constructor
  · let degSub : Submodule R R[X] :=
      { carrier := {q : R[X] | q.degree ≤ k}
        add_mem' := fun ha hb ↦ (Polynomial.degree_add_le _ _).trans (max_le ha hb)
        zero_mem' := by simp
        smul_mem' := fun r q hq ↦ (Polynomial.degree_smul_le r q).trans hq }
    have hle : wordFiltration (polyGenLinearMap R) k ≤ degSub := by
      refine (wordFiltration_le_iff (polyGenLinearMap R)).mpr fun l hl ↦ ?_
      change ((l.map (polyGenLinearMap R)).prod).degree ≤ k
      rw [prod_map_polyGenLinearMap]
      exact (Polynomial.degree_monomial_le l.length l.prod).trans (Nat.cast_le.mpr hl)
    exact fun hp ↦ hle hp
  · intro hp
    rw [p.as_sum_range' (k + 1) (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp))]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmon : Polynomial.monomial i (p.coeff i) =
        Polynomial.C (p.coeff i) * ((List.replicate i (1 : R)).map (polyGenLinearMap R)).prod := by
      rw [prod_map_polyGenLinearMap, List.length_replicate, List.prod_replicate, one_pow,
        Polynomial.C_mul_monomial, mul_one]
    rw [hmon, ← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (prod_map_mem_wordFiltration (polyGenLinearMap R) (by simpa using hi_le))

/-- `polyGenLinearMap R` generates an exhaustive word filtration on `R[X]` over every commutative
semiring `R`. -/
instance instIsExhaustivePolyGenLinearMap (R : Type*) [CommSemiring R] :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration (polyGenLinearMap R)) := by
  refine ⟨top_unique fun p _ ↦ Submodule.mem_iSup_of_mem p.natDegree ?_⟩
  rw [mem_wordFiltration_polyGenLinearMap_iff]
  exact Polynomial.degree_le_natDegree

/-- Over any commutative semiring `R`, `wordDegree (polyGenLinearMap R)` on `R[X]` recovers
`Polynomial.natDegree`. -/
@[simp]
theorem wordDegree_polyGenLinearMap {R : Type*} [CommSemiring R] (p : R[X]) :
    wordDegree (polyGenLinearMap R) p = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | _hp
  · simp
  · refine le_antisymm
      (wordDegree_le_of_mem (polyGenLinearMap R)
        (mem_wordFiltration_polyGenLinearMap_iff.mpr Polynomial.degree_le_natDegree)) ?_
    have hmem := mem_wordFiltration_wordDegree (polyGenLinearMap R) p
    rw [mem_wordFiltration_polyGenLinearMap_iff] at hmem
    exact Polynomial.natDegree_le_of_degree_le hmem

/-- Positive non-vacuity witness: `polyGenLinearMap ℤ` generates an exhaustive word filtration on
`ℤ[X]`. -/
theorem isExhaustive_polyGenLinearMap_int :
    _root_.Algebra.Filtration.IsExhaustive (wordFiltration (polyGenLinearMap ℤ)) :=
  inferInstance

/-- Negative non-tautology witness: `0 : ℤ →ₗ[ℤ] ℤ[X]` does not generate an exhaustive word
filtration on `ℤ[X]`. -/
theorem not_isExhaustive_zero_poly_int :
    ¬ _root_.Algebra.Filtration.IsExhaustive (wordFiltration (0 : ℤ →ₗ[ℤ] ℤ[X])) := by
  intro h
  have hx : (Polynomial.X : ℤ[X]) ∈ ⨆ k, wordFiltration (0 : ℤ →ₗ[ℤ] ℤ[X]) k := by
    rw [h.iSup_eq_top]
    trivial
  have hle : (⨆ k, wordFiltration (0 : ℤ →ₗ[ℤ] ℤ[X]) k) ≤ 1 :=
    iSup_le fun k ↦ le_of_eq (wordFiltration_zero_map k)
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (hle hx)
  rw [Polynomial.algebraMap_eq] at hr
  have h1 := congrArg (fun q : ℤ[X] ↦ q.coeff 1) hr
  rw [Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one] at h1
  exact zero_ne_one h1

end PolynomialWitness

end PaperLib.Algebra
