/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.RingTheory.GeneralizedInverse.Drazin

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Range–Kernel Oblique Projections and Generalized Inverses

This module bridges Penrose generalized inverses
(`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), algebraic Drazin and group inverses
(`PaperLib.RingTheory.GeneralizedInverse.Drazin`), and Mathlib's module projection theory
(`Mathlib.LinearAlgebra.Projection`). All proofs rely solely on standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.IsInnerInverse`:
  operator-level `{1}`-inverse $A \circ G \circ A = A$.
* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.IsOuterInverse`:
  operator-level `{2}`-inverse $G \circ A \circ G = G$.
* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.IsReflexiveInverse`:
  operator-level `{1,2}`-reflexive inverse $A \circ G \circ A = A \land G \circ A \circ G = G$.
* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.obliqueProjOfReflexiveInverse` and
  `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.domainObliqueProjOfReflexiveInverse`:
  oblique idempotent projections induced by a reflexive `{1,2}`-inverse.
* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.reflexiveInverseOfComplements`,
  `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.reflexiveInverseEquivComplements`, and
  `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.reflexiveInverseEquivObliqueProjs`:
  prescribed range/kernel constructions and exact bijections with pairs of complements and oblique
  projections.
* `PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.IsDrazinReflexiveInverse`:
  commuting `{1,2}`-reflexive (group) inverse of an endomorphism.

## Main results

* Algebraic calculus (`isReflexiveInverse_comm`, zero, `LinearEquiv`, reflexive sandwich
  reduction, conjugation invariance via `LinearEquiv.arrowCongrAddEquiv`) and the exact matrix
  bridge `isReflexiveInverse_mulVecLin_iff`.
* Idempotence of $A \circ G$ and $G \circ A$, range/kernel identifications
  $\mathrm{im}(A \circ G) = \mathrm{im}(A)$, $\ker(A \circ G) = \ker(G)$,
  $\mathrm{im}(G \circ A) = \mathrm{im}(G)$, $\ker(G \circ A) = \ker(A)$, and direct-sum
  complement splittings $F = \mathrm{im}(A) \oplus \ker(G)$ and
  $E = \mathrm{im}(G) \oplus \ker(A)$.
* Group-invertibility complement criterion `isGroupInvertible_iff_isCompl_range_ker`:
  `IsGroupInvertible A ↔ IsCompl (LinearMap.range A) (LinearMap.ker A)`.
* Index-$k$ Drazin projection characterization
  `IsDrazinInverseOf.comp_eq_projection_pow` and converse
  `isDrazinInvertible_iff_exists_isCompl_pow` (for `1 ≤ k`), plus matrix `mulVecLin` bridges.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* M. P. Drazin, *Pseudo-inverses in associative rings and semigroups*, Amer. Math. Monthly **65**
  (1958), 506–514, doi:10.1080/00029890.1958.11991949.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2012,
  doi:10.1017/cbo9781139020411.
* [S. Axler, *Linear Algebra Done Right*][axler2024], 4th ed., Springer, 2024,
  doi:10.1007/978-3-031-41026-0.
-/

public section

namespace PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge

/-! ### 1. Operator-level `{1}`-, `{2}`-, and `{1,2}`-reflexive generalized inverses -/

section SemiringOperators

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

/-- An `R`-linear map `G : F →ₗ[R] E` is an inner (`{1}`-) generalized inverse of `A : E →ₗ[R] F`
if `A ∘ₗ G ∘ₗ A = A`. -/
@[expose] def IsInnerInverse (A : E →ₗ[R] F) (G : F →ₗ[R] E) : Prop :=
  A ∘ₗ G ∘ₗ A = A

/-- Definitional unfolding of `IsInnerInverse`. -/
theorem isInnerInverse_def (A : E →ₗ[R] F) (G : F →ₗ[R] E) :
    IsInnerInverse A G ↔ A ∘ₗ G ∘ₗ A = A :=
  Iff.rfl

/-- Equational characterization of `IsInnerInverse`. -/
@[simp, grind =] theorem isInnerInverse_iff {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsInnerInverse A G ↔ A ∘ₗ G ∘ₗ A = A :=
  Iff.rfl

/-- Pointwise characterization of `IsInnerInverse`. -/
theorem isInnerInverse_iff_forall {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsInnerInverse A G ↔ ∀ x : E, A (G (A x)) = A x :=
  LinearMap.ext_iff

/-- Unpacks `IsInnerInverse A G` as `A ∘ₗ G ∘ₗ A = A`. -/
theorem IsInnerInverse.comp_comp_eq_self {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : A ∘ₗ G ∘ₗ A = A :=
  h

/-- Pointwise evaluation `A (G (A x)) = A x` of an inner inverse `G` of `A`. -/
theorem IsInnerInverse.apply_apply_apply {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) (x : E) : A (G (A x)) = A x :=
  LinearMap.congr_fun h x

/-- An `R`-linear map `G : F →ₗ[R] E` is an outer (`{2}`-) generalized inverse of `A : E →ₗ[R] F`
if `G ∘ₗ A ∘ₗ G = G`. -/
@[expose] def IsOuterInverse (A : E →ₗ[R] F) (G : F →ₗ[R] E) : Prop :=
  G ∘ₗ A ∘ₗ G = G

/-- Definitional unfolding of `IsOuterInverse`. -/
theorem isOuterInverse_def (A : E →ₗ[R] F) (G : F →ₗ[R] E) :
    IsOuterInverse A G ↔ G ∘ₗ A ∘ₗ G = G :=
  Iff.rfl

/-- Equational characterization of `IsOuterInverse`. -/
@[simp, grind =] theorem isOuterInverse_iff {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsOuterInverse A G ↔ G ∘ₗ A ∘ₗ G = G :=
  Iff.rfl

/-- Pointwise characterization of `IsOuterInverse`. -/
theorem isOuterInverse_iff_forall {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsOuterInverse A G ↔ ∀ y : F, G (A (G y)) = G y :=
  LinearMap.ext_iff

/-- `G` is an outer `{2}`-inverse of `A` if and only if `A` is an inner `{1}`-inverse of `G`. -/
theorem isOuterInverse_iff_isInnerInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsOuterInverse A G ↔ IsInnerInverse G A :=
  Iff.rfl

/-- Unpacks `IsOuterInverse A G` as `G ∘ₗ A ∘ₗ G = G`. -/
theorem IsOuterInverse.comp_comp_eq_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsOuterInverse A G) : G ∘ₗ A ∘ₗ G = G :=
  h

/-- Pointwise evaluation `G (A (G y)) = G y` of an outer inverse `G` of `A`. -/
theorem IsOuterInverse.apply_apply_apply {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsOuterInverse A G) (y : F) : G (A (G y)) = G y :=
  LinearMap.congr_fun h y

/-- An `R`-linear map `G : F →ₗ[R] E` is a reflexive (`{1,2}`-) generalized inverse of
`A : E →ₗ[R] F` if `A ∘ₗ G ∘ₗ A = A` and `G ∘ₗ A ∘ₗ G = G`. -/
@[expose] def IsReflexiveInverse (A : E →ₗ[R] F) (G : F →ₗ[R] E) : Prop :=
  A ∘ₗ G ∘ₗ A = A ∧ G ∘ₗ A ∘ₗ G = G

/-- Definitional unfolding of `IsReflexiveInverse`. -/
theorem isReflexiveInverse_def (A : E →ₗ[R] F) (G : F →ₗ[R] E) :
    IsReflexiveInverse A G ↔ A ∘ₗ G ∘ₗ A = A ∧ G ∘ₗ A ∘ₗ G = G :=
  Iff.rfl

/-- Equational characterization of `IsReflexiveInverse`. -/
@[simp, grind =] theorem isReflexiveInverse_iff {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsReflexiveInverse A G ↔ A ∘ₗ G ∘ₗ A = A ∧ G ∘ₗ A ∘ₗ G = G :=
  Iff.rfl

/-- `G` is a reflexive `{1,2}`-inverse of `A` iff `G` is both an inner and an outer inverse of `A`.
-/
theorem isReflexiveInverse_iff_inner_and_outer {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsReflexiveInverse A G ↔ IsInnerInverse A G ∧ IsOuterInverse A G :=
  Iff.rfl

/-- Projects a `{1,2}`-reflexive inverse to an inner `{1}`-inverse. -/
theorem IsReflexiveInverse.isInnerInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsInnerInverse A G :=
  h.1

/-- Projects a `{1,2}`-reflexive inverse to an outer `{2}`-inverse. -/
theorem IsReflexiveInverse.isOuterInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsOuterInverse A G :=
  h.2

/-- Symmetry of reflexive `{1,2}`-inverses: `IsReflexiveInverse A G` implies
`IsReflexiveInverse G A`. -/
theorem IsReflexiveInverse.symm {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsReflexiveInverse G A :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `IsReflexiveInverse`. -/
theorem isReflexiveInverse_comm {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsReflexiveInverse A G ↔ IsReflexiveInverse G A :=
  ⟨IsReflexiveInverse.symm, IsReflexiveInverse.symm⟩

/-- Every linear map `G : F →ₗ[R] E` is an inner `{1}`-inverse of `0 : E →ₗ[R] F`. -/
theorem isInnerInverse_zero (G : F →ₗ[R] E) : IsInnerInverse (0 : E →ₗ[R] F) G := by
  ext; simp

/-- The zero map `0 : F →ₗ[R] E` is an outer `{2}`-inverse of every `A : E →ₗ[R] F`. -/
theorem isOuterInverse_zero (A : E →ₗ[R] F) : IsOuterInverse A (0 : F →ₗ[R] E) := by
  ext; simp

/-- The zero map `0 : F →ₗ[R] E` is a `{1,2}`-reflexive inverse of `0 : E →ₗ[R] F`. -/
theorem isReflexiveInverse_zero :
    IsReflexiveInverse (0 : E →ₗ[R] F) (0 : F →ₗ[R] E) :=
  ⟨isInnerInverse_zero 0, isOuterInverse_zero 0⟩

/-- The zero map `0 : F →ₗ[R] E` is a `{1,2}`-reflexive inverse of `A` if and only if `A = 0`. -/
theorem isReflexiveInverse_zero_right_iff {A : E →ₗ[R] F} :
    IsReflexiveInverse A (0 : F →ₗ[R] E) ↔ A = 0 := by
  simp [isReflexiveInverse_iff, eq_comm]

/-- The identity map is an inner `{1}`-inverse of itself. -/
theorem isInnerInverse_id : IsInnerInverse (LinearMap.id : E →ₗ[R] E) LinearMap.id :=
  rfl

/-- The identity map is an outer `{2}`-inverse of itself. -/
theorem isOuterInverse_id : IsOuterInverse (LinearMap.id : E →ₗ[R] E) LinearMap.id :=
  rfl

/-- The identity map is a `{1,2}`-reflexive inverse of itself. -/
theorem isReflexiveInverse_id :
    IsReflexiveInverse (LinearMap.id : E →ₗ[R] E) LinearMap.id :=
  ⟨rfl, rfl⟩

/-- The inverse of a `LinearEquiv` is a `{1,2}`-reflexive inverse of the forward map. -/
theorem isReflexiveInverse_linearEquiv (e : E ≃ₗ[R] F) :
    IsReflexiveInverse e.toLinearMap e.symm.toLinearMap :=
  ⟨LinearMap.ext fun x ↦ by simp, LinearMap.ext fun y ↦ by simp⟩

/-- Reflexive reduction: if `G` is an inner `{1}`-inverse of `A`, then `G ∘ₗ A ∘ₗ G` is a
`{1,2}`-reflexive inverse of `A`. -/
theorem IsInnerInverse.isReflexiveInverse_comp_comp {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : IsReflexiveInverse A (G ∘ₗ A ∘ₗ G) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · simp [h.apply_apply_apply x]
  · simp [h.apply_apply_apply (G y)]

/-- Conjugation functoriality for `IsInnerInverse` via `LinearEquiv.arrowCongrAddEquiv`. -/
theorem isInnerInverse_arrowCongrAddEquiv_iff {E' F' : Type*}
    [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']
    (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[R] F') {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsInnerInverse (e₁.arrowCongrAddEquiv e₂ A : E' →ₗ[R] F')
      (e₂.arrowCongrAddEquiv e₁ G : F' →ₗ[R] E') ↔ IsInnerInverse A G := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ e₂.injective ?_,
    fun h ↦ LinearMap.ext fun x' ↦ ?_⟩
  · simpa [LinearEquiv.arrowCongrAddEquiv_apply] using h.apply_apply_apply (e₁ x)
  · simpa [LinearEquiv.arrowCongrAddEquiv_apply] using
      congrArg e₂ (h.apply_apply_apply (e₁.symm x'))

/-- Conjugation functoriality for `IsOuterInverse` via `LinearEquiv.arrowCongrAddEquiv`. -/
theorem isOuterInverse_arrowCongrAddEquiv_iff {E' F' : Type*}
    [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']
    (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[R] F') {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsOuterInverse (e₁.arrowCongrAddEquiv e₂ A : E' →ₗ[R] F')
      (e₂.arrowCongrAddEquiv e₁ G : F' →ₗ[R] E') ↔ IsOuterInverse A G :=
  isInnerInverse_arrowCongrAddEquiv_iff e₂ e₁

/-- Conjugation functoriality for `IsReflexiveInverse` via `LinearEquiv.arrowCongrAddEquiv`. -/
theorem isReflexiveInverse_arrowCongrAddEquiv_iff {E' F' : Type*}
    [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']
    (e₁ : E ≃ₗ[R] E') (e₂ : F ≃ₗ[R] F') {A : E →ₗ[R] F} {G : F →ₗ[R] E} :
    IsReflexiveInverse (e₁.arrowCongrAddEquiv e₂ A : E' →ₗ[R] F')
      (e₂.arrowCongrAddEquiv e₁ G : F' →ₗ[R] E') ↔ IsReflexiveInverse A G := by
  rw [isReflexiveInverse_iff_inner_and_outer, isReflexiveInverse_iff_inner_and_outer,
    isInnerInverse_arrowCongrAddEquiv_iff, isOuterInverse_arrowCongrAddEquiv_iff]

/-- Conjugation functoriality for `IsInnerInverse` on endomorphisms via `LinearEquiv.conjRingEquiv`.
-/
theorem isInnerInverse_conjRingEquiv_iff {E' : Type*} [AddCommMonoid E'] [Module R E']
    (e : E ≃ₗ[R] E') {A G : Module.End R E} :
    IsInnerInverse (e.conjRingEquiv A) (e.conjRingEquiv G) ↔ IsInnerInverse A G :=
  isInnerInverse_arrowCongrAddEquiv_iff e e

/-- Conjugation functoriality for `IsReflexiveInverse` on endomorphisms via
`LinearEquiv.conjRingEquiv`. -/
theorem isReflexiveInverse_conjRingEquiv_iff {E' : Type*} [AddCommMonoid E'] [Module R E']
    (e : E ≃ₗ[R] E') {A G : Module.End R E} :
    IsReflexiveInverse (e.conjRingEquiv A) (e.conjRingEquiv G) ↔ IsReflexiveInverse A G :=
  isReflexiveInverse_arrowCongrAddEquiv_iff e e

end SemiringOperators

section MatrixOperatorBridge

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Exact bridge between operator `{1}`-inverses of `A.mulVecLin` and matrix `{1}`-inverses. -/
theorem isInnerInverse_mulVecLin_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse A.mulVecLin G.mulVecLin ↔ Matrix.IsInnerInverse A G := by
  classical
  rw [isInnerInverse_iff, Matrix.isInnerInverse_iff, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, Matrix.mul_assoc, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply']
  exact Matrix.toLin'.injective.eq_iff

/-- Exact bridge between operator `{2}`-inverses of `A.mulVecLin` and matrix `{2}`-inverses. -/
theorem isOuterInverse_mulVecLin_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse A.mulVecLin G.mulVecLin ↔ Matrix.IsOuterInverse A G :=
  isInnerInverse_mulVecLin_iff

/-- Exact bridge between operator `{1,2}`-reflexive inverses of `A.mulVecLin` and matrix
`{1,2}`-reflexive inverses. -/
theorem isReflexiveInverse_mulVecLin_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse A.mulVecLin G.mulVecLin ↔ Matrix.IsReflexiveInverse A G := by
  rw [isReflexiveInverse_iff_inner_and_outer, Matrix.isReflexiveInverse_iff_inner_and_outer,
    isInnerInverse_mulVecLin_iff, isOuterInverse_mulVecLin_iff]

end MatrixOperatorBridge

/-! ### 2. Oblique idempotent projections of `{1,2}`-inverses -/

section ObliqueProjections

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- If `G` is an inner `{1}`-inverse of `A`, then `A ∘ₗ G` is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_comp_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : IsIdempotentElem (A ∘ₗ G) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  exact LinearMap.ext fun y ↦ h.apply_apply_apply (G y)

/-- If `G` is an inner `{1}`-inverse of `A`, then `G ∘ₗ A` is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_comp_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : IsIdempotentElem (G ∘ₗ A) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  exact LinearMap.ext fun x ↦ congrArg G (h.apply_apply_apply x)

/-- If `G` is an inner `{1}`-inverse of `A`, then `LinearMap.range (A ∘ₗ G) = LinearMap.range A`.
-/
theorem IsInnerInverse.range_comp_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : LinearMap.range (A ∘ₗ G) = LinearMap.range A := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.comp_apply]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨G z, hz⟩, fun ⟨x, hx⟩ ↦ ⟨A x, (h.apply_apply_apply x).trans hx⟩⟩

/-- If `G` is an inner `{1}`-inverse of `A`, then `LinearMap.ker (G ∘ₗ A) = LinearMap.ker A`. -/
theorem IsInnerInverse.ker_comp_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsInnerInverse A G) : LinearMap.ker (G ∘ₗ A) = LinearMap.ker A := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun hga ↦ by rw [← h.apply_apply_apply x, hga, map_zero],
    fun ha ↦ by rw [ha, map_zero]⟩

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`, `A ∘ₗ G` is idempotent. -/
theorem IsReflexiveInverse.isIdempotentElem_comp_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsIdempotentElem (A ∘ₗ G) :=
  h.isInnerInverse.isIdempotentElem_comp_right

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`, `G ∘ₗ A` is idempotent. -/
theorem IsReflexiveInverse.isIdempotentElem_comp_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsIdempotentElem (G ∘ₗ A) :=
  h.isInnerInverse.isIdempotentElem_comp_left

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`,
`LinearMap.range (A ∘ₗ G) = LinearMap.range A`. -/
theorem IsReflexiveInverse.range_comp_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : LinearMap.range (A ∘ₗ G) = LinearMap.range A :=
  h.isInnerInverse.range_comp_right

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`,
`LinearMap.ker (A ∘ₗ G) = LinearMap.ker G`. -/
theorem IsReflexiveInverse.ker_comp_right {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : LinearMap.ker (A ∘ₗ G) = LinearMap.ker G :=
  h.symm.isInnerInverse.ker_comp_left

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`,
`LinearMap.range (G ∘ₗ A) = LinearMap.range G`. -/
theorem IsReflexiveInverse.range_comp_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : LinearMap.range (G ∘ₗ A) = LinearMap.range G :=
  h.symm.isInnerInverse.range_comp_right

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`,
`LinearMap.ker (G ∘ₗ A) = LinearMap.ker A`. -/
theorem IsReflexiveInverse.ker_comp_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : LinearMap.ker (G ∘ₗ A) = LinearMap.ker A :=
  h.isInnerInverse.ker_comp_left

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`, the range of `A` and kernel of
`G` are complementary submodules of `F`. -/
theorem IsReflexiveInverse.isCompl_range_ker {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsCompl (LinearMap.range A) (LinearMap.ker G) := by
  rw [← h.range_comp_right, ← h.ker_comp_right]
  exact LinearMap.IsIdempotentElem.isCompl h.isIdempotentElem_comp_right

/-- For a `{1,2}`-reflexive inverse `h : IsReflexiveInverse A G`, the range of `G` and kernel of
`A` are complementary submodules of `E`. -/
theorem IsReflexiveInverse.isCompl_range_ker_left {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsCompl (LinearMap.range G) (LinearMap.ker A) :=
  h.symm.isCompl_range_ker

/-- The oblique codomain projection onto `LinearMap.range A` along `LinearMap.ker G` induced by a
`{1,2}`-reflexive inverse `G` of `A`. -/
@[expose]
noncomputable def obliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : Module.End R F :=
  (LinearMap.range A).projection (LinearMap.ker G) h.isCompl_range_ker

/-- Definitional unfolding of `obliqueProjOfReflexiveInverse`. -/
theorem obliqueProjOfReflexiveInverse_def {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    obliqueProjOfReflexiveInverse h =
      (LinearMap.range A).projection (LinearMap.ker G) h.isCompl_range_ker :=
  rfl

/-- The oblique codomain projection `obliqueProjOfReflexiveInverse h` equals `A ∘ₗ G`. -/
@[simp, grind =] theorem obliqueProjOfReflexiveInverse_eq_comp {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : obliqueProjOfReflexiveInverse h = A ∘ₗ G := by
  rw [obliqueProjOfReflexiveInverse_def]
  refine (LinearMap.IsIdempotentElem.ext_iff
    (Submodule.isIdempotentElem_projection h.isCompl_range_ker)
    h.isIdempotentElem_comp_right).mpr ⟨?_, ?_⟩
  · rw [Submodule.range_projection, h.range_comp_right]
  · rw [Submodule.ker_projection, h.ker_comp_right]

/-- The range of `obliqueProjOfReflexiveInverse h` is `LinearMap.range A`. -/
theorem range_obliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.range (obliqueProjOfReflexiveInverse h) = LinearMap.range A := by
  rw [obliqueProjOfReflexiveInverse_def, Submodule.range_projection]

/-- The kernel of `obliqueProjOfReflexiveInverse h` is `LinearMap.ker G`. -/
theorem ker_obliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.ker (obliqueProjOfReflexiveInverse h) = LinearMap.ker G := by
  rw [obliqueProjOfReflexiveInverse_def, Submodule.ker_projection]

/-- `obliqueProjOfReflexiveInverse h` is idempotent. -/
theorem isIdempotentElem_obliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : IsIdempotentElem (obliqueProjOfReflexiveInverse h) := by
  rw [obliqueProjOfReflexiveInverse_def]
  exact Submodule.isIdempotentElem_projection h.isCompl_range_ker

/-- `obliqueProjOfReflexiveInverse h` is a projection onto `LinearMap.range A`. -/
theorem isProj_obliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.IsProj (LinearMap.range A) (obliqueProjOfReflexiveInverse h) := by
  rw [← range_obliqueProjOfReflexiveInverse h]
  exact LinearMap.IsIdempotentElem.isProj_range _
    (isIdempotentElem_obliqueProjOfReflexiveInverse h)

/-- The dual oblique domain projection onto `LinearMap.range G` along `LinearMap.ker A` induced by
a `{1,2}`-reflexive inverse `G` of `A`. -/
@[expose]
noncomputable def domainObliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) : Module.End R E :=
  (LinearMap.range G).projection (LinearMap.ker A) h.isCompl_range_ker_left

/-- Definitional unfolding of `domainObliqueProjOfReflexiveInverse`. -/
theorem domainObliqueProjOfReflexiveInverse_def {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    domainObliqueProjOfReflexiveInverse h =
      (LinearMap.range G).projection (LinearMap.ker A) h.isCompl_range_ker_left :=
  rfl

/-- The dual oblique domain projection `domainObliqueProjOfReflexiveInverse h` equals `G ∘ₗ A`. -/
@[simp, grind =] theorem domainObliqueProjOfReflexiveInverse_eq_comp {A : E →ₗ[R] F}
    {G : F →ₗ[R] E} (h : IsReflexiveInverse A G) :
    domainObliqueProjOfReflexiveInverse h = G ∘ₗ A :=
  obliqueProjOfReflexiveInverse_eq_comp h.symm

/-- The range of `domainObliqueProjOfReflexiveInverse h` is `LinearMap.range G`. -/
theorem range_domainObliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.range (domainObliqueProjOfReflexiveInverse h) = LinearMap.range G :=
  range_obliqueProjOfReflexiveInverse h.symm

/-- The kernel of `domainObliqueProjOfReflexiveInverse h` is `LinearMap.ker A`. -/
theorem ker_domainObliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.ker (domainObliqueProjOfReflexiveInverse h) = LinearMap.ker A :=
  ker_obliqueProjOfReflexiveInverse h.symm

/-- `domainObliqueProjOfReflexiveInverse h` is idempotent. -/
theorem isIdempotentElem_domainObliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    IsIdempotentElem (domainObliqueProjOfReflexiveInverse h) :=
  isIdempotentElem_obliqueProjOfReflexiveInverse h.symm

/-- `domainObliqueProjOfReflexiveInverse h` is a projection onto `LinearMap.range G`. -/
theorem isProj_domainObliqueProjOfReflexiveInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    (h : IsReflexiveInverse A G) :
    LinearMap.IsProj (LinearMap.range G) (domainObliqueProjOfReflexiveInverse h) :=
  isProj_obliqueProjOfReflexiveInverse h.symm

end ObliqueProjections

/-! ### 3. Prescribed complements, uniqueness, and exact bijections -/

section ComplementBijection

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Given a complement `S ≤ E` of `LinearMap.ker A` and a complement `T ≤ F` of
`LinearMap.range A`, `reflexiveInverseOfComplements A S T hS hT` is the unique `{1,2}`-reflexive
inverse of `A` with range `S` and kernel `T`. -/
@[expose] noncomputable def reflexiveInverseOfComplements (A : E →ₗ[R] F)
    (S : Submodule R E) (T : Submodule R F)
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) : F →ₗ[R] E :=
  S.subtype ∘ₗ (A.kerComplementEquivRange hS).symm.toLinearMap ∘ₗ
    (LinearMap.range A).projectionOnto T hT

/-- Definitional unfolding of `reflexiveInverseOfComplements`. -/
theorem reflexiveInverseOfComplements_def (A : E →ₗ[R] F)
    (S : Submodule R E) (T : Submodule R F)
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    reflexiveInverseOfComplements A S T hS hT =
      S.subtype ∘ₗ (A.kerComplementEquivRange hS).symm.toLinearMap ∘ₗ
        (LinearMap.range A).projectionOnto T hT :=
  rfl

private lemma apply_kerComplementEquivRange_symm_coe (A : E →ₗ[R] F) {S : Submodule R E}
    (hS : IsCompl S (LinearMap.ker A)) (y : LinearMap.range A) :
    A ((A.kerComplementEquivRange hS).symm y : E) = (y : F) :=
  congrArg Subtype.val ((A.kerComplementEquivRange hS).apply_symm_apply y)

private lemma kerComplementEquivRange_symm_apply_mem (A : E →ₗ[R] F) {S : Submodule R E}
    (hS : IsCompl S (LinearMap.ker A)) {x : E} (hx : x ∈ S) :
    (A.kerComplementEquivRange hS).symm ⟨A x, LinearMap.mem_range_self A x⟩ = ⟨x, hx⟩ := by
  let e := A.kerComplementEquivRange hS
  have hval : (⟨A x, LinearMap.mem_range_self A x⟩ : LinearMap.range A) = e ⟨x, hx⟩ :=
    Subtype.ext rfl
  rw [hval]
  exact e.symm_apply_apply ⟨x, hx⟩

/-- `reflexiveInverseOfComplements A S T hS hT` vanishes on `T`. -/
theorem reflexiveInverseOfComplements_apply_of_mem_right (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T)
    {y : F} (hy : y ∈ T) :
    reflexiveInverseOfComplements A S T hS hT y = 0 := by
  rw [reflexiveInverseOfComplements_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_right hT hy, map_zero, map_zero]

/-- `reflexiveInverseOfComplements A S T hS hT` sends `A x` to `x` for every `x ∈ S`. -/
theorem reflexiveInverseOfComplements_apply_of_mem_left (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T)
    {x : E} (hx : x ∈ S) :
    reflexiveInverseOfComplements A S T hS hT (A x) = x := by
  rw [reflexiveInverseOfComplements_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_left hT (LinearMap.mem_range_self A x)]
  exact congrArg Subtype.val (kerComplementEquivRange_symm_apply_mem A hS hx)

/-- Post-composing `reflexiveInverseOfComplements A S T hS hT` with `A` recovers the projection
onto `LinearMap.range A` along `T`. -/
@[simp] theorem comp_reflexiveInverseOfComplements (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    A ∘ₗ reflexiveInverseOfComplements A S T hS hT = (LinearMap.range A).projection T hT := by
  ext y
  exact apply_kerComplementEquivRange_symm_coe A hS ((LinearMap.range A).projectionOnto T hT y)

/-- Pre-composing `reflexiveInverseOfComplements A S T hS hT` with `A` recovers the projection
onto `S` along `LinearMap.ker A`. -/
@[simp] theorem reflexiveInverseOfComplements_comp (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    reflexiveInverseOfComplements A S T hS hT ∘ₗ A = S.projection (LinearMap.ker A) hS := by
  ext x
  obtain ⟨s, hs, k, hk, rfl⟩ := Submodule.mem_sup.mp
    (hS.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ S ⊔ LinearMap.ker A)
  have hAk : A k = 0 := hk
  rw [LinearMap.comp_apply, map_add, hAk, add_zero,
    reflexiveInverseOfComplements_apply_of_mem_left A hS hT hs, map_add,
    Submodule.projection_apply_of_mem_left hS hs,
    Submodule.projection_apply_of_mem_right hS hk, add_zero]

/-- `reflexiveInverseOfComplements A S T hS hT` is a `{1,2}`-reflexive inverse of `A`. -/
theorem isReflexiveInverse_reflexiveInverseOfComplements (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    IsReflexiveInverse A (reflexiveInverseOfComplements A S T hS hT) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · have hcomp := LinearMap.congr_fun (comp_reflexiveInverseOfComplements A hS hT) (A x)
    rw [LinearMap.comp_apply,
      Submodule.projection_apply_of_mem_left hT (LinearMap.mem_range_self A x)] at hcomp
    exact hcomp
  · have hmem : reflexiveInverseOfComplements A S T hS hT y ∈ S :=
      ((A.kerComplementEquivRange hS).symm
        ((LinearMap.range A).projectionOnto T hT y)).2
    have hcomp := LinearMap.congr_fun (reflexiveInverseOfComplements_comp A hS hT)
      (reflexiveInverseOfComplements A S T hS hT y)
    rw [LinearMap.comp_apply, Submodule.projection_apply_of_mem_left hS hmem] at hcomp
    exact hcomp

/-- The range of `reflexiveInverseOfComplements A S T hS hT` is `S`. -/
@[simp, grind =] theorem range_reflexiveInverseOfComplements (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    LinearMap.range (reflexiveInverseOfComplements A S T hS hT) = S := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ((A.kerComplementEquivRange hS).symm
      ((LinearMap.range A).projectionOnto T hT y)).2
  · exact fun x hx ↦ ⟨A x, reflexiveInverseOfComplements_apply_of_mem_left A hS hT hx⟩

/-- The kernel of `reflexiveInverseOfComplements A S T hS hT` is `T`. -/
@[simp, grind =] theorem ker_reflexiveInverseOfComplements (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    LinearMap.ker (reflexiveInverseOfComplements A S T hS hT) = T := by
  ext y
  rw [LinearMap.mem_ker, reflexiveInverseOfComplements_def, LinearMap.comp_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_eq_zero,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff,
    Submodule.projectionOnto_apply_eq_zero_iff]

/-- Uniqueness of an inner inverse with range contained in `S` and kernel containing `T`. -/
theorem eq_reflexiveInverseOfComplements_of_isInnerInverse {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T)
    (hG : IsInnerInverse A G) (hGS : LinearMap.range G ≤ S) (hTG : T ≤ LinearMap.ker G) :
    G = reflexiveInverseOfComplements A S T hS hT := by
  ext y
  obtain ⟨_, ⟨m, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp
    (hT.sup_eq_top.symm ▸ Submodule.mem_top : y ∈ LinearMap.range A ⊔ T)
  obtain ⟨s, hs, k, hk, rfl⟩ := Submodule.mem_sup.mp
    (hS.sup_eq_top.symm ▸ Submodule.mem_top : m ∈ S ⊔ LinearMap.ker A)
  have hAk : A k = 0 := hk
  have hGt : G t = 0 := hTG ht
  have hker : G (A s) - s ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, hG.apply_apply_apply s, sub_self]
  have hinf : G (A s) - s ∈ S ⊓ LinearMap.ker A :=
    ⟨S.sub_mem (hGS (LinearMap.mem_range_self G (A s))) hs, hker⟩
  rw [hS.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hinf
  rw [map_add, map_add, hAk, add_zero, map_add, hGt, add_zero, hinf,
    reflexiveInverseOfComplements_apply_of_mem_left A hS hT hs,
    reflexiveInverseOfComplements_apply_of_mem_right A hS hT ht, add_zero]

/-- Uniqueness of `{1,2}`-reflexive inverses with prescribed range `S` and kernel `T`. -/
theorem eq_reflexiveInverseOfComplements {A : E →ₗ[R] F} {G : F →ₗ[R] E}
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T)
    (hG : IsReflexiveInverse A G)
    (hGS : LinearMap.range G = S) (hGT : LinearMap.ker G = T) :
    G = reflexiveInverseOfComplements A S T hS hT :=
  eq_reflexiveInverseOfComplements_of_isInnerInverse hS hT hG.isInnerInverse hGS.le hGT.ge

/-- Uniqueness of `{1,2}`-reflexive inverses with the same range and kernel. -/
theorem IsReflexiveInverse.eq_of_range_eq_ker_eq {A : E →ₗ[R] F} {G₁ G₂ : F →ₗ[R] E}
    (h₁ : IsReflexiveInverse A G₁) (h₂ : IsReflexiveInverse A G₂)
    (hr : LinearMap.range G₁ = LinearMap.range G₂)
    (hk : LinearMap.ker G₁ = LinearMap.ker G₂) :
    G₁ = G₂ := by
  have h := eq_reflexiveInverseOfComplements h₂.isCompl_range_ker_left h₂.isCompl_range_ker
    h₁ hr hk
  have h' := eq_reflexiveInverseOfComplements h₂.isCompl_range_ker_left h₂.isCompl_range_ker
    h₂ rfl rfl
  exact h.trans h'.symm

/-- Existence and uniqueness of a `{1,2}`-reflexive inverse with prescribed complementary range
`S` and kernel `T`. -/
theorem existsUnique_isReflexiveInverse_of_complements (A : E →ₗ[R] F)
    {S : Submodule R E} {T : Submodule R F}
    (hS : IsCompl S (LinearMap.ker A)) (hT : IsCompl (LinearMap.range A) T) :
    ∃! G : F →ₗ[R] E, IsReflexiveInverse A G ∧
      LinearMap.range G = S ∧ LinearMap.ker G = T :=
  ⟨reflexiveInverseOfComplements A S T hS hT,
    ⟨isReflexiveInverse_reflexiveInverseOfComplements A hS hT,
      range_reflexiveInverseOfComplements A hS hT,
      ker_reflexiveInverseOfComplements A hS hT⟩,
    fun _ ⟨hG, hGS, hGT⟩ ↦ eq_reflexiveInverseOfComplements hS hT hG hGS hGT⟩

/-- Canonical bijection between `{1,2}`-reflexive generalized inverses of `A : E →ₗ[R] F` and
pairs `(S, T)` of complementary subspaces with `IsCompl S (LinearMap.ker A)` and
`IsCompl (LinearMap.range A) T`. -/
@[expose] noncomputable def reflexiveInverseEquivComplements (A : E →ₗ[R] F) :
    { G : F →ₗ[R] E // IsReflexiveInverse A G } ≃
      { p : Submodule R E × Submodule R F //
        IsCompl p.1 (LinearMap.ker A) ∧ IsCompl (LinearMap.range A) p.2 } where
  toFun G := ⟨(LinearMap.range G.1, LinearMap.ker G.1),
    ⟨G.2.isCompl_range_ker_left, G.2.isCompl_range_ker⟩⟩
  invFun p := ⟨reflexiveInverseOfComplements A p.1.1 p.1.2 p.2.1 p.2.2,
    isReflexiveInverse_reflexiveInverseOfComplements A p.2.1 p.2.2⟩
  left_inv G := Subtype.ext
    (eq_reflexiveInverseOfComplements G.2.isCompl_range_ker_left G.2.isCompl_range_ker
      G.2 rfl rfl).symm
  right_inv p := Subtype.ext <| Prod.ext
    (range_reflexiveInverseOfComplements A p.2.1 p.2.2)
    (ker_reflexiveInverseOfComplements A p.2.1 p.2.2)

/-- Forward evaluation of `reflexiveInverseEquivComplements` yields
`(LinearMap.range G.1, LinearMap.ker G.1)`. -/
@[simp] theorem reflexiveInverseEquivComplements_apply (A : E →ₗ[R] F)
    (G : { G : F →ₗ[R] E // IsReflexiveInverse A G }) :
    (reflexiveInverseEquivComplements A G).1 = (LinearMap.range G.1, LinearMap.ker G.1) :=
  rfl

/-- Inverse evaluation of `reflexiveInverseEquivComplements` yields
`reflexiveInverseOfComplements`. -/
@[simp] theorem reflexiveInverseEquivComplements_symm_apply (A : E →ₗ[R] F)
    (p : { p : Submodule R E × Submodule R F //
      IsCompl p.1 (LinearMap.ker A) ∧ IsCompl (LinearMap.range A) p.2 }) :
    (reflexiveInverseEquivComplements A).symm p =
      ⟨reflexiveInverseOfComplements A p.1.1 p.1.2 p.2.1 p.2.2,
        isReflexiveInverse_reflexiveInverseOfComplements A p.2.1 p.2.2⟩ :=
  rfl

/-- Coerced inverse evaluation of `reflexiveInverseEquivComplements`. -/
@[simp] theorem coe_reflexiveInverseEquivComplements_symm_apply (A : E →ₗ[R] F)
    (p : { p : Submodule R E × Submodule R F //
      IsCompl p.1 (LinearMap.ker A) ∧ IsCompl (LinearMap.range A) p.2 }) :
    ((reflexiveInverseEquivComplements A).symm p : F →ₗ[R] E) =
      reflexiveInverseOfComplements A p.1.1 p.1.2 p.2.1 p.2.2 :=
  rfl

/-- Canonical bijection between `{1,2}`-reflexive generalized inverses `G` of `A : E →ₗ[R] F` and
pairs of oblique idempotent projections `(P₁, P₂) = (G ∘ₗ A, A ∘ₗ G)` satisfying
`LinearMap.ker P₁ = LinearMap.ker A` and `LinearMap.range P₂ = LinearMap.range A`. -/
@[expose] noncomputable def reflexiveInverseEquivObliqueProjs (A : E →ₗ[R] F) :
    { G : F →ₗ[R] E // IsReflexiveInverse A G } ≃
      { P : Module.End R E × Module.End R F //
        IsIdempotentElem P.1 ∧ LinearMap.ker P.1 = LinearMap.ker A ∧
        IsIdempotentElem P.2 ∧ LinearMap.range P.2 = LinearMap.range A } where
  toFun G := ⟨(G.1 ∘ₗ A, A ∘ₗ G.1),
    ⟨G.2.isIdempotentElem_comp_left, G.2.ker_comp_left,
      G.2.isIdempotentElem_comp_right, G.2.range_comp_right⟩⟩
  invFun P :=
    ⟨reflexiveInverseOfComplements A (LinearMap.range P.1.1) (LinearMap.ker P.1.2)
        ((congrArg (IsCompl (LinearMap.range P.1.1)) P.2.2.1).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.1))
        ((congrArg (fun R₀ ↦ IsCompl R₀ (LinearMap.ker P.1.2)) P.2.2.2.2).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.2.2.1)),
      isReflexiveInverse_reflexiveInverseOfComplements A
        ((congrArg (IsCompl (LinearMap.range P.1.1)) P.2.2.1).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.1))
        ((congrArg (fun R₀ ↦ IsCompl R₀ (LinearMap.ker P.1.2)) P.2.2.2.2).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.2.2.1))⟩
  left_inv G := by
    refine Subtype.ext ?_
    exact (eq_reflexiveInverseOfComplements _ _ G.2
      G.2.range_comp_left.symm G.2.ker_comp_right.symm).symm
  right_inv P := by
    refine Subtype.ext <| Prod.ext ?_ ?_
    · dsimp only
      rw [reflexiveInverseOfComplements_comp]
      refine (LinearMap.IsIdempotentElem.ext_iff
        (Submodule.isIdempotentElem_projection _) P.2.1).mpr ⟨?_, ?_⟩
      · rw [Submodule.range_projection]
      · rw [Submodule.ker_projection, P.2.2.1]
    · dsimp only
      rw [comp_reflexiveInverseOfComplements]
      refine (LinearMap.IsIdempotentElem.ext_iff
        (Submodule.isIdempotentElem_projection _) P.2.2.2.1).mpr ⟨?_, ?_⟩
      · rw [Submodule.range_projection, P.2.2.2.2]
      · rw [Submodule.ker_projection]

/-- Forward evaluation of `reflexiveInverseEquivObliqueProjs` sends `G` to `(G ∘ₗ A, A ∘ₗ G)`. -/
@[simp] theorem reflexiveInverseEquivObliqueProjs_apply (A : E →ₗ[R] F)
    (G : { G : F →ₗ[R] E // IsReflexiveInverse A G }) :
    (reflexiveInverseEquivObliqueProjs A G).1 = (G.1 ∘ₗ A, A ∘ₗ G.1) :=
  rfl

/-- Inverse evaluation of `reflexiveInverseEquivObliqueProjs` recovers
`reflexiveInverseOfComplements` on `(LinearMap.range P.1, LinearMap.ker P.2)`. -/
theorem coe_reflexiveInverseEquivObliqueProjs_symm_apply (A : E →ₗ[R] F)
    (P : { P : Module.End R E × Module.End R F //
      IsIdempotentElem P.1 ∧ LinearMap.ker P.1 = LinearMap.ker A ∧
      IsIdempotentElem P.2 ∧ LinearMap.range P.2 = LinearMap.range A }) :
    ((reflexiveInverseEquivObliqueProjs A).symm P : F →ₗ[R] E) =
      reflexiveInverseOfComplements A (LinearMap.range P.1.1) (LinearMap.ker P.1.2)
        ((congrArg (IsCompl (LinearMap.range P.1.1)) P.2.2.1).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.1))
        ((congrArg (fun R₀ ↦ IsCompl R₀ (LinearMap.ker P.1.2)) P.2.2.2.2).mp
          (LinearMap.IsIdempotentElem.isCompl P.2.2.2.1)) :=
  rfl

/-- Post-composition of `(reflexiveInverseEquivObliqueProjs A).symm P` with `A` equals `P.1.2`. -/
@[simp] theorem comp_coe_reflexiveInverseEquivObliqueProjs_symm (A : E →ₗ[R] F)
    (P : { P : Module.End R E × Module.End R F //
      IsIdempotentElem P.1 ∧ LinearMap.ker P.1 = LinearMap.ker A ∧
      IsIdempotentElem P.2 ∧ LinearMap.range P.2 = LinearMap.range A }) :
    A ∘ₗ ((reflexiveInverseEquivObliqueProjs A).symm P : F →ₗ[R] E) = P.1.2 :=
  congrArg (Prod.snd ∘ Subtype.val)
    ((reflexiveInverseEquivObliqueProjs A).apply_symm_apply P)

/-- Pre-composition of `(reflexiveInverseEquivObliqueProjs A).symm P` with `A` equals `P.1.1`. -/
@[simp] theorem coe_reflexiveInverseEquivObliqueProjs_symm_comp (A : E →ₗ[R] F)
    (P : { P : Module.End R E × Module.End R F //
      IsIdempotentElem P.1 ∧ LinearMap.ker P.1 = LinearMap.ker A ∧
      IsIdempotentElem P.2 ∧ LinearMap.range P.2 = LinearMap.range A }) :
    ((reflexiveInverseEquivObliqueProjs A).symm P : F →ₗ[R] E) ∘ₗ A = P.1.1 :=
  congrArg (Prod.fst ∘ Subtype.val)
    ((reflexiveInverseEquivObliqueProjs A).apply_symm_apply P)

end ComplementBijection

/-! ### 4. Group & Drazin generalized inverses (`IsDrazinReflexiveInverse`) -/

section GroupAndDrazin

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- An endomorphism `G : Module.End R E` is a *Drazin reflexive inverse* (group inverse) of
`A : Module.End R E` if `G` is a `{1,2}`-reflexive inverse of `A` and commutes with `A`. -/
@[expose] def IsDrazinReflexiveInverse (A G : Module.End R E) : Prop :=
  IsReflexiveInverse A G ∧ Commute A G

/-- Definitional unfolding of `IsDrazinReflexiveInverse`. -/
theorem isDrazinReflexiveInverse_def (A G : Module.End R E) :
    IsDrazinReflexiveInverse A G ↔ IsReflexiveInverse A G ∧ Commute A G :=
  Iff.rfl

/-- Equational characterization of `IsDrazinReflexiveInverse`. -/
@[grind =] theorem isDrazinReflexiveInverse_iff {A G : Module.End R E} :
    IsDrazinReflexiveInverse A G ↔ A ∘ₗ G ∘ₗ A = A ∧ G ∘ₗ A ∘ₗ G = G ∧ Commute A G :=
  and_assoc

/-- Projects `IsDrazinReflexiveInverse A G` to `IsReflexiveInverse A G`. -/
theorem IsDrazinReflexiveInverse.isReflexiveInverse {A G : Module.End R E}
    (h : IsDrazinReflexiveInverse A G) : IsReflexiveInverse A G :=
  h.1

/-- Projects `IsDrazinReflexiveInverse A G` to `Commute A G`. -/
theorem IsDrazinReflexiveInverse.commute {A G : Module.End R E}
    (h : IsDrazinReflexiveInverse A G) : Commute A G :=
  h.2

/-- Symmetry of `IsDrazinReflexiveInverse`. -/
theorem IsDrazinReflexiveInverse.symm {A G : Module.End R E}
    (h : IsDrazinReflexiveInverse A G) : IsDrazinReflexiveInverse G A :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry equivalence for `IsDrazinReflexiveInverse`. -/
theorem isDrazinReflexiveInverse_comm {A G : Module.End R E} :
    IsDrazinReflexiveInverse A G ↔ IsDrazinReflexiveInverse G A :=
  ⟨IsDrazinReflexiveInverse.symm, IsDrazinReflexiveInverse.symm⟩

/-- Characterization of `IsDrazinReflexiveInverse A G` as index-`1` algebraic Drazin
invertibility `IsDrazinInverseOf A G 1`. -/
theorem isDrazinReflexiveInverse_iff_isDrazinInverseOf_one {A G : Module.End R E} :
    IsDrazinReflexiveInverse A G ↔ IsDrazinInverseOf A G 1 := by
  rw [isDrazinReflexiveInverse_iff, isDrazinInverseOf_iff, pow_one,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp]
  exact ⟨fun ⟨h1, h2, hc⟩ ↦ ⟨hc, h2, h1⟩, fun ⟨hc, h2, h1⟩ ↦ ⟨h1, h2, hc⟩⟩

/-- Existence of a Drazin reflexive inverse coincides with `IsGroupInvertible A`. -/
theorem exists_isDrazinReflexiveInverse_iff_isGroupInvertible {A : Module.End R E} :
    (∃ G : Module.End R E, IsDrazinReflexiveInverse A G) ↔ IsGroupInvertible A := by
  simp only [isGroupInvertible_iff, isDrazinReflexiveInverse_iff_isDrazinInverseOf_one]

/-- Uniqueness of the Drazin reflexive inverse of `A`. -/
theorem IsDrazinReflexiveInverse.unique {A G₁ G₂ : Module.End R E}
    (h₁ : IsDrazinReflexiveInverse A G₁) (h₂ : IsDrazinReflexiveInverse A G₂) : G₁ = G₂ :=
  (isDrazinReflexiveInverse_iff_isDrazinInverseOf_one.mp h₁).unique
    (isDrazinReflexiveInverse_iff_isDrazinInverseOf_one.mp h₂)

/-- Every Drazin reflexive inverse of `A` equals `drazinInverse A`. -/
theorem IsDrazinReflexiveInverse.eq_drazinInverse {A G : Module.End R E}
    (h : IsDrazinReflexiveInverse A G) : G = drazinInverse A :=
  (isDrazinReflexiveInverse_iff_isDrazinInverseOf_one.mp h).eq_drazinInverse

/-- When `A` is group invertible, `drazinInverse A` is its Drazin reflexive inverse. -/
theorem IsGroupInvertible.isDrazinReflexiveInverse_drazinInverse {A : Module.End R E}
    (hA : IsGroupInvertible A) : IsDrazinReflexiveInverse A (drazinInverse A) := by
  obtain ⟨G, hG⟩ := exists_isDrazinReflexiveInverse_iff_isGroupInvertible.mpr hA
  rwa [← hG.eq_drazinInverse]

/-- An endomorphism `A : Module.End R E` is group invertible if and only if its range and kernel
are complementary submodules of `E`. -/
theorem isGroupInvertible_iff_isCompl_range_ker {A : Module.End R E} :
    IsGroupInvertible A ↔ IsCompl (LinearMap.range A) (LinearMap.ker A) := by
  refine ⟨fun hA ↦ ?_, fun hcompl ↦ ?_⟩
  · obtain ⟨G, hG⟩ := exists_isDrazinReflexiveInverse_iff_isGroupInvertible.mpr hA
    have hr := hG.isReflexiveInverse.isCompl_range_ker
    have hker : LinearMap.ker G = LinearMap.ker A := by
      have hGA : G ∘ₗ A = A ∘ₗ G := by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hG.commute.eq]
      rw [← hG.isReflexiveInverse.ker_comp_right, ← hGA, hG.isReflexiveInverse.ker_comp_left]
    rwa [hker] at hr
  · let G := reflexiveInverseOfComplements A (LinearMap.range A) (LinearMap.ker A)
      hcompl hcompl
    have hrefl : IsReflexiveInverse A G :=
      isReflexiveInverse_reflexiveInverseOfComplements A hcompl hcompl
    have hcomm : Commute A G := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        comp_reflexiveInverseOfComplements, reflexiveInverseOfComplements_comp]
    exact exists_isDrazinReflexiveInverse_iff_isGroupInvertible.mp ⟨G, hrefl, hcomm⟩

/-- Every index-`k` algebraic Drazin inverse `G` of `A` is an outer `{2}`-inverse of `A`. -/
theorem IsDrazinInverseOf.isOuterInverse {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) : IsOuterInverse A G := by
  rw [isOuterInverse_iff, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact _root_.IsDrazinInverseOf.mul_self h

/-- For any index-`k` algebraic Drazin inverse `G` of `A`, `A ∘ₗ G` is idempotent. -/
theorem IsDrazinInverseOf.isIdempotentElem_comp {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) : IsIdempotentElem (A ∘ₗ G) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  have h1 := (IsDrazinInverseOf.isOuterInverse h).comp_comp_eq_right
  calc (A ∘ₗ G) ∘ₗ (A ∘ₗ G) = A ∘ₗ (G ∘ₗ A ∘ₗ G) := by
        simp only [LinearMap.comp_assoc]
    _ = A ∘ₗ G := by rw [h1]

/-- For any index-`k` algebraic Drazin inverse `G` of `A`,
`LinearMap.range (A ∘ₗ G) = LinearMap.range (A ^ k)`. -/
theorem IsDrazinInverseOf.range_comp_eq_range_pow {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) : LinearMap.range (A ∘ₗ G) = LinearMap.range (A ^ k) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hpow : G = A ^ k * G ^ (k + 1) :=
      eq_pow_mul_pow_succ_of_commute_of_mul_self h.1 h.2.1 k
    have hAG : A * G = A ^ k * (A * G ^ (k + 1)) := by
      calc A * G = A * (A ^ k * G ^ (k + 1)) := congrArg (A * ·) hpow
        _ = (A * A ^ k) * G ^ (k + 1) := by rw [mul_assoc]
        _ = (A ^ k * A) * G ^ (k + 1) := by rw [(Commute.pow_self A k).eq]
        _ = A ^ k * (A * G ^ (k + 1)) := by rw [mul_assoc]
    rw [← Module.End.mul_eq_comp, hAG, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact LinearMap.mem_range_self (A ^ k) _
  · rintro _ ⟨x, rfl⟩
    have habs : (A * G) * A ^ k = A ^ k := by
      rw [h.1.eq, mul_assoc, ← pow_succ', _root_.IsDrazinInverseOf.mul_pow_succ_eq_pow h le_rfl]
    rw [← habs, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact LinearMap.mem_range_self (A ∘ₗ G) ((A ^ k) x)

/-- For any index-`k` algebraic Drazin inverse `G` of `A`,
`LinearMap.ker (A ∘ₗ G) = LinearMap.ker (A ^ k)`. -/
theorem IsDrazinInverseOf.ker_comp_eq_ker_pow {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) : LinearMap.ker (A ∘ₗ G) = LinearMap.ker (A ^ k) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have habs : A ^ k * (A * G) = A ^ k := by
      rw [← mul_assoc, ← pow_succ, _root_.IsDrazinInverseOf.pow_succ_mul_eq_pow h le_rfl]
    rw [LinearMap.mem_ker, ← habs, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  · intro x hx
    have hpow : G = G ^ (k + 1) * A ^ k :=
      eq_pow_succ_mul_pow_of_commute_of_mul_self h.1 h.2.1 k
    have hx' : (A ^ k) x = 0 := LinearMap.mem_ker.mp hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have hGx : G x = 0 := by
      conv_lhs =>
        arg 1
        rw [hpow]
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, hx', map_zero]
    rw [hGx, map_zero]

/-- For any index-`k` algebraic Drazin inverse `G` of `A`, `LinearMap.range (A ^ k)` and
`LinearMap.ker (A ^ k)` are complementary submodules of `E`. -/
theorem IsDrazinInverseOf.isCompl_range_pow_ker_pow {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) :
    IsCompl (LinearMap.range (A ^ k)) (LinearMap.ker (A ^ k)) := by
  rw [← range_comp_eq_range_pow h, ← ker_comp_eq_ker_pow h]
  exact LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_comp h)

/-- For any index-`k` algebraic Drazin inverse `G` of `A`, `A ∘ₗ G` equals the oblique projection
onto `LinearMap.range (A ^ k)` along `LinearMap.ker (A ^ k)`. -/
theorem IsDrazinInverseOf.comp_eq_projection_pow {A G : Module.End R E} {k : ℕ}
    (h : IsDrazinInverseOf A G k) :
    A ∘ₗ G = (LinearMap.range (A ^ k)).projection (LinearMap.ker (A ^ k))
      (isCompl_range_pow_ker_pow h) := by
  refine (LinearMap.IsIdempotentElem.ext_iff (isIdempotentElem_comp h)
    (Submodule.isIdempotentElem_projection (isCompl_range_pow_ker_pow h))).mpr ⟨?_, ?_⟩
  · rw [Submodule.range_projection, range_comp_eq_range_pow h]
  · rw [Submodule.ker_projection, ker_comp_eq_ker_pow h]

/-- Every Drazin-invertible endomorphism `A : Module.End R E` admits a positive index `k ≥ 1`
for which `LinearMap.range (A ^ k)` and `LinearMap.ker (A ^ k)` are complementary. -/
theorem IsDrazinInvertible.exists_pos_isCompl_pow {A : Module.End R E}
    (hA : IsDrazinInvertible A) :
    ∃ k : ℕ, 1 ≤ k ∧ IsCompl (LinearMap.range (A ^ k)) (LinearMap.ker (A ^ k)) := by
  rcases hA with ⟨G, k, h⟩
  exact ⟨k + 1, Nat.succ_pos k,
    IsDrazinInverseOf.isCompl_range_pow_ker_pow (_root_.IsDrazinInverseOf.mono h (Nat.le_succ k))⟩

/-- An endomorphism `A : Module.End R E` is Drazin invertible if and only if
`LinearMap.range (A ^ k)` and `LinearMap.ker (A ^ k)` are complementary submodules of `E` for
some positive `k ≥ 1`. (Note: at `k = 0`, `A ^ 0 = 1` always gives `⊤` and `⊥`.) -/
theorem isDrazinInvertible_iff_exists_isCompl_pow {A : Module.End R E} :
    IsDrazinInvertible A ↔
      ∃ k : ℕ, 1 ≤ k ∧ IsCompl (LinearMap.range (A ^ k)) (LinearMap.ker (A ^ k)) := by
  refine ⟨IsDrazinInvertible.exists_pos_isCompl_pow, fun ⟨k, hkpos, hk⟩ ↦ ?_⟩
  exact (isGroupInvertible_iff_isCompl_range_ker.mpr hk).isDrazinInvertible.of_pow hkpos

private lemma coe_toLinAlgEquiv' {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (M : Matrix n n S) :
    ((Matrix.toLinAlgEquiv' : Matrix n n S ≃ₐ[S] Module.End S (n → S)) M) = M.mulVecLin :=
  LinearMap.ext fun v ↦ Matrix.toLinAlgEquiv'_apply M v

/-- Matrix bridge: `IsDrazinInverseOf` via `mulVecLin` is equivalent to matrix
`IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_mulVecLin_iff {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    {A G : Matrix n n S} {k : ℕ} :
    IsDrazinInverseOf A.mulVecLin G.mulVecLin k ↔ IsDrazinInverseOf A G k := by
  rw [← coe_toLinAlgEquiv' A, ← coe_toLinAlgEquiv' G]
  exact isDrazinInverseOf_map_iff_of_injective
    (Matrix.toLinAlgEquiv' : Matrix n n S ≃ₐ[S] Module.End S (n → S)).injective

/-- Matrix bridge: `IsDrazinReflexiveInverse A.mulVecLin G.mulVecLin` is equivalent to
`IsDrazinInverseOf A G 1`. -/
theorem isDrazinReflexiveInverse_mulVecLin_iff {S n : Type*} [CommRing S] [Fintype n]
    [DecidableEq n] {A G : Matrix n n S} :
    IsDrazinReflexiveInverse A.mulVecLin G.mulVecLin ↔ IsDrazinInverseOf A G 1 := by
  rw [isDrazinReflexiveInverse_iff_isDrazinInverseOf_one, isDrazinInverseOf_mulVecLin_iff]

/-- Matrix bridge: `IsGroupInvertible A.mulVecLin ↔ IsGroupInvertible A`. -/
theorem isGroupInvertible_mulVecLin_iff {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    {A : Matrix n n S} :
    IsGroupInvertible A.mulVecLin ↔ IsGroupInvertible A := by
  simp only [isGroupInvertible_iff, ← isDrazinInverseOf_mulVecLin_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨LinearMap.toMatrixAlgEquiv' g, ?_⟩
    rwa [← coe_toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' g),
      Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  · rintro ⟨G, hG⟩
    exact ⟨G.mulVecLin, hG⟩

/-- Matrix bridge: `IsDrazinInvertible A.mulVecLin ↔ IsDrazinInvertible A`. -/
theorem isDrazinInvertible_mulVecLin_iff {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    {A : Matrix n n S} :
    IsDrazinInvertible A.mulVecLin ↔ IsDrazinInvertible A := by
  rw [← coe_toLinAlgEquiv' A]
  exact (Matrix.toLinAlgEquiv'.toRingEquiv : Matrix n n S ≃+* Module.End S (n →
    S)).isDrazinInvertible_iff

/-- Matrix group invertibility criterion: a square matrix `A` is group invertible iff its column
space and null space are complementary. -/
theorem isGroupInvertible_matrix_iff_isCompl_range_ker {S n : Type*} [CommRing S] [Fintype n]
    [DecidableEq n] {A : Matrix n n S} :
    IsGroupInvertible A ↔
      IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker A.mulVecLin) :=
  isGroupInvertible_mulVecLin_iff.symm.trans isGroupInvertible_iff_isCompl_range_ker

end GroupAndDrazin

/-! ### 5. Concrete rank-deficient matrix witnesses over `ℚ` -/

section Witnesses

private lemma rat_two_idem_mul_group :
    (!![(1 : ℚ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 0; 0, 0] =
      !![(1 : ℚ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rat_two_idem_mul_oblique :
    (!![(1 : ℚ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 1; 0, 0] =
      !![(1 : ℚ), 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rat_two_oblique_mul_idem :
    (!![(1 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 0; 0, 0] =
      !![(1 : ℚ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rat_two_oblique_sq :
    (!![(1 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 1; 0, 0] =
      !![(1 : ℚ), 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete rank-1 idempotent `A = !![(1 : ℚ), 0; 0, 0]` admits two distinct `{1,2}`-reflexive
inverses `G₁ = !![1, 0; 0, 0]` (its Drazin reflexive / group inverse) and `G₂ = !![1, 1; 0, 0]`
(a non-commuting `{1,2}`-inverse inducing the oblique codomain projection
`A * G₂ = !![1, 1; 0, 0]`). -/
private theorem witness_rankOne_idempotent_distinct_reflexiveInverses :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
    let G₁ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
    let G₂ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 0]
    G₁ ≠ G₂ ∧
      IsDrazinReflexiveInverse A.mulVecLin G₁.mulVecLin ∧
      IsReflexiveInverse A.mulVecLin G₂.mulVecLin ∧
      ¬ Commute A.mulVecLin G₂.mulVecLin ∧
      ∀ h₂ : IsReflexiveInverse A.mulVecLin G₂.mulVecLin,
        obliqueProjOfReflexiveInverse h₂ = (!![(1 : ℚ), 1; 0, 0]).mulVecLin := by
  intro A G₁ G₂
  have hne : G₁ ≠ G₂ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [G₁, G₂] at h01
  have h1refl : Matrix.IsReflexiveInverse A G₁ := by
    rw [Matrix.isReflexiveInverse_iff, rat_two_idem_mul_group, rat_two_idem_mul_group]
    exact ⟨rfl, rfl⟩
  have h1drazin : IsDrazinReflexiveInverse A.mulVecLin G₁.mulVecLin :=
    ⟨isReflexiveInverse_mulVecLin_iff.mpr h1refl, rfl⟩
  have h2reflMat : Matrix.IsReflexiveInverse A G₂ := by
    rw [Matrix.isReflexiveInverse_iff]
    exact ⟨by rw [rat_two_idem_mul_oblique, rat_two_oblique_mul_idem],
      by rw [rat_two_oblique_mul_idem, rat_two_idem_mul_oblique]⟩
  have h2refl : IsReflexiveInverse A.mulVecLin G₂.mulVecLin :=
    isReflexiveInverse_mulVecLin_iff.mpr h2reflMat
  have hnotcomm : ¬ Commute A.mulVecLin G₂.mulVecLin := by
    intro hc
    have hcmat : A * G₂ = G₂ * A := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul,
        Matrix.mulVecLin_mul, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hc.eq]
    rw [rat_two_idem_mul_oblique, rat_two_oblique_mul_idem] at hcmat
    have h01 := congrFun (congrFun hcmat 0) 1
    norm_num at h01
  refine ⟨hne, h1drazin, h2refl, hnotcomm, fun h₂ ↦ ?_⟩
  rw [obliqueProjOfReflexiveInverse_eq_comp, ← Matrix.mulVecLin_mul, rat_two_idem_mul_oblique]

private lemma rat_two_nilp_sq :
    (!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rat_two_nilp_mul_transp :
    (!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(0 : ℚ), 0; 1, 0] =
      !![(1 : ℚ), 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rat_two_transp_mul_nilp :
    (!![(0 : ℚ), 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![(0 : ℚ), 1; 0, 0] =
      !![(0 : ℚ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete rank-1 nilpotent `N = !![(0 : ℚ), 1; 0, 0]` admits `{1,2}`-reflexive inverse
`G = !![0, 0; 1, 0]`, is Drazin invertible with `drazinInverse N.mulVecLin = 0` and exact index
`2`, and is not group invertible (`∀ G', ¬ IsDrazinReflexiveInverse N.mulVecLin G'`). -/
private theorem witness_rankOne_nilpotent_drazin_not_group :
    let N : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let G : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
    IsReflexiveInverse N.mulVecLin G.mulVecLin ∧
      IsDrazinInvertible N.mulVecLin ∧
      drazinInverse N.mulVecLin = 0 ∧
      drazinIndex N.mulVecLin = 2 ∧
      ¬ IsGroupInvertible N.mulVecLin ∧
      ∀ G' : Module.End ℚ (Fin 2 → ℚ), ¬ IsDrazinReflexiveInverse N.mulVecLin G' := by
  intro N G
  have hreflMat : Matrix.IsReflexiveInverse N G := by
    rw [Matrix.isReflexiveInverse_iff, rat_two_nilp_mul_transp, rat_two_transp_mul_nilp]
    refine ⟨?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [N, G, Matrix.mul_apply, Fin.sum_univ_two])
  have hrefl : IsReflexiveInverse N.mulVecLin G.mulVecLin :=
    isReflexiveInverse_mulVecLin_iff.mpr hreflMat
  have hsq : N.mulVecLin ^ 2 = 0 := by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, rat_two_nilp_sq, map_zero]
  have hdraz2 : IsDrazinInverseOf N.mulVecLin 0 2 :=
    IsDrazinInverseOf.zero_of_pow_eq_zero hsq
  have hdrazInv : IsDrazinInvertible N.mulVecLin := ⟨0, 2, hdraz2⟩
  have hdin : drazinInverse N.mulVecLin = 0 := hdraz2.eq_drazinInverse.symm
  have hnotgrp : ¬ IsGroupInvertible N.mulVecLin := by
    rintro ⟨G', hG'⟩
    have h1 := hG'.pow_succ_mul_eq_pow le_rfl
    have hpow2 : N.mulVecLin ^ (1 + 1) * G' = 0 := by
      rw [show 1 + 1 = 2 from rfl, hsq, zero_mul]
    rw [h1, pow_one] at hpow2
    have h01 := congrFun (LinearMap.congr_fun hpow2 (Pi.single 1 1)) 0
    norm_num [N, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h01
  have hidx : drazinIndex N.mulVecLin = 2 := by
    refine le_antisymm hdraz2.drazinIndex_le ?_
    by_contra hlt
    exact hnotgrp ⟨drazinInverse N.mulVecLin,
      hdrazInv.isDrazinInverseOf_drazinInverse.mono (by omega)⟩
  have hforall : ∀ G' : Module.End ℚ (Fin 2 → ℚ), ¬ IsDrazinReflexiveInverse N.mulVecLin G' :=
    fun G' hG' ↦ hnotgrp (exists_isDrazinReflexiveInverse_iff_isGroupInvertible.mp ⟨G', hG'⟩)
  exact ⟨hrefl, hdrazInv, hdin, hidx, hnotgrp, hforall⟩

private lemma rat_three_block_sq :
    (!![(1 : ℚ), 0, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) ^ 2 =
      !![(1 : ℚ), 0, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete rank-2 non-nilpotent `3 × 3` matrix `B = !![(1 : ℚ), 0, 0; 0, 0, 1; 0, 0, 0]` has
index-`2` Drazin inverse `Bd = !![1, 0, 0; 0, 0, 0; 0, 0, 0] ≠ 0`, induces the oblique spectral
projection `B * Bd = Bd` onto `range (B ^ 2)` along `ker (B ^ 2)`, and is not group invertible.
-/
private theorem witness_rankTwo_threeByThree_drazin_projection :
    let B : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 0, 1; 0, 0, 0]
    let Bd : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    Bd ≠ 0 ∧
      IsDrazinInverseOf B Bd 2 ∧
      drazinInverse B = Bd ∧
      drazinIndex B = 2 ∧
      B * Bd = Bd ∧
      (∀ hcompl : IsCompl (LinearMap.range ((B ^ 2).mulVecLin))
          (LinearMap.ker ((B ^ 2).mulVecLin)),
        B.mulVecLin ∘ₗ Bd.mulVecLin =
          (LinearMap.range ((B ^ 2).mulVecLin)).projection
            (LinearMap.ker ((B ^ 2).mulVecLin)) hcompl) ∧
      ¬ IsGroupInvertible B.mulVecLin := by
  intro B Bd
  have hne0 : Bd ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Bd] at h00
  have hdraz2 : IsDrazinInverseOf B Bd 2 := by
    rw [isDrazinInverseOf_iff, Commute, SemiconjBy, rat_three_block_sq]
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Bd, Matrix.mul_apply, Fin.sum_univ_three])
  have hdin : drazinInverse B = Bd := hdraz2.eq_drazinInverse.symm
  have hBBd : B * Bd = Bd := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Bd, Matrix.mul_apply, Fin.sum_univ_three]
  have hnotgrp : ¬ IsGroupInvertible B.mulVecLin := by
    rintro ⟨G', hG'⟩
    have h1 := hG'.pow_succ_mul_eq_pow le_rfl
    rw [show 1 + 1 = 2 from rfl, pow_one] at h1
    have hB12 : (B.mulVecLin) (Pi.single 2 1) 1 = 1 := by
      norm_num [B, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    have hcontr := congrFun (LinearMap.congr_fun h1 (Pi.single 2 1)) 1
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply] at hcontr
    have hB2_1 : (B.mulVecLin ^ 2) (G' (Pi.single 2 1)) 1 = 0 := by
      rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, rat_three_block_sq]
      simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hB2_1] at hcontr
    exact one_ne_zero (hB12.symm.trans hcontr.symm)
  have hidx : drazinIndex B = 2 := by
    refine le_antisymm hdraz2.drazinIndex_le ?_
    by_contra hlt
    have hdrazInv : IsDrazinInvertible B := ⟨Bd, 2, hdraz2⟩
    exact hnotgrp (isGroupInvertible_mulVecLin_iff.mpr
      ⟨drazinInverse B, hdrazInv.isDrazinInverseOf_drazinInverse.mono (by omega)⟩)
  have hdrazOp : IsDrazinInverseOf B.mulVecLin Bd.mulVecLin 2 :=
    isDrazinInverseOf_mulVecLin_iff.mpr hdraz2
  refine ⟨hne0, hdraz2, hdin, hidx, hBBd, fun hcompl ↦ ?_, hnotgrp⟩
  have hproj := IsDrazinInverseOf.comp_eq_projection_pow hdrazOp
  have hpow : B.mulVecLin ^ 2 = (B ^ 2).mulVecLin := by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply', Matrix.toLin'_pow]
  have hproj' : B.mulVecLin ∘ₗ Bd.mulVecLin =
      (LinearMap.range (B ^ 2).mulVecLin).projection (LinearMap.ker (B ^ 2).mulVecLin) hcompl := by
    convert hproj using 1; simp only [hpow]
  exact hproj'

end Witnesses

end PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge
