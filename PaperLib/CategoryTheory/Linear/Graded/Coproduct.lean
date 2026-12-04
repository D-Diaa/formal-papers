module

public import PaperLib.CategoryTheory.Linear.Graded.QuiverHom
public import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Disjoint Coproducts of Graded Linear Quivers and Object-Injectivity Witnesses

Building on `PaperLib.CategoryTheory.Linear.Graded.QuiverHom`, this module constructs the
disjoint coproduct `C ⊕ D` of two graded linear quivers over an associative ring `R`, establishes
the canonical graded `R`-linear decomposition
`TotalHom R (C ⊕ D) ≃ₗ[R] TotalHom R C × TotalHom R D`, and constructs `[Nontrivial R]` positive
and negative witnesses demonstrating the necessity of object injectivity for total-module
injectivity.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedLinearQuiver.instGradedLinearQuiverSum`: scoped
  `GradedLinearQuiver` instance on the disjoint sum `C ⊕ D`.
* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.inl`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.inr`: canonical left and right coproduct
  injections `C → C ⊕ D` and `D → C ⊕ D` of graded linear quivers.
* `PaperLib.CategoryTheory.GradedLinearQuiver.sumTotalHomEquiv`: canonical `R`-linear equivalence
  `TotalHom R (C ⊕ D) ≃ₗ[R] TotalHom R C × TotalHom R D`.

## Main results

* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_inl_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_inl_mem_totalGrading_piece_iff`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_inr_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_inr_mem_totalGrading_piece_iff`:
  total-module injectivity and degree detection for the coproduct injections `Hom.inl` and
  `Hom.inr`.
* `PaperLib.CategoryTheory.GradedLinearQuiver.sumTotalHomEquiv_symm_apply`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.sumTotalHomEquiv_eq_iff`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.sumTotalHomEquiv_mem_totalGrading_piece_iff`:
  explicit inverse formula, characterization, and total-grading compatibility of
  `sumTotalHomEquiv`.
* `PaperLib.CategoryTheory.GradedLinearQuiver.exists_injective_totalHomMap_nontrivial`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.exists_bijective_map_not_injective_totalHomMap`:
  `[Nontrivial R]` positive and negative witnesses demonstrating the necessity of object
  injectivity for total-module injectivity.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series 64, Cambridge University Press, 1982.
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and Applications
  3 (2001), no. 1, 1–35, doi:10.4310/hha.2001.v3.n1.a1.
-/

public section

open CategoryTheory Opposite
open TauCeti (GradedLinearQuiver InternalGrading)
open TauCeti.GradedLinearQuiver
open scoped DirectSum

namespace PaperLib.CategoryTheory.GradedLinearQuiver

universe u₁ u₂ v w

/-! ### Disjoint coproducts of graded linear quivers -/

section Coproduct

variable {R : Type w} [Ring R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v, w} R C] [GradedLinearQuiver.{u₂, v, w} R D]

/-- The disjoint coproduct `C ⊕ D` of two graded linear quivers over `R`, carrying the graded
morphism modules of `C` and `D` on matching summands and the trivially graded zero module
`ModuleCat.of R PUnit` between distinct summands. -/
noncomputable scoped instance instGradedLinearQuiverSum :
    GradedLinearQuiver.{max u₁ u₂, v, w} R (C ⊕ D) where
  homModule
    | Sum.inl X, Sum.inl Y => homModule (R := R) X Y
    | Sum.inr U, Sum.inr V => homModule (R := R) U V
    | Sum.inl _, Sum.inr _ => ModuleCat.of R PUnit.{v + 1}
    | Sum.inr _, Sum.inl _ => ModuleCat.of R PUnit.{v + 1}
  grading
    | Sum.inl X, Sum.inl Y => grading (R := R) X Y
    | Sum.inr U, Sum.inr V => grading (R := R) U V
    | Sum.inl _, Sum.inr _ =>
      InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ModuleCat.of R PUnit.{v + 1}))
    | Sum.inr _, Sum.inl _ =>
      InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ModuleCat.of R PUnit.{v + 1}))

/-- Morphism module between two left-summand objects in `C ⊕ D`. -/
theorem homModule_inl_inl (X Y : C) :
    homModule (R := R) (Sum.inl X : C ⊕ D) (Sum.inl Y) = homModule (R := R) X Y := rfl

/-- Morphism module between two right-summand objects in `C ⊕ D`. -/
theorem homModule_inr_inr (U V : D) :
    homModule (R := R) (Sum.inr U : C ⊕ D) (Sum.inr V) = homModule (R := R) U V := rfl

/-- Morphism module from a left-summand object to a right-summand object in `C ⊕ D`. -/
theorem homModule_inl_inr (X : C) (V : D) :
    homModule (R := R) (Sum.inl X : C ⊕ D) (Sum.inr V) = ModuleCat.of R PUnit.{v + 1} := rfl

/-- Morphism module from a right-summand object to a left-summand object in `C ⊕ D`. -/
theorem homModule_inr_inl (U : D) (Y : C) :
    homModule (R := R) (Sum.inr U : C ⊕ D) (Sum.inl Y) = ModuleCat.of R PUnit.{v + 1} := rfl

/-- Internal grading between left-summand objects in `C ⊕ D` agrees with that in `C`. -/
@[scoped simp]
theorem grading_inl_inl (X Y : C) :
    grading (R := R) (Sum.inl X : C ⊕ D) (Sum.inl Y) = grading (R := R) X Y := rfl

/-- Internal grading between right-summand objects in `C ⊕ D` agrees with that in `D`. -/
@[scoped simp]
theorem grading_inr_inr (U V : D) :
    grading (R := R) (Sum.inr U : C ⊕ D) (Sum.inr V) = grading (R := R) U V := rfl

/-- Internal grading from a left-summand object to a right-summand object in `C ⊕ D` is the trivial
grading on the zero module. -/
@[scoped simp]
theorem grading_inl_inr (X : C) (V : D) :
    grading (R := R) (Sum.inl X : C ⊕ D) (Sum.inr V) =
      InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ModuleCat.of R PUnit.{v + 1})) :=
  rfl

/-- Internal grading from a right-summand object to a left-summand object in `C ⊕ D` is the trivial
grading on the zero module. -/
@[scoped simp]
theorem grading_inr_inl (U : D) (Y : C) :
    grading (R := R) (Sum.inr U : C ⊕ D) (Sum.inl Y) =
      InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ModuleCat.of R PUnit.{v + 1})) :=
  rfl

namespace Hom

variable (R C D) in
/-- The left coproduct injection `C → C ⊕ D` of graded linear quivers. -/
@[expose]
def inl : Hom R C (C ⊕ D) where
  obj := Sum.inl
  map _ _ := LinearMap.id
  map_mem hf := hf

/-- Object action of the left coproduct injection `Hom.inl`. -/
@[simp, grind =] theorem inl_obj (X : C) : (Hom.inl R C D).obj X = Sum.inl X := rfl

/-- Morphism action of the left coproduct injection `Hom.inl`. -/
@[simp, grind =]
theorem inl_map (X Y : C) (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R]
      homModule (R := R) (Sum.inl X : C ⊕ D) (Sum.inl Y)) _ _ _
      ((Hom.inl R C D).map X Y) f) = f := rfl

/-- The total-module map of `Hom.inl` is injective. -/
theorem totalHomMap_inl_injective :
    Function.Injective (Hom.inl R C D).totalHomMap :=
  ((Hom.inl R C D).totalHomMap_injective_iff_of_injective Sum.inl_injective).2
    fun _ _ ↦ Function.injective_id

/-- The total-module map of `Hom.inl` detects total degrees. -/
theorem totalHomMap_inl_mem_totalGrading_piece_iff (n : ℤ) (x : TotalHom R C) :
    (Hom.inl R C D).totalHomMap x ∈ (totalGrading R (C ⊕ D)).piece n ↔
      x ∈ (totalGrading R C).piece n :=
  (Hom.inl R C D).totalHomMap_mem_totalGrading_piece_iff Sum.inl_injective
    (fun _ _ ↦ Function.injective_id) n x

variable (R C D) in
/-- The right coproduct injection `D → C ⊕ D` of graded linear quivers. -/
@[expose]
def inr : Hom R D (C ⊕ D) where
  obj := Sum.inr
  map _ _ := LinearMap.id
  map_mem hf := hf

/-- Object action of the right coproduct injection `Hom.inr`. -/
@[simp, grind =] theorem inr_obj (U : D) : (Hom.inr R C D).obj U = Sum.inr U := rfl

/-- Morphism action of the right coproduct injection `Hom.inr`. -/
@[simp, grind =]
theorem inr_map (U V : D) (g : homModule (R := R) U V) :
    (@DFunLike.coe (homModule (R := R) U V →ₗ[R]
      homModule (R := R) (Sum.inr U : C ⊕ D) (Sum.inr V)) _ _ _
      ((Hom.inr R C D).map U V) g) = g := rfl

/-- The total-module map of `Hom.inr` is injective. -/
theorem totalHomMap_inr_injective :
    Function.Injective (Hom.inr R C D).totalHomMap :=
  ((Hom.inr R C D).totalHomMap_injective_iff_of_injective Sum.inr_injective).2
    fun _ _ ↦ Function.injective_id

/-- The total-module map of `Hom.inr` detects total degrees. -/
theorem totalHomMap_inr_mem_totalGrading_piece_iff (n : ℤ) (y : TotalHom R D) :
    (Hom.inr R C D).totalHomMap y ∈ (totalGrading R (C ⊕ D)).piece n ↔
      y ∈ (totalGrading R D).piece n :=
  (Hom.inr R C D).totalHomMap_mem_totalGrading_piece_iff Sum.inr_injective
    (fun _ _ ↦ Function.injective_id) n y

end Hom

end Coproduct

section SumEquiv

variable {R : Type w} [Ring R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v, w} R C] [GradedLinearQuiver.{u₂, v, w} R D]

private noncomputable def sumTotalHomSummand :
    ∀ p : (C ⊕ D) × (C ⊕ D), homModule (R := R) p.1 p.2 →ₗ[R] TotalHom R C × TotalHom R D
  | (Sum.inl X, Sum.inl Y) =>
    (LinearMap.inl R (TotalHom R C) (TotalHom R D)).comp (homInclusion X Y)
  | (Sum.inr U, Sum.inr V) =>
    (LinearMap.inr R (TotalHom R C) (TotalHom R D)).comp (homInclusion U V)
  | (Sum.inl _, Sum.inr _) => 0
  | (Sum.inr _, Sum.inl _) => 0

private noncomputable def sumTotalHomToProd :
    TotalHom R (C ⊕ D) →ₗ[R] TotalHom R C × TotalHom R D :=
  let _ := Classical.decEq ((C ⊕ D) × (C ⊕ D))
  DirectSum.toModule R ((C ⊕ D) × (C ⊕ D)) (TotalHom R C × TotalHom R D) sumTotalHomSummand

private theorem sumTotalHomToProd_homInclusion (A B : C ⊕ D)
    (f : homModule (R := R) A B) :
    sumTotalHomToProd (homInclusion A B f) = sumTotalHomSummand (A, B) f := by
  classical
  have hdef : sumTotalHomToProd (R := R) (C := C) (D := D) =
      DirectSum.toModule R ((C ⊕ D) × (C ⊕ D)) (TotalHom R C × TotalHom R D)
        sumTotalHomSummand := by
    rw [sumTotalHomToProd]
    congr
    exact Subsingleton.elim _ _
  rw [hdef, homInclusion_eq_lof, DirectSum.toModule_lof]

private noncomputable def sumTotalHomFromProd :
    TotalHom R C × TotalHom R D →ₗ[R] TotalHom R (C ⊕ D) :=
  (Hom.inl R C D).totalHomMap.coprod (Hom.inr R C D).totalHomMap

private theorem totalHomMap_inl_homInclusion (X Y : C) (f : homModule (R := R) X Y) :
    (Hom.inl R C D).totalHomMap (homInclusion X Y f) =
      homInclusion (Sum.inl X) (Sum.inl Y) f :=
  (Hom.inl R C D).totalHomMap_homInclusion X Y f

private theorem totalHomMap_inr_homInclusion (U V : D) (g : homModule (R := R) U V) :
    (Hom.inr R C D).totalHomMap (homInclusion U V g) =
      homInclusion (Sum.inr U) (Sum.inr V) g :=
  (Hom.inr R C D).totalHomMap_homInclusion U V g

private theorem sumTotalHomToProd_comp_inl :
    sumTotalHomToProd ∘ₗ (Hom.inl R C D).totalHomMap =
      LinearMap.inl R (TotalHom R C) (TotalHom R D) :=
  totalHom_linearMap_ext fun X Y f ↦ by
    rw [LinearMap.comp_apply, totalHomMap_inl_homInclusion, sumTotalHomToProd_homInclusion]
    rfl

private theorem sumTotalHomToProd_comp_inr :
    sumTotalHomToProd ∘ₗ (Hom.inr R C D).totalHomMap =
      LinearMap.inr R (TotalHom R C) (TotalHom R D) :=
  totalHom_linearMap_ext fun U V g ↦ by
    rw [LinearMap.comp_apply, totalHomMap_inr_homInclusion, sumTotalHomToProd_homInclusion]
    rfl

variable (R C D) in
/-- Canonical `R`-linear decomposition of the total morphism module of a disjoint coproduct
`C ⊕ D` into `TotalHom R C × TotalHom R D`. -/
noncomputable def sumTotalHomEquiv :
    TotalHom R (C ⊕ D) ≃ₗ[R] TotalHom R C × TotalHom R D :=
  LinearEquiv.ofLinearMap sumTotalHomToProd sumTotalHomFromProd
    (LinearMap.ext fun p ↦ by
      have h1 := LinearMap.congr_fun (sumTotalHomToProd_comp_inl (R := R) (C := C) (D := D)) p.1
      have h2 := LinearMap.congr_fun (sumTotalHomToProd_comp_inr (R := R) (C := C) (D := D)) p.2
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
      rw [LinearMap.comp_apply, sumTotalHomFromProd, LinearMap.coprod_apply, map_add, h1, h2]
      ext <;> simp)
    (totalHom_linearMap_ext fun A B f ↦ by
      rcases A with X | U <;> rcases B with Y | V
      · rw [LinearMap.comp_apply, sumTotalHomToProd_homInclusion, sumTotalHomSummand,
          LinearMap.comp_apply, LinearMap.inl_apply, sumTotalHomFromProd,
          LinearMap.coprod_apply, totalHomMap_inl_homInclusion, map_zero, add_zero,
          LinearMap.id_apply]
      · have hf : f = 0 := Subsingleton.elim (α := PUnit.{v + 1}) f 0
        subst hf
        simp
      · have hf : f = 0 := Subsingleton.elim (α := PUnit.{v + 1}) f 0
        subst hf
        simp
      · rw [LinearMap.comp_apply, sumTotalHomToProd_homInclusion, sumTotalHomSummand,
          LinearMap.comp_apply, LinearMap.inr_apply, sumTotalHomFromProd,
          LinearMap.coprod_apply, map_zero, totalHomMap_inr_homInclusion, zero_add,
          LinearMap.id_apply])

/-- `sumTotalHomEquiv` sends a left-summand inclusion `(Sum.inl X, Sum.inl Y)` to the first
factor. -/
@[simp]
theorem sumTotalHomEquiv_homInclusion_inl (X Y : C) (f : homModule (R := R) X Y) :
    sumTotalHomEquiv R C D (homInclusion (Sum.inl X) (Sum.inl Y) f) =
      (homInclusion X Y f, 0) := by
  simp [sumTotalHomEquiv, sumTotalHomToProd_homInclusion, sumTotalHomSummand]

/-- `sumTotalHomEquiv` sends a right-summand inclusion `(Sum.inr U, Sum.inr V)` to the second
factor. -/
@[simp]
theorem sumTotalHomEquiv_homInclusion_inr (U V : D) (g : homModule (R := R) U V) :
    sumTotalHomEquiv R C D (homInclusion (Sum.inr U) (Sum.inr V) g) =
      (0, homInclusion U V g) := by
  simp [sumTotalHomEquiv, sumTotalHomToProd_homInclusion, sumTotalHomSummand]

/-- `sumTotalHomEquiv` vanishes on cross-summand inclusions `(Sum.inl X, Sum.inr V)`. -/
@[simp]
theorem sumTotalHomEquiv_homInclusion_inl_inr (X : C) (V : D)
    (f : homModule (R := R) (Sum.inl X : C ⊕ D) (Sum.inr V)) :
    sumTotalHomEquiv R C D (homInclusion (Sum.inl X) (Sum.inr V) f) = 0 := by
  simp [sumTotalHomEquiv, sumTotalHomToProd_homInclusion, sumTotalHomSummand]

/-- `sumTotalHomEquiv` vanishes on cross-summand inclusions `(Sum.inr U, Sum.inl Y)`. -/
@[simp]
theorem sumTotalHomEquiv_homInclusion_inr_inl (U : D) (Y : C)
    (f : homModule (R := R) (Sum.inr U : C ⊕ D) (Sum.inl Y)) :
    sumTotalHomEquiv R C D (homInclusion (Sum.inr U) (Sum.inl Y) f) = 0 := by
  simp [sumTotalHomEquiv, sumTotalHomToProd_homInclusion, sumTotalHomSummand]

/-- Explicit formula for the inverse of `sumTotalHomEquiv` via the coproduct injections. -/
@[simp]
theorem sumTotalHomEquiv_symm_apply (p : TotalHom R C × TotalHom R D) :
    (sumTotalHomEquiv R C D).symm p =
      (Hom.inl R C D).totalHomMap p.1 + (Hom.inr R C D).totalHomMap p.2 := by
  rfl

/-- Characterization of `sumTotalHomEquiv R C D z = p` in terms of the coproduct injections. -/
theorem sumTotalHomEquiv_eq_iff (z : TotalHom R (C ⊕ D))
    (p : TotalHom R C × TotalHom R D) :
    sumTotalHomEquiv R C D z = p ↔
      z = (Hom.inl R C D).totalHomMap p.1 + (Hom.inr R C D).totalHomMap p.2 := by
  rw [← sumTotalHomEquiv_symm_apply]
  exact (LinearEquiv.eq_symm_apply (sumTotalHomEquiv R C D)).symm

/-- Applying `sumTotalHomEquiv` after `(Hom.inl R C D).totalHomMap` injects into the first
factor. -/
@[simp]
theorem sumTotalHomEquiv_totalHomMap_inl (x : TotalHom R C) :
    sumTotalHomEquiv R C D ((Hom.inl R C D).totalHomMap x) = (x, 0) := by
  have h := LinearMap.congr_fun (sumTotalHomToProd_comp_inl (R := R) (C := C) (D := D)) x
  simpa [sumTotalHomEquiv] using h

/-- Applying `sumTotalHomEquiv` after `(Hom.inr R C D).totalHomMap` injects into the second
factor. -/
@[simp]
theorem sumTotalHomEquiv_totalHomMap_inr (y : TotalHom R D) :
    sumTotalHomEquiv R C D ((Hom.inr R C D).totalHomMap y) = (0, y) := by
  have h := LinearMap.congr_fun (sumTotalHomToProd_comp_inr (R := R) (C := C) (D := D)) y
  simpa [sumTotalHomEquiv] using h

/-- An element `z` of `TotalHom R (C ⊕ D)` lies in total degree `n` if and only if both factors
of `sumTotalHomEquiv R C D z` lie in total degree `n`. -/
theorem sumTotalHomEquiv_mem_totalGrading_piece_iff (n : ℤ) (z : TotalHom R (C ⊕ D)) :
    (sumTotalHomEquiv R C D z).1 ∈ (totalGrading R C).piece n ∧
        (sumTotalHomEquiv R C D z).2 ∈ (totalGrading R D).piece n ↔
      z ∈ (totalGrading R (C ⊕ D)).piece n := by
  set x := (sumTotalHomEquiv R C D z).1
  set y := (sumTotalHomEquiv R C D z).2
  have hz : z = (Hom.inl R C D).totalHomMap x + (Hom.inr R C D).totalHomMap y :=
    ((sumTotalHomEquiv R C D).symm_apply_apply z).symm.trans
      (sumTotalHomEquiv_symm_apply (sumTotalHomEquiv R C D z))
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hz_mem ↦ ?_⟩
  · rw [hz]
    exact add_mem ((Hom.inl R C D).totalHomMap_mem_totalGrading_piece hx)
      ((Hom.inr R C D).totalHomMap_mem_totalGrading_piece hy)
  · rw [mem_totalGrading_piece_iff, mem_totalGrading_piece_iff]
    refine ⟨fun X Y ↦ ?_, fun U V ↦ ?_⟩
    · have hproj : homProjection (Sum.inl X) (Sum.inl Y) z = homProjection X Y x :=
        calc
          homProjection (Sum.inl X) (Sum.inl Y) z =
              homProjection (Sum.inl X) (Sum.inl Y) ((Hom.inl R C D).totalHomMap x) +
                homProjection (Sum.inl X) (Sum.inl Y) ((Hom.inr R C D).totalHomMap y) := by
            rw [hz, map_add]
          _ = homProjection X Y x + 0 :=
            congrArg₂ (· + ·)
              ((Hom.inl R C D).homProjection_totalHomMap_of_injective Sum.inl_injective X Y x)
              ((Hom.inr R C D).homProjection_totalHomMap_of_not
                (fun ⟨⟨u, hu⟩, _⟩ ↦ by cases hu) y)
          _ = homProjection X Y x := add_zero _
      simpa [hproj] using homProjection_mem_piece hz_mem (Sum.inl X) (Sum.inl Y)
    · have hproj : homProjection (Sum.inr U) (Sum.inr V) z = homProjection U V y :=
        calc
          homProjection (Sum.inr U) (Sum.inr V) z =
              homProjection (Sum.inr U) (Sum.inr V) ((Hom.inl R C D).totalHomMap x) +
                homProjection (Sum.inr U) (Sum.inr V) ((Hom.inr R C D).totalHomMap y) := by
            rw [hz, map_add]
          _ = 0 + homProjection U V y :=
            congrArg₂ (· + ·)
              ((Hom.inl R C D).homProjection_totalHomMap_of_not
                (fun ⟨⟨u, hu⟩, _⟩ ↦ by cases hu) x)
              ((Hom.inr R C D).homProjection_totalHomMap_of_injective Sum.inr_injective U V y)
          _ = homProjection U V y := zero_add _
      simpa [hproj] using homProjection_mem_piece hz_mem (Sum.inr U) (Sum.inr V)

end SumEquiv

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def boolTwoDegObj (R : Type w) [Ring R] :
    CategoryTheory.GradedObject ℤ (ModuleCat.{w} R) :=
  fun p ↦ if p = 0 then ModuleCat.of R R else
    if p = 1 then ModuleCat.of R R else ModuleCat.of R PUnit.{w + 1}

@[instance_reducible]
private noncomputable def unitSingleDegQuiver (R : Type w) [Ring R] :
    GradedLinearQuiver.{0, w, w} R Unit where
  homModule _ _ := ModuleCat.of R R
  grading _ _ :=
    InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ModuleCat.of R R))

/-- Over any nontrivial ring `R`, there exists a two-object graded linear quiver on `Bool` with
nonzero homogeneous morphisms in both degrees `0` and `1` admitting a quiver morphism whose
induced total-module map is injective and detects total degrees. -/
theorem exists_injective_totalHomMap_nontrivial (R : Type w) [instR : Ring R] [Nontrivial R] :
    ∃ (instB : GradedLinearQuiver.{0, w, w} R Bool)
      (D : Type) (instD : GradedLinearQuiver.{0, w, w} R D)
      (F : @Hom R instR Bool D instB instD)
      (f₀ : grHom R false true 0) (f₁ : grHom R false true 1),
      f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ Function.Injective F.totalHomMap ∧
        ∀ (n : ℤ) (x : TotalHom R Bool),
          F.totalHomMap x ∈ (totalGrading R D).piece n ↔
            x ∈ (totalGrading R Bool).piece n := by
  let instB : GradedLinearQuiver.{0, w, w} R Bool :=
    ofGradedHom (R := R) fun _ _ ↦ boolTwoDegObj R
  let instD : GradedLinearQuiver.{0, w, w} R (Bool ⊕ Bool) := instGradedLinearQuiverSum
  let e₀ : boolTwoDegObj R 0 := (1 : R)
  let e₁ : boolTwoDegObj R 1 := (1 : R)
  let f₀ : @grHom R instR Bool instB false true 0 :=
    ⟨DirectSum.lof R ℤ (fun q ↦ boolTwoDegObj R q) 0 e₀, by
      rw [grading_ofGradedHom, InternalGrading.ofGradedObject_piece]
      exact LinearMap.mem_range_self _ e₀⟩
  let f₁ : @grHom R instR Bool instB false true 1 :=
    ⟨DirectSum.lof R ℤ (fun q ↦ boolTwoDegObj R q) 1 e₁, by
      rw [grading_ofGradedHom, InternalGrading.ofGradedObject_piece]
      exact LinearMap.mem_range_self _ e₁⟩
  refine ⟨instB, Bool ⊕ Bool, instD, @Hom.inl R instR Bool Bool instB instB, f₀, f₁, ?_, ?_,
    @Hom.totalHomMap_inl_injective R instR Bool Bool instB instB,
    @Hom.totalHomMap_inl_mem_totalGrading_piece_iff R instR Bool Bool instB instB⟩
  · intro h0
    have he0 : e₀ = 0 := by
      simpa [f₀] using
        congrArg (DirectSum.component R ℤ (fun q ↦ boolTwoDegObj R q) 0 ∘ Subtype.val) h0
    exact one_ne_zero (α := R) he0
  · intro h1
    have he1 : e₁ = 0 := by
      simpa [f₁] using
        congrArg (DirectSum.component R ℤ (fun q ↦ boolTwoDegObj R q) 1 ∘ Subtype.val) h1
    exact one_ne_zero (α := R) he1

/-- Over any nontrivial ring `R`, collapsing a two-object induced quiver onto a nontrivial
one-object quiver produces a graded quiver morphism that is bijective on every individual
morphism module yet whose induced total-module map fails to be injective. -/
theorem exists_bijective_map_not_injective_totalHomMap (R : Type w) [instR : Ring R]
    [Nontrivial R] :
    ∃ (B D : Type) (instB : GradedLinearQuiver.{0, w, w} R B)
      (instD : GradedLinearQuiver.{0, w, w} R D)
      (F : @Hom R instR B D instB instD),
      (∀ X Y : B, Function.Bijective (F.map X Y)) ∧ ¬ Function.Injective F.totalHomMap := by
  let instU : GradedLinearQuiver.{0, w, w} R Unit := unitSingleDegQuiver R
  let φ : Bool → Unit := fun _ ↦ ()
  let instB : GradedLinearQuiver.{0, w, w} R (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) :=
    inferInstance
  let F : @Hom R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) Unit instB instU :=
    @InducedQuiver.hom R instR Unit Bool instU φ
  refine ⟨TauCeti.GradedLinearQuiver.InducedQuiver Unit φ, Unit, instB, instU, F,
    fun _ _ ↦ Function.bijective_id, ?_⟩
  intro hinj
  let u : @TotalHom R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB :=
    @homInclusion R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB
      ⟨false⟩ ⟨false⟩ (1 : R)
  let v : @TotalHom R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB :=
    @homInclusion R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB
      ⟨true⟩ ⟨true⟩ (1 : R)
  have huv_map : F.totalHomMap u = F.totalHomMap v := by
    simp [F, u, v, φ]
  have huv : u = v := hinj huv_map
  have hproj := congrArg (@homProjection R instR
    (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB ⟨false⟩ ⟨false⟩) huv
  have h1 : @homProjection R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB
      ⟨false⟩ ⟨false⟩ u = (1 : R) :=
    @homProjection_homInclusion R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB
      ⟨false⟩ ⟨false⟩ (1 : R)
  have h2 : @homProjection R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ) instB
      ⟨false⟩ ⟨false⟩ v = (0 : R) :=
    @homProjection_homInclusion_of_ne R instR (TauCeti.GradedLinearQuiver.InducedQuiver Unit φ)
      instB ⟨true⟩ ⟨true⟩ ⟨false⟩ ⟨false⟩
      (fun h ↦ by cases congrArg TauCeti.GradedLinearQuiver.InducedQuiver.obj (congrArg Prod.fst h))
      (1 : R)
  rw [h1, h2] at hproj
  exact one_ne_zero (α := R) hproj

end Witnesses

end PaperLib.CategoryTheory.GradedLinearQuiver
