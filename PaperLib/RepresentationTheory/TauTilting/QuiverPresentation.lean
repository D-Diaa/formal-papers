module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule

import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel

/-!
# Bound-Quiver Projective Ideals, Vertex Simples, and Quotient-Module Descent

This module develops bound-quiver module presentation infrastructure over a commutative base ring
or field `k` and finite-vertex quiver `Q`:

1. **Vertex idempotents and vertex projective ideals**: the quotient idempotents
   `ModuleCat.quotientVertexIdem` in `pathAlgebra k Q ⧸ I`, their completeness and orthogonality,
   the vertex projective left ideals `ModuleCat.vertexProjIdeal`, idempotent corner pieces
   `ModuleCat.vertexPiece`, Hom-piece identifications `ModuleCat.homIdempotentSpanEquiv` and
   `ModuleCat.moduleCatHomVertexProjIdealEquiv`, and right-multiplication morphisms
   `ModuleCat.rightMulVertexProj`.
2. **Vertex simple modules and exhaustiveness**: the one-dimensional vertex simple modules
   `ModuleCat.vertexSimple`, identification of the radical quotient of
   `ModuleCat.vertexProjIdeal` for an admissible ideal `I`, primitivity of
   `ModuleCat.quotientVertexIdem`, indecomposability and pairwise non-isomorphism of vertex
   projectives, classification of all simple modules, and exhaustiveness
   `ModuleCat.isExhaustiveIndecomposableProjectiveFamily_vertexProjIdeal`.
3. **Quotient-ring module descent and `QuiverRep` annihilation**: `ModuleCat.quotModule` descending
   `R`-modules annihilated by a two-sided ideal `I` to `R ⧸ I`-modules (preserving
   indecomposability, finite-dimensionality, short exactness, and biproducts), two-sided ideal
   generation annihilation `ModuleCat.isTorsionBySet_twoSidedIdeal_span_iff`, and `arrowIdeal ^ 2`
   annihilation criteria for quiver representations
   (`ModuleCat.isTorsionBySet_arrowIdeal_sq_asModule_iff` and
   `ModuleCat.isTorsionBySet_arrowIdeal_sq_asModuleShrink_iff`).
4. **Auslander–Reiten translate Hom vanishing**: the minimal projective presentation criterion
   `ModuleCat.subsingleton_hom_arTranslate_iff_surjective_lcomp`.

## Main declarations

* `ModuleCat.quotientVertexIdem`, `ModuleCat.quotientVertexIdem_def`,
  `ModuleCat.quotientVertexIdem_mul_self`, `ModuleCat.quotientVertexIdem_mul_of_ne`,
  `ModuleCat.sum_quotientVertexIdem`, `ModuleCat.completeOrthogonalIdempotents_quotientVertexIdem`,
  `ModuleCat.quotientVertexIdem_ne_zero`: vertex idempotents in `pathAlgebra k Q ⧸ I`.
* `ModuleCat.vertexProjIdeal`, `ModuleCat.vertexProjIdeal_def`, `ModuleCat.vertexPiece`,
  `ModuleCat.mem_vertexPiece_iff`, `ModuleCat.homIdempotentSpanEquiv`,
  `ModuleCat.moduleCatHomVertexProjIdealEquiv`, `ModuleCat.rightMulVertexProj`: vertex projective
  ideals, idempotent pieces, Hom identifications, and right-multiplication maps.
* `ModuleCat.vertexSimple`, `ModuleCat.isSimpleModule_vertexSimple`,
  `ModuleCat.finrank_vertexSimple`, `ModuleCat.not_nonempty_iso_vertexSimple_of_ne`,
  `ModuleCat.vertexProjIdealQuotientJacobsonEquiv`,
  `ModuleCat.isPrimitiveIdempotent_quotientVertexIdem`, `ModuleCat.indecomposable_vertexProjIdeal`,
  `ModuleCat.not_nonempty_iso_vertexProjIdeal_of_ne`,
  `ModuleCat.exists_nonempty_iso_vertexSimple_of_isSimpleModule`,
  `ModuleCat.isExhaustiveIndecomposableProjectiveFamily_vertexProjIdeal`: vertex simple modules and
  admissible-ideal classification.
* `ModuleCat.quotModule`, `ModuleCat.quotModule_mk_smul`, `ModuleCat.quotModuleRestrictScalarsIso`,
  `ModuleCat.quotModuleHomEquiv`, `ModuleCat.indecomposable_quotModule_iff`,
  `ModuleCat.finiteDimensional_quotModule`, `ModuleCat.shortExact_quotModule_iff`,
  `ModuleCat.quotModuleBiprodIso`, `ModuleCat.isTorsionBySet_twoSidedIdeal_span_iff`,
  `ModuleCat.isTorsionBySet_arrowIdeal_sq_asModule_iff`,
  `ModuleCat.isTorsionBySet_arrowIdeal_sq_asModuleShrink_iff`: quotient-module descent and
  radical-square annihilation criteria.
* `ModuleCat.subsingleton_hom_arTranslate_iff_surjective_lcomp`: minimal projective presentation
  criterion for `Hom(N, τ M) = 0`.
-/

@[expose] public section

universe u v w t

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.PathAlgebra
open scoped ModuleCat.Algebra Pointwise

/-! ### 1. Vertex Idempotents and Vertex Projective Ideals -/

section VertexIdempotents

variable {k : Type u} {Q : Type v} [CommRing k] [_root_.Quiver.{w} Q]

section Finite

variable [Finite Q] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- The image of the vertex idempotent `eᵥ` in the quotient algebra `pathAlgebra k Q ⧸ I`. -/
noncomputable def quotientVertexIdem (v : Q) : pathAlgebra k Q ⧸ I :=
  Ideal.Quotient.mk I (PathAlgebra.vertexIdempotent k v)

/-- Definitional formula for `ModuleCat.quotientVertexIdem`. -/
theorem quotientVertexIdem_def (v : Q) :
    quotientVertexIdem I v = Ideal.Quotient.mk I (PathAlgebra.vertexIdempotent k v) := rfl

variable {I}

@[simp] theorem quotientVertexIdem_mul_self (v : Q) :
    quotientVertexIdem I v * quotientVertexIdem I v = quotientVertexIdem I v := by
  rw [quotientVertexIdem_def, ← map_mul, PathAlgebra.vertexIdempotent_mul_self]

/-- Each quotient vertex element `quotientVertexIdem I v` is idempotent. -/
theorem isIdempotentElem_quotientVertexIdem (v : Q) :
    IsIdempotentElem (quotientVertexIdem I v) := quotientVertexIdem_mul_self v

@[simp] theorem quotientVertexIdem_mul_of_ne {u v : Q} (h : u ≠ v) :
    quotientVertexIdem I u * quotientVertexIdem I v = 0 := by
  rw [quotientVertexIdem_def, quotientVertexIdem_def, ← map_mul,
    PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne h, map_zero]

/-- For an admissible ideal over a nontrivial commutative ring, every quotient vertex idempotent is
nonzero. -/
theorem quotientVertexIdem_ne_zero [Nontrivial k] (hI : IsAdmissibleIdeal I) (v : Q) :
    quotientVertexIdem I v ≠ 0 := by
  rw [quotientVertexIdem_def, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hI.vertexIdempotent_notMem v

end Finite

section Fintype

variable [Fintype Q] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- The quotient vertex idempotents sum to `1`. -/
theorem sum_quotientVertexIdem : ∑ v : Q, quotientVertexIdem I v = 1 := by
  simp only [quotientVertexIdem_def, ← map_sum, ← PathAlgebra.one_def, map_one]

/-- The quotient vertex idempotents form a complete orthogonal family of idempotents in
`pathAlgebra k Q ⧸ I`. -/
theorem completeOrthogonalIdempotents_quotientVertexIdem :
    CompleteOrthogonalIdempotents (quotientVertexIdem I) where
  idem := quotientVertexIdem_mul_self
  ortho _ _ h := quotientVertexIdem_mul_of_ne h
  complete := sum_quotientVertexIdem I

end Fintype

end VertexIdempotents

section VertexProjIdeal

variable {k : Type u} {Q : Type v} [CommRing k] [_root_.Quiver.{w} Q] [Finite Q]
variable (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- The vertex projective left ideal `(pathAlgebra k Q ⧸ I) eᵥ` as an object of
`ModuleCat (pathAlgebra k Q ⧸ I)`. -/
noncomputable def vertexProjIdeal (v : Q) : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) :=
  ModuleCat.of _ (Ideal.span {quotientVertexIdem I v} : Ideal (pathAlgebra k Q ⧸ I))

/-- Definitional formula for `ModuleCat.vertexProjIdeal`. -/
theorem vertexProjIdeal_def (v : Q) :
    vertexProjIdeal I v =
      ModuleCat.of _ (Ideal.span {quotientVertexIdem I v} : Ideal (pathAlgebra k Q ⧸ I)) := rfl

/-- The underlying module of `vertexProjIdeal I v` is projective. -/
instance instModuleProjectiveVertexProjIdeal (v : Q) :
    Module.Projective (pathAlgebra k Q ⧸ I) (vertexProjIdeal I v) :=
  (isIdempotentElem_quotientVertexIdem v).projective_span_singleton

/-- `vertexProjIdeal I v` is a projective object of `ModuleCat (pathAlgebra k Q ⧸ I)`. -/
instance instProjectiveVertexProjIdeal (v : Q) : Projective (vertexProjIdeal I v) := inferInstance

/-- `vertexProjIdeal I v` is finitely generated over `pathAlgebra k Q ⧸ I`. -/
instance instModuleFiniteVertexProjIdeal (v : Q) :
    Module.Finite (pathAlgebra k Q ⧸ I) (vertexProjIdeal I v) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)

end VertexProjIdeal

section VertexProjIdealField

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Finite Q]
variable (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- Over a field, `vertexProjIdeal I v` is finite-dimensional whenever `pathAlgebra k Q ⧸ I` is
finite-dimensional. -/
instance instFiniteDimensionalVertexProjIdeal [FiniteDimensional k (pathAlgebra k Q ⧸ I)]
    (v : Q) : FiniteDimensional k (vertexProjIdeal I v) :=
  Module.Finite.trans (pathAlgebra k Q ⧸ I) (vertexProjIdeal I v)

end VertexProjIdealField

section VertexPiece

/-- The `k`-submodule `e • M` cut out of an `A`-module `M` by an element `e : A`. -/
def vertexPiece (k : Type u) {A : Type*} [CommRing k] [Ring A] [Algebra k A] (e : A)
    (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    Submodule k M :=
  e • (⊤ : Submodule k M)

/-- Definitional formula for `ModuleCat.vertexPiece`. -/
theorem vertexPiece_def (k : Type u) {A : Type*} [CommRing k] [Ring A] [Algebra k A] (e : A)
    (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    vertexPiece k e M = e • (⊤ : Submodule k M) := rfl

/-- For an idempotent `e`, membership in `vertexPiece k e M` is equivalent to `e • x = x`. -/
@[simp] theorem mem_vertexPiece_iff (k : Type u) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {e : A} (he : IsIdempotentElem e) (M : Type*) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] {x : M} :
    x ∈ vertexPiece k e M ↔ e • x = x := by
  rw [vertexPiece_def]
  exact he.mem_smul_top_iff_smul_eq_self

/-- Evaluation at the idempotent `e` identifies `Ideal.span {e} →ₗ[A] M` with `vertexPiece k e M`
`k`-linearly; the inverse sends `m ∈ e • M` to `⟨r, _⟩ ↦ r • m`. -/
noncomputable def homIdempotentSpanEquiv (k : Type u) {A : Type*} [CommRing k] [Ring A]
    [Algebra k A] {e : A} (he : IsIdempotentElem e) {M : Type*} [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] :
    ((Ideal.span {e} : Ideal A) →ₗ[A] M) ≃ₗ[k] vertexPiece k e M where
  toFun f := ⟨f ⟨e, Ideal.mem_span_singleton_self e⟩, by
    rw [mem_vertexPiece_iff k he, ← map_smul]
    exact congrArg f (Subtype.ext (by simpa using he.eq))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun m := (LinearMap.toSpanSingleton A M (m : M)).comp (Ideal.span {e} : Ideal A).subtype
  left_inv f := LinearMap.ext fun r ↦ by
    have hre : r.1 * e = r.1 := (mem_span_singleton_iff_mul_eq_self he).1 r.2
    calc (LinearMap.toSpanSingleton A M (f ⟨e, Ideal.mem_span_singleton_self e⟩) r.1)
        = r.1 • f ⟨e, Ideal.mem_span_singleton_self e⟩ := LinearMap.toSpanSingleton_apply _ _ _ _
      _ = f (r.1 • ⟨e, Ideal.mem_span_singleton_self e⟩) := (f.map_smul _ _).symm
      _ = f r := congrArg f (Subtype.ext (by simpa using hre))
  right_inv m := Subtype.ext <| by
    simpa [LinearMap.toSpanSingleton_apply] using (mem_vertexPiece_iff k he M).1 m.2

@[simp] theorem coe_homIdempotentSpanEquiv_apply (k : Type u) {A : Type*} [CommRing k] [Ring A]
    [Algebra k A] {e : A} (he : IsIdempotentElem e) {M : Type*} [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] (f : (Ideal.span {e} : Ideal A) →ₗ[A] M) :
    ((homIdempotentSpanEquiv k he f : vertexPiece k e M) : M) =
      f ⟨e, Ideal.mem_span_singleton_self e⟩ := rfl

@[simp] theorem homIdempotentSpanEquiv_symm_apply (k : Type u) {A : Type*} [CommRing k] [Ring A]
    [Algebra k A] {e : A} (he : IsIdempotentElem e) {M : Type*} [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M]
    (m : vertexPiece k e M) (r : (Ideal.span {e} : Ideal A)) :
    (homIdempotentSpanEquiv k he).symm m r = (r : A) • (m : M) := rfl

variable {k : Type u} {Q : Type v} [CommRing k] [_root_.Quiver.{w} Q] [Finite Q]
variable (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- Evaluation at `quotientVertexIdem I v` identifies `vertexProjIdeal I v ⟶ M` with
`vertexPiece k (quotientVertexIdem I v) M` `k`-linearly. -/
noncomputable def moduleCatHomVertexProjIdealEquiv (v : Q)
    (M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I)) :
    (vertexProjIdeal I v ⟶ M) ≃ₗ[k] vertexPiece k (quotientVertexIdem I v) M :=
  (ModuleCat.homLinearEquiv (S := k)).trans
    (homIdempotentSpanEquiv k (isIdempotentElem_quotientVertexIdem v))

@[simp] theorem coe_moduleCatHomVertexProjIdealEquiv_apply (v : Q)
    (M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I)) (f : vertexProjIdeal I v ⟶ M) :
    ((moduleCatHomVertexProjIdealEquiv I v M f : vertexPiece k (quotientVertexIdem I v) M) : M) =
      f ⟨quotientVertexIdem I v, Ideal.mem_span_singleton_self _⟩ := rfl

@[simp] theorem moduleCatHomVertexProjIdealEquiv_symm_apply (v : Q)
    (M : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I))
    (m : vertexPiece k (quotientVertexIdem I v) M) (x : vertexProjIdeal I v) :
    ((moduleCatHomVertexProjIdealEquiv I v M).symm m) x = x.1 • (m : M) := rfl

/-- Right multiplication by `z ∈ e_u A e_v` gives a morphism
`vertexProjIdeal I u ⟶ vertexProjIdeal I v`. -/
noncomputable def rightMulVertexProj (u v : Q) (z : pathAlgebra k Q ⧸ I)
    (hzL : quotientVertexIdem I u * z = z) (hzR : z * quotientVertexIdem I v = z) :
    vertexProjIdeal I u ⟶ vertexProjIdeal I v :=
  (moduleCatHomVertexProjIdealEquiv I u (vertexProjIdeal I v)).symm
    ⟨⟨z, Ideal.mem_span_singleton'.2 ⟨z, hzR⟩⟩,
      (mem_vertexPiece_iff k (isIdempotentElem_quotientVertexIdem u) _).2 (Subtype.ext hzL)⟩

@[simp] theorem coe_rightMulVertexProj_apply (u v : Q) (z : pathAlgebra k Q ⧸ I)
    (hzL : quotientVertexIdem I u * z = z) (hzR : z * quotientVertexIdem I v = z)
    (x : vertexProjIdeal I u) : (rightMulVertexProj I u v z hzL hzR x).1 = x.1 * z := rfl

/-- Evaluating `homIdempotentSpanEquiv` on `(rightMulVertexProj I u v z hzL hzR).hom` recovers
`z`. -/
theorem coe_homIdempotentSpanEquiv_rightMulVertexProj (u v : Q) (z : pathAlgebra k Q ⧸ I)
    (hzL : quotientVertexIdem I u * z = z) (hzR : z * quotientVertexIdem I v = z) :
    ((homIdempotentSpanEquiv k (isIdempotentElem_quotientVertexIdem u)
        (M := vertexProjIdeal I v) (rightMulVertexProj I u v z hzL hzR).hom :
        vertexPiece k (quotientVertexIdem I u) (vertexProjIdeal I v)) :
        vertexProjIdeal I v).1 = z :=
  hzL

end VertexPiece

/-! ### 2. Vertex Simple Modules and Admissible-Ideal Classification -/

section VertexSimple

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The vertex simple `pathAlgebra k Q ⧸ I`-module at `v` supported on `ULift.{max v w} k`,
where `pathAlgebra k Q ⧸ I` acts via trivial-coefficient evaluation at `v`. -/
noncomputable def vertexSimple (hI : I ≤ arrowIdeal k Q) (v : Q) :
    ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I) :=
  let : Module (pathAlgebra k Q ⧸ I) (ULift.{max v w} k) :=
    Module.compHom (ULift.{max v w} k)
      ((Pi.evalAlgHom k (fun _ : Q ↦ k) v).comp (PathAlgebra.quotientTrivialCoeff hI)).toRingHom
  ModuleCat.of (pathAlgebra k Q ⧸ I) (ULift.{max v w} k)

/-- The canonical `k`-linear equivalence `vertexSimple hI v ≃ₗ[k] k`. -/
noncomputable def vertexSimpleEquiv (hI : I ≤ arrowIdeal k Q) (v : Q) :
    vertexSimple hI v ≃ₗ[k] k where
  toFun x := (x : ULift.{max v w} k).down
  invFun c := (ULift.up c : ULift.{max v w} k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let y : ULift.{max v w} k := x
    change (((Pi.evalAlgHom k (fun _ : Q ↦ k) v).comp
      (PathAlgebra.quotientTrivialCoeff hI)) (algebraMap k _ r) • y).down = r * y.down
    rw [AlgHom.commutes]
    rfl

@[simp] theorem vertexSimpleEquiv_apply (hI : I ≤ arrowIdeal k Q) (v : Q)
    (x : vertexSimple hI v) : vertexSimpleEquiv hI v x = (x : ULift.{max v w} k).down := rfl

@[simp] theorem vertexSimpleEquiv_symm_apply (hI : I ≤ arrowIdeal k Q) (v : Q) (c : k) :
    (vertexSimpleEquiv hI v).symm c = (ULift.up c : ULift.{max v w} k) := rfl

/-- Scalar multiplication on `vertexSimple hI v` acts through `quotientTrivialCoeff hI · v`. -/
theorem smul_vertexSimple (hI : I ≤ arrowIdeal k Q) (v : Q)
    (a : pathAlgebra k Q ⧸ I) (x : vertexSimple hI v) :
    a • x = PathAlgebra.quotientTrivialCoeff hI a v • x := by
  apply (vertexSimpleEquiv hI v).injective
  have hR := (vertexSimpleEquiv hI v).map_smul (PathAlgebra.quotientTrivialCoeff hI a v) x
  exact (smul_eq_mul _ _).symm.trans hR.symm

/-- `vertexSimple hI v` is a simple `(pathAlgebra k Q ⧸ I)`-module. -/
instance isSimpleModule_vertexSimple (hI : I ≤ arrowIdeal k Q) (v : Q) :
    IsSimpleModule (pathAlgebra k Q ⧸ I) (vertexSimple hI v) := by
  let φ : (pathAlgebra k Q ⧸ I) →+* k :=
    ((Pi.evalAlgHom k (fun _ : Q ↦ k) v).comp (PathAlgebra.quotientTrivialCoeff hI)).toRingHom
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨algebraMap k _ c, ((Pi.evalAlgHom k (fun _ : Q ↦ k) v).comp
      (PathAlgebra.quotientTrivialCoeff hI)).commutes c⟩
  have : RingHomSurjective φ := ⟨hsurj⟩
  let l : vertexSimple hI v →ₛₗ[φ] k :=
    { toFun := fun x ↦ vertexSimpleEquiv hI v x
      map_add' := fun x y ↦ map_add (vertexSimpleEquiv hI v) x y
      map_smul' := fun _ _ ↦ rfl }
  exact (l.isSimpleModule_iff_of_bijective (vertexSimpleEquiv hI v).bijective).mpr inferInstance

/-- `vertexSimple hI v` is finite-dimensional over `k`. -/
instance finiteDimensional_vertexSimple (hI : I ≤ arrowIdeal k Q) (v : Q) :
    FiniteDimensional k (vertexSimple hI v) :=
  (vertexSimpleEquiv hI v).symm.finiteDimensional

/-- Every vertex simple module has `k`-dimension `1`. -/
theorem finrank_vertexSimple (hI : I ≤ arrowIdeal k Q) (v : Q) :
    Module.finrank k (vertexSimple hI v) = 1 :=
  (vertexSimpleEquiv hI v).finrank_eq.trans (Module.finrank_self k)

@[simp]
theorem quotientVertexIdem_smul_vertexSimple_self (hI : I ≤ arrowIdeal k Q)
    (v : Q) (x : vertexSimple hI v) : quotientVertexIdem I v • x = x := by
  classical
  rw [smul_vertexSimple, quotientVertexIdem_def, PathAlgebra.quotientTrivialCoeff_mk,
    PathAlgebra.trivialCoeff_vertexIdempotent, Pi.single_eq_same, one_smul]

@[simp]
theorem quotientVertexIdem_smul_vertexSimple_of_ne (hI : I ≤ arrowIdeal k Q)
    {u v : Q} (h : u ≠ v) (x : vertexSimple hI v) : quotientVertexIdem I u • x = 0 := by
  classical
  rw [smul_vertexSimple, quotientVertexIdem_def, PathAlgebra.quotientTrivialCoeff_mk,
    PathAlgebra.trivialCoeff_vertexIdempotent, Pi.single_eq_of_ne (Ne.symm h), zero_smul]

/-- Vertex simple modules at distinct vertices are non-isomorphic. -/
theorem not_nonempty_iso_vertexSimple_of_ne (hI : I ≤ arrowIdeal k Q)
    {u v : Q} (h : u ≠ v) : ¬ Nonempty (vertexSimple hI u ≅ vertexSimple hI v) := by
  rintro ⟨e⟩
  let x : vertexSimple hI u := (vertexSimpleEquiv hI u).symm 1
  have hx : x ≠ 0 := fun hx0 ↦
    one_ne_zero ((congrArg (vertexSimpleEquiv hI u) hx0).trans (map_zero _))
  have h1 : quotientVertexIdem I u • e.hom x = e.hom x := by
    rw [← map_smul, quotientVertexIdem_smul_vertexSimple_self]
  have h2 : quotientVertexIdem I u • e.hom x = 0 :=
    quotientVertexIdem_smul_vertexSimple_of_ne hI h (e.hom x)
  exact hx (e.toLinearEquiv.injective (by
    rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, map_zero, ← h1, h2]))

end VertexSimple

section AdmissibleClassification

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- For an admissible ideal `I`, the radical top `vertexProjIdeal I v ⧸ J • ⊤` is isomorphic
to `vertexSimple hAdm.le_arrowIdeal v`. -/
noncomputable def vertexProjIdealQuotientJacobsonEquiv (hAdm : IsAdmissibleIdeal I) (v : Q) :
    (vertexProjIdeal I v ⧸
      Ring.jacobson (pathAlgebra k Q ⧸ I) •
        (⊤ : Submodule (pathAlgebra k Q ⧸ I) (vertexProjIdeal I v))) ≃ₗ[pathAlgebra k Q ⧸ I]
      vertexSimple hAdm.le_arrowIdeal v := by
  let A := pathAlgebra k Q ⧸ I
  let x₀ : vertexSimple hAdm.le_arrowIdeal v := (vertexSimpleEquiv hAdm.le_arrowIdeal v).symm 1
  let f : vertexProjIdeal I v →ₗ[A] vertexSimple hAdm.le_arrowIdeal v :=
    (LinearMap.toSpanSingleton A _ x₀).comp
      (Ideal.span {quotientVertexIdem I v} : Ideal A).subtype
  let e₀ : vertexProjIdeal I v := ⟨quotientVertexIdem I v, Ideal.mem_span_singleton_self _⟩
  have hfx₀ : f e₀ = x₀ := by
    change quotientVertexIdem I v • x₀ = x₀
    exact quotientVertexIdem_smul_vertexSimple_self hAdm.le_arrowIdeal v x₀
  have hf_ne : f ≠ 0 := by
    intro h0
    have hfx0 : f e₀ = 0 := by rw [h0, LinearMap.zero_apply]
    rw [hfx₀] at hfx0
    exact one_ne_zero ((congrArg (vertexSimpleEquiv hAdm.le_arrowIdeal v) hfx0).trans (map_zero _))
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_ne_zero hf_ne
  have hker : LinearMap.ker f =
      Ring.jacobson A • (⊤ : Submodule A (vertexProjIdeal I v)) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx_mem : x.1 ∈ Ring.jacobson A := by
        rw [hAdm.jacobson_eq_map_arrowIdeal, ← PathAlgebra.ker_quotientTrivialCoeff
          hAdm.le_arrowIdeal, RingHom.mem_ker]
        funext u
        by_cases huv : u = v
        · subst huv
          have hfx : f x = 0 := LinearMap.mem_ker.mp hx
          have hmul : x.1 • x₀ = 0 := hfx
          rw [smul_vertexSimple] at hmul
          have hcoeff := congrArg (vertexSimpleEquiv hAdm.le_arrowIdeal u) hmul
          rw [map_smul, map_zero, smul_eq_mul] at hcoeff
          change PathAlgebra.quotientTrivialCoeff hAdm.le_arrowIdeal x.1 u * 1 = 0 at hcoeff
          rwa [mul_one] at hcoeff
        · classical
          have hx_mul : x.1 * quotientVertexIdem I v = x.1 :=
            (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_quotientVertexIdem v)).1 x.2
          have hq := congrArg (fun a ↦ PathAlgebra.quotientTrivialCoeff hAdm.le_arrowIdeal a u)
            hx_mul.symm
          have hq' : PathAlgebra.quotientTrivialCoeff hAdm.le_arrowIdeal
              (quotientVertexIdem I v) u = 0 := by
            rw [quotientVertexIdem_def, PathAlgebra.quotientTrivialCoeff_mk,
              PathAlgebra.trivialCoeff_vertexIdempotent, Pi.single_eq_of_ne huv]
          rw [map_mul, Pi.mul_apply, hq', mul_zero] at hq
          exact hq
      have hx_eq : x = x.1 • spanSingletonGenerator (quotientVertexIdem I v) :=
        (smul_spanSingletonGenerator (isIdempotentElem_quotientVertexIdem v) x).symm
      rw [hx_eq]
      exact Submodule.smul_mem_smul hx_mem Submodule.mem_top
    · rw [Submodule.smul_le]
      intro a ha x _
      rw [LinearMap.mem_ker, map_smul]
      rw [hAdm.jacobson_eq_map_arrowIdeal, ← PathAlgebra.ker_quotientTrivialCoeff
        hAdm.le_arrowIdeal, RingHom.mem_ker] at ha
      rw [smul_vertexSimple, ha, Pi.zero_apply, zero_smul]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf_surj)

/-- For an admissible ideal `I`, every quotient vertex idempotent is primitive. -/
theorem isPrimitiveIdempotent_quotientVertexIdem (hAdm : IsAdmissibleIdeal I) (v : Q) :
    IsPrimitiveIdempotent (quotientVertexIdem I v) := by
  have hsimple : IsSimpleModule (pathAlgebra k Q ⧸ I)
      (vertexProjIdeal I v ⧸
        Ring.jacobson (pathAlgebra k Q ⧸ I) •
          (⊤ : Submodule (pathAlgebra k Q ⧸ I) (vertexProjIdeal I v))) :=
    IsSimpleModule.congr (vertexProjIdealQuotientJacobsonEquiv hAdm v)
  let : IsSimpleModule (pathAlgebra k Q ⧸ I)
      ((Ideal.span {quotientVertexIdem I v} : Ideal (pathAlgebra k Q ⧸ I)) ⧸
        Ring.jacobson (pathAlgebra k Q ⧸ I) •
          (⊤ : Submodule (pathAlgebra k Q ⧸ I)
            (Ideal.span {quotientVertexIdem I v} : Ideal (pathAlgebra k Q ⧸ I)))) := hsimple
  exact isPrimitiveIdempotent_of_isSimpleModule_quotient_jacobson_smul_top
    (isIdempotentElem_quotientVertexIdem v)

/-- For an admissible ideal `I`, every vertex projective ideal `vertexProjIdeal I v` is
indecomposable in `ModuleCat (pathAlgebra k Q ⧸ I)`. -/
theorem indecomposable_vertexProjIdeal (hAdm : IsAdmissibleIdeal I) (v : Q) :
    Indecomposable (vertexProjIdeal I v) :=
  (indecomposable_iff_isIndecomposableModule (vertexProjIdeal I v)).mpr
    (isPrimitiveIdempotent_quotientVertexIdem hAdm v).isIndecomposableModule

/-- For an admissible ideal `I`, vertex projective ideals at distinct vertices are
non-isomorphic. -/
theorem not_nonempty_iso_vertexProjIdeal_of_ne (hAdm : IsAdmissibleIdeal I) {u v : Q}
    (h : u ≠ v) : ¬ Nonempty (vertexProjIdeal I u ≅ vertexProjIdeal I v) := by
  rintro ⟨e⟩
  let A := pathAlgebra k Q ⧸ I
  have hmap : (Ring.jacobson A • (⊤ : Submodule A (vertexProjIdeal I u))).map
      e.toLinearEquiv.toLinearMap =
      Ring.jacobson A • (⊤ : Submodule A (vertexProjIdeal I v)) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr
      e.toLinearEquiv.surjective]
  let eqTop := Submodule.Quotient.equiv _ _ e.toLinearEquiv hmap
  let eqSimple := ((vertexProjIdealQuotientJacobsonEquiv hAdm u).symm.trans eqTop).trans
    (vertexProjIdealQuotientJacobsonEquiv hAdm v)
  exact not_nonempty_iso_vertexSimple_of_ne hAdm.le_arrowIdeal h ⟨eqSimple.toModuleIso⟩

/-- For an admissible ideal `I`, every simple `pathAlgebra k Q ⧸ I`-module is isomorphic to some
`vertexSimple hAdm.le_arrowIdeal v`. -/
theorem exists_nonempty_iso_vertexSimple_of_isSimpleModule (hAdm : IsAdmissibleIdeal I)
    (S : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I))
    [IsSimpleModule (pathAlgebra k Q ⧸ I) S] :
    ∃ v : Q, Nonempty (S ≅ vertexSimple hAdm.le_arrowIdeal v) := by
  let _ := Fintype.ofFinite Q
  let A := pathAlgebra k Q ⧸ I
  obtain ⟨v, f, hf⟩ :=
    (completeOrthogonalIdempotents_quotientVertexIdem I).exists_surjective_of_isSimpleModule S
  have hsimpleHead : IsSimpleModule A
      (vertexProjIdeal I v ⧸ Ring.jacobson A • (⊤ : Submodule A (vertexProjIdeal I v))) :=
    IsSimpleModule.congr (vertexProjIdealQuotientJacobsonEquiv hAdm v)
  let : IsSimpleModule A
      ((Ideal.span {quotientVertexIdem I v} : Ideal A) ⧸
        Ring.jacobson A •
          (⊤ : Submodule A (Ideal.span {quotientVertexIdem I v} : Ideal A))) := hsimpleHead
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have hker : LinearMap.ker f =
      Ring.jacobson A • (⊤ : Submodule A (Ideal.span {quotientVertexIdem I v} : Ideal A)) :=
    ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hf)
  let e : S ≃ₗ[A] vertexSimple hAdm.le_arrowIdeal v :=
    ((f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
      (vertexProjIdealQuotientJacobsonEquiv hAdm v)
  exact ⟨v, ⟨e.toModuleIso⟩⟩

variable [FiniteDimensional k (pathAlgebra k Q ⧸ I)]

/-- When `pathAlgebra k Q ⧸ I` is finite-dimensional with `I` admissible, the vertex projective
ideals form an exhaustive family of indecomposable finitely generated projective modules. -/
theorem isExhaustiveIndecomposableProjectiveFamily_vertexProjIdeal
    (hAdm : IsAdmissibleIdeal I) :
    let : IsArtinianRing (pathAlgebra k Q ⧸ I) := IsArtinianRing.of_finite k _
    IsExhaustiveIndecomposableProjectiveFamily fun v : Q ↦
      (⟨vertexProjIdeal I v, finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩ :
        (finiteProjectiveModules (pathAlgebra k Q ⧸ I)).FullSubcategory) := by
  let : IsArtinianRing (pathAlgebra k Q ⧸ I) := IsArtinianRing.of_finite k _
  let _ := Fintype.ofFinite Q
  exact isExhaustiveIndecomposableProjectiveFamily_span_singleton
    (completeOrthogonalIdempotents_quotientVertexIdem I)
    (isPrimitiveIdempotent_quotientVertexIdem hAdm)

/-- When `pathAlgebra k Q ⧸ I` is finite-dimensional with `I` admissible, every indecomposable
finitely generated projective module is isomorphic to some `vertexProjIdeal I v`. -/
theorem exists_nonempty_iso_vertexProjIdeal_of_indecomposable_of_projective
    (hAdm : IsAdmissibleIdeal I) (P : ModuleCat.{max u v w} (pathAlgebra k Q ⧸ I))
    [Module.Finite (pathAlgebra k Q ⧸ I) P] [Projective P] (hP : Indecomposable P) :
    ∃ v : Q, Nonempty (P ≅ vertexProjIdeal I v) := by
  let _ : IsArtinianRing (pathAlgebra k Q ⧸ I) := IsArtinianRing.of_finite k _
  let _ : Module.Projective (pathAlgebra k Q ⧸ I) P :=
    (IsProjective.iff_projective (R := pathAlgebra k Q ⧸ I) P).mpr inferInstance
  have hPmod : IsIndecomposableModule (pathAlgebra k Q ⧸ I) P :=
    (indecomposable_iff_isIndecomposableModule P).mp hP
  obtain ⟨v, ⟨e⟩⟩ :=
    (isExhaustiveIndecomposableProjectiveFamily_iff _).mp
      (isExhaustiveIndecomposableProjectiveFamily_vertexProjIdeal hAdm)
      ⟨P, finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩ hPmod
  exact ⟨v, ⟨e.toModuleIso⟩⟩

end AdmissibleClassification

/-! ### 3. Quotient-Ring Module Descent and Quiver Representation Annihilation -/

section QuotModule

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- Descend an `R`-module annihilated by a two-sided ideal `I` to an `(R ⧸ I)`-module on the same
underlying carrier. -/
def quotModule (M : ModuleCat.{t} R) (hM : Module.IsTorsionBySet R M (I : Set R)) :
    ModuleCat.{t} (R ⧸ I) :=
  let : Module (R ⧸ I) M := hM.module
  ModuleCat.of (R ⧸ I) M

/-- Scalar multiplication on `quotModule I M hM` by `Ideal.Quotient.mk I r` agrees with the action
of `r` on `M`. -/
@[simp] theorem quotModule_mk_smul (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (r : R) (x : quotModule I M hM) :
    Ideal.Quotient.mk I r • x = r • (show M from x) := rfl

/-- Restricting the scalars of `quotModule I M hM` along `Ideal.Quotient.mk I` recovers `M`. -/
noncomputable def quotModuleRestrictScalarsIso (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (quotModule I M hM) ≅ M where
  hom := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (quotModule I M hM)) (Y := M)
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦
        (ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r x).trans
          (quotModule_mk_smul I M hM r x) }
  inv := ModuleCat.ofHom
    (X := M) (Y := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (quotModule I M hM))
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦
        ((ModuleCat.restrictScalars.smul_def' (M := quotModule I M hM)
          (Ideal.Quotient.mk I) r x).trans (quotModule_mk_smul I M hM r x)).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] theorem quotModuleRestrictScalarsIso_hom_apply (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (x : M) :
    (quotModuleRestrictScalarsIso I M hM).hom x = x := rfl

@[simp] theorem quotModuleRestrictScalarsIso_inv_apply (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (x : M) :
    (quotModuleRestrictScalarsIso I M hM).inv x = x := rfl

/-- Morphisms between `R`-modules annihilated by `I` identify additively with morphisms between
their descents to `R ⧸ I`. -/
def quotModuleHomEquiv {M N : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    (M ⟶ N) ≃+ (quotModule I M hM ⟶ quotModule I N hN) where
  toFun f := ModuleCat.ofHom (X := quotModule I M hM) (Y := quotModule I N hN)
    { toFun := f
      map_add' := f.hom.map_add
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact (congrArg f (quotModule_mk_smul I M hM r x)).trans
          ((f.hom.map_smul r x).trans (quotModule_mk_smul I N hN r (f x)).symm) }
  invFun g := ModuleCat.ofHom (X := M) (Y := N)
    { toFun := g
      map_add' := g.hom.map_add
      map_smul' := fun r x ↦
        (congrArg g (quotModule_mk_smul I M hM r x).symm).trans
          ((g.hom.map_smul (Ideal.Quotient.mk I r) x).trans
            (quotModule_mk_smul I N hN r (g x))) }
  left_inv _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_add' _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

@[simp] theorem quotModuleHomEquiv_apply {M N : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R))
    (f : M ⟶ N) (x : quotModule I M hM) : quotModuleHomEquiv I hM hN f x = f x := rfl

@[simp] theorem quotModuleHomEquiv_symm_apply {M N : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R))
    (g : quotModule I M hM ⟶ quotModule I N hN) (x : M) :
    (quotModuleHomEquiv I hM hN).symm g x = g x := rfl

@[simp] theorem quotModuleHomEquiv_id {M : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) :
    quotModuleHomEquiv I hM hM (𝟙 M) = 𝟙 (quotModule I M hM) := rfl

theorem quotModuleHomEquiv_comp {M N P : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R))
    (hP : Module.IsTorsionBySet R P (I : Set R)) (f : M ⟶ N) (g : N ⟶ P) :
    quotModuleHomEquiv I hM hP (f ≫ g) =
      quotModuleHomEquiv I hM hN f ≫ quotModuleHomEquiv I hN hP g := rfl

@[simp] theorem quotModuleHomEquiv_symm_id {M : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) :
    (quotModuleHomEquiv I hM hM).symm (𝟙 (quotModule I M hM)) = 𝟙 M := rfl

@[simp] theorem quotModuleHomEquiv_symm_comp {M N P : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R))
    (hP : Module.IsTorsionBySet R P (I : Set R))
    (f : quotModule I M hM ⟶ quotModule I N hN) (g : quotModule I N hN ⟶ quotModule I P hP) :
    (quotModuleHomEquiv I hM hP).symm (f ≫ g) =
      (quotModuleHomEquiv I hM hN).symm f ≫ (quotModuleHomEquiv I hN hP).symm g := rfl

/-- A descended quotient module `quotModule I M hM` is indecomposable if and only if `M` is
indecomposable. -/
theorem indecomposable_quotModule_iff (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) :
    Indecomposable (quotModule I M hM) ↔ Indecomposable M := by
  rw [indecomposable_iff_idempotent_eq_zero_or_id, indecomposable_iff_idempotent_eq_zero_or_id]
  have hzero : IsZero (quotModule I M hM) ↔ IsZero M := by
    rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]; rfl
  refine and_congr hzero.not ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have he' : quotModuleHomEquiv I hM hM e ≫ quotModuleHomEquiv I hM hM e =
        quotModuleHomEquiv I hM hM e := by rw [← quotModuleHomEquiv_comp, he]
    rcases h _ he' with h0 | h1
    · exact Or.inl ((quotModuleHomEquiv I hM hM).injective (by simpa using h0))
    · exact Or.inr ((quotModuleHomEquiv I hM hM).injective (by simpa using h1))
  · have he' : (quotModuleHomEquiv I hM hM).symm e ≫ (quotModuleHomEquiv I hM hM).symm e =
        (quotModuleHomEquiv I hM hM).symm e := by rw [← quotModuleHomEquiv_symm_comp, he]
    rcases h _ he' with h0 | h1
    · exact Or.inl ((quotModuleHomEquiv I hM hM).symm.injective (by simpa using h0))
    · exact Or.inr ((quotModuleHomEquiv I hM hM).symm.injective (by simpa using h1))

/-- Descend a short complex of `R`-modules annihilated by `I` to `ModuleCat (R ⧸ I)`. -/
def quotModuleShortComplex (S : ShortComplex (ModuleCat.{t} R))
    (h₁ : Module.IsTorsionBySet R S.X₁ (I : Set R))
    (h₂ : Module.IsTorsionBySet R S.X₂ (I : Set R))
    (h₃ : Module.IsTorsionBySet R S.X₃ (I : Set R)) : ShortComplex (ModuleCat.{t} (R ⧸ I)) :=
  ShortComplex.mk (quotModuleHomEquiv I h₁ h₂ S.f) (quotModuleHomEquiv I h₂ h₃ S.g) (by
    rw [← quotModuleHomEquiv_comp, S.zero, map_zero])

@[simp] theorem quotModuleShortComplex_f (S : ShortComplex (ModuleCat.{t} R))
    (h₁ : Module.IsTorsionBySet R S.X₁ (I : Set R))
    (h₂ : Module.IsTorsionBySet R S.X₂ (I : Set R))
    (h₃ : Module.IsTorsionBySet R S.X₃ (I : Set R)) :
    (quotModuleShortComplex I S h₁ h₂ h₃).f = quotModuleHomEquiv I h₁ h₂ S.f := rfl

@[simp] theorem quotModuleShortComplex_g (S : ShortComplex (ModuleCat.{t} R))
    (h₁ : Module.IsTorsionBySet R S.X₁ (I : Set R))
    (h₂ : Module.IsTorsionBySet R S.X₂ (I : Set R))
    (h₃ : Module.IsTorsionBySet R S.X₃ (I : Set R)) :
    (quotModuleShortComplex I S h₁ h₂ h₃).g = quotModuleHomEquiv I h₂ h₃ S.g := rfl

/-- A descended short complex `quotModuleShortComplex I S h₁ h₂ h₃` is short exact if and only if
`S` is short exact. -/
theorem shortExact_quotModule_iff (S : ShortComplex (ModuleCat.{t} R))
    (h₁ : Module.IsTorsionBySet R S.X₁ (I : Set R))
    (h₂ : Module.IsTorsionBySet R S.X₂ (I : Set R))
    (h₃ : Module.IsTorsionBySet R S.X₃ (I : Set R)) :
    (quotModuleShortComplex I S h₁ h₂ h₃).ShortExact ↔ S.ShortExact := by
  have hmono : Mono (quotModuleHomEquiv I h₁ h₂ S.f) ↔ Mono S.f := by
    rw [ModuleCat.mono_iff_injective, ModuleCat.mono_iff_injective]; rfl
  have hepi : Epi (quotModuleHomEquiv I h₂ h₃ S.g) ↔ Epi S.g := by
    rw [ModuleCat.epi_iff_surjective, ModuleCat.epi_iff_surjective]; rfl
  have hexact : (quotModuleShortComplex I S h₁ h₂ h₃).Exact ↔ S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]; rfl
  exact ⟨fun h ↦ ShortComplex.ShortExact.mk' (hexact.mp h.exact) (hmono.mp h.mono_f)
      (hepi.mp h.epi_g),
    fun h ↦ ShortComplex.ShortExact.mk' (hexact.mpr h.exact) (hmono.mpr h.mono_f)
      (hepi.mpr h.epi_g)⟩

omit [I.IsTwoSided] in
/-- A binary biproduct `M ⊞ N` is annihilated by `I` if and only if both `M` and `N` are. -/
theorem isTorsionBySet_biprod_iff (M N : ModuleCat.{t} R) :
    Module.IsTorsionBySet R (M ⊞ N : ModuleCat.{t} R) (I : Set R) ↔
      Module.IsTorsionBySet R M (I : Set R) ∧ Module.IsTorsionBySet R N (I : Set R) := by
  constructor
  · intro h
    refine ⟨fun x r ↦ ?_, fun x r ↦ ?_⟩
    · have hx : (r : R) • (biprod.inl : M ⟶ M ⊞ N) x = 0 := h (a := r)
      exact (ModuleCat.mono_iff_injective (biprod.inl : M ⟶ M ⊞ N)).mp inferInstance
        (by rw [map_smul, hx, map_zero])
    · have hx : (r : R) • (biprod.inr : N ⟶ M ⊞ N) x = 0 := h (a := r)
      exact (ModuleCat.mono_iff_injective (biprod.inr : N ⟶ M ⊞ N)).mp inferInstance
        (by rw [map_smul, hx, map_zero])
  · rintro ⟨hM, hN⟩ x r
    have htot : (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) x) +
        (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) x) = x :=
      ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) x
    have h1 : (r : R) • (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) x) = 0 := by
      rw [← map_smul, hM (a := r), map_zero]
    have h2 : (r : R) • (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) x) = 0 := by
      rw [← map_smul, hN (a := r), map_zero]
    rw [← htot, smul_add, h1, h2, add_zero]

omit [I.IsTwoSided] in
/-- Binary biproducts preserve annihilation by `I`. -/
theorem isTorsionBySet_biprod {M N : ModuleCat.{t} R}
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    Module.IsTorsionBySet R (M ⊞ N : ModuleCat.{t} R) (I : Set R) :=
  (isTorsionBySet_biprod_iff I M N).mpr ⟨hM, hN⟩

/-- Quotient descent commutes with binary biproducts. -/
noncomputable def quotModuleBiprodIso (M N : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    quotModule I (M ⊞ N) (isTorsionBySet_biprod I hM hN) ≅
      quotModule I M hM ⊞ quotModule I N hN where
  hom := biprod.lift (quotModuleHomEquiv I (isTorsionBySet_biprod I hM hN) hM biprod.fst)
    (quotModuleHomEquiv I (isTorsionBySet_biprod I hM hN) hN biprod.snd)
  inv := biprod.desc (quotModuleHomEquiv I hM (isTorsionBySet_biprod I hM hN) biprod.inl)
    (quotModuleHomEquiv I hN (isTorsionBySet_biprod I hM hN) biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← quotModuleHomEquiv_comp, ← quotModuleHomEquiv_comp, ← map_add,
      biprod.total, quotModuleHomEquiv_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc,
        biprod.inr_desc_assoc, ← quotModuleHomEquiv_comp, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, quotModuleHomEquiv_id, map_zero, Category.id_comp]

@[reassoc (attr := simp)] theorem quotModuleBiprodIso_hom_fst (M N : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    (quotModuleBiprodIso I M N hM hN).hom ≫ biprod.fst =
      quotModuleHomEquiv I (isTorsionBySet_biprod I hM hN) hM biprod.fst := biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem quotModuleBiprodIso_hom_snd (M N : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    (quotModuleBiprodIso I M N hM hN).hom ≫ biprod.snd =
      quotModuleHomEquiv I (isTorsionBySet_biprod I hM hN) hN biprod.snd := biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem inl_comp_quotModuleBiprodIso_inv (M N : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    biprod.inl ≫ (quotModuleBiprodIso I M N hM hN).inv =
      quotModuleHomEquiv I hM (isTorsionBySet_biprod I hM hN) biprod.inl := biprod.inl_desc _ _

@[reassoc (attr := simp)] theorem inr_comp_quotModuleBiprodIso_inv (M N : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) (hN : Module.IsTorsionBySet R N (I : Set R)) :
    biprod.inr ≫ (quotModuleBiprodIso I M N hM hN).inv =
      quotModuleHomEquiv I hN (isTorsionBySet_biprod I hM hN) biprod.inr := biprod.inr_desc _ _

end QuotModule

section QuotModuleAlgebra

variable {k : Type w} {R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable (I : Ideal R) [I.IsTwoSided]

/-- Over a commutative base ring `k`, the identity map identifies `quotModule I M hM` with `M`
`k`-linearly. -/
def quotModuleLinearEquiv (M : ModuleCat.{t} R) (hM : Module.IsTorsionBySet R M (I : Set R)) :
    quotModule I M hM ≃ₗ[k] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := quotModule_mk_smul I M hM (algebraMap k R r) x

end QuotModuleAlgebra

section QuotModuleField

variable {k : Type w} {R : Type u} [Field k] [Ring R] [Algebra k R]
variable (I : Ideal R) [I.IsTwoSided]

/-- Descending a finite-dimensional module to `R ⧸ I` preserves finite-dimensionality over `k`. -/
instance finiteDimensional_quotModule (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) [FiniteDimensional k M] :
    FiniteDimensional k (quotModule I M hM) :=
  (quotModuleLinearEquiv (k := k) I M hM).symm.finiteDimensional

/-- `quotModule I M hM` is finite-dimensional over `k` if and only if `M` is. -/
theorem finiteDimensional_quotModule_iff (M : ModuleCat.{t} R)
    (hM : Module.IsTorsionBySet R M (I : Set R)) :
    FiniteDimensional k (quotModule I M hM) ↔ FiniteDimensional k M :=
  ⟨fun _ ↦ (quotModuleLinearEquiv (k := k) I M hM).finiteDimensional,
    fun _ ↦ finiteDimensional_quotModule I M hM⟩

/-- Descending a module to `R ⧸ I` preserves its `k`-dimension. -/
theorem finrank_quotModule (M : ModuleCat.{t} R) (hM : Module.IsTorsionBySet R M (I : Set R)) :
    Module.finrank k (quotModule I M hM) = Module.finrank k M :=
  (quotModuleLinearEquiv (k := k) I M hM).finrank_eq

end QuotModuleField

section TwoSidedSpan

/-- A module `N` over a ring `R` is annihilated by the two-sided ideal generated by `S` if and
only if every element `r ∈ S` annihilates `N`. -/
theorem isTorsionBySet_twoSidedIdeal_span_iff {R : Type*} [Ring R] (S : Set R)
    (N : Type*) [AddCommGroup N] [Module R N] :
    Module.IsTorsionBySet R N ((TwoSidedIdeal.span S).asIdeal : Set R) ↔
      ∀ r ∈ S, ∀ x : N, r • x = 0 := by
  let K : TwoSidedIdeal R := TwoSidedIdeal.ker (Module.toAddMonoidEnd R N)
  have hK (r : R) : r ∈ K ↔ ∀ x : N, r • x = 0 := by
    rw [TwoSidedIdeal.mem_ker, DFunLike.ext_iff]; rfl
  constructor
  · intro h r hr x; exact h (a := ⟨r, TwoSidedIdeal.subset_span hr⟩)
  · intro h x r
    have hle : TwoSidedIdeal.span S ≤ K := TwoSidedIdeal.span_le.2 fun s hs ↦ (hK s).2 (h s hs)
    exact (hK r.1).1 (hle r.2) x

end TwoSidedSpan

section ArrowIdealSq

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

private lemma path_length_ge_two_decomp {a d : Q} (p : _root_.Quiver.Path a d)
    (hp : 2 ≤ p.length) :
    ∃ (b c : Q) (r : _root_.Quiver.Path a b) (f : b ⟶ c) (g : c ⟶ d),
      p = r.comp (f.toPath.comp g.toPath) := by
  cases p with
  | nil => simp at hp
  | @cons c d' q g =>
    cases q with
    | nil => simp at hp
    | @cons b c' r f => exact ⟨b, c, r, f, g, by simp⟩

variable [Finite Q]

/-- A quiver representation `M` yields an `asModule` annihilated by `arrowIdeal k Q ^ 2` if and
only if every length-two path acts as zero on `M`. -/
theorem isTorsionBySet_arrowIdeal_sq_asModule_iff [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) :
    Module.IsTorsionBySet (pathAlgebra k Q) (QuiverRep.asModule k Q M)
        ((arrowIdeal k Q ^ 2 : Ideal (pathAlgebra k Q)) : Set (pathAlgebra k Q)) ↔
      ∀ (a b c : Q) (f : a ⟶ b) (g : b ⟶ c),
        (M.map g.toPath).hom.comp (M.map f.toPath).hom = 0 := by
  constructor
  · intro h a b c f g
    ext z
    let z' : QuiverRep.vertexSpace k Q M a := z
    have hmem : (ofPath ⟨a, c, f.toPath.comp g.toPath⟩ : pathAlgebra k Q) ∈ arrowIdeal k Q ^ 2 :=
      ofPath_mem_arrowIdeal_pow_iff.2 (by simp [_root_.Quiver.Path.length_toPath])
    have hsmul : (ofPath ⟨a, c, f.toPath.comp g.toPath⟩ : pathAlgebra k Q) •
        QuiverRep.ofVertex k Q M a z' = 0 := h (a := ⟨_, hmem⟩)
    rw [QuiverRep.ofPath_smul_ofVertex] at hsmul
    have hz : QuiverRep.mapₗ k Q M (f.toPath.comp g.toPath) z' = 0 :=
      QuiverRep.ofVertex_injective k Q M c (hsmul.trans (map_zero _).symm)
    rw [QuiverRep.mapₗ_comp] at hz
    change (M.map g.toPath).hom ((M.map f.toPath).hom z) = 0 at hz
    simpa using hz
  · rintro h x ⟨r, hr⟩
    suffices h0 : ∀ s ∈ pathSpan k Q 2, (s : pathAlgebra k Q) • x = 0 from
      h0 r (mem_arrowIdeal_pow.1 hr)
    intro s hs
    rw [pathSpan_eq_span_image_basis] at hs
    induction hs using Submodule.span_induction with
    | zero => exact zero_smul _ _
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_assoc, ha, smul_zero]
    | mem u hu =>
      obtain ⟨⟨a, d, p⟩, hp, rfl⟩ := hu
      rw [coe_pathAlgebraBasis]
      obtain ⟨b, c, q, f, g, rfl⟩ := path_length_ge_two_decomp p hp
      rw [QuiverRep.ofPath_smul]
      have hmap : QuiverRep.mapₗ k Q M (q.comp (f.toPath.comp g.toPath)) = 0 := by
        rw [QuiverRep.mapₗ_comp, QuiverRep.mapₗ_comp]
        have hgf : (QuiverRep.mapₗ k Q M g.toPath).comp (QuiverRep.mapₗ k Q M f.toPath) = 0 :=
          h b c d f g
        rw [hgf, LinearMap.zero_comp]
      rw [hmap, LinearMap.zero_apply, map_zero]

/-- A quiver representation `M` yields an `asModuleShrink` annihilated by `arrowIdeal k Q ^ 2` if
and only if every length-two path acts as zero on `M`. -/
theorem isTorsionBySet_arrowIdeal_sq_asModuleShrink_iff [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) :
    Module.IsTorsionBySet (pathAlgebra k Q) (QuiverRep.asModuleShrink k Q M)
        ((arrowIdeal k Q ^ 2 : Ideal (pathAlgebra k Q)) : Set (pathAlgebra k Q)) ↔
      ∀ (a b c : Q) (f : a ⟶ b) (g : b ⟶ c),
        (M.map g.toPath).hom.comp (M.map f.toPath).hom = 0 := by
  rw [← isTorsionBySet_arrowIdeal_sq_asModule_iff M]
  let e := QuiverRep.asModuleShrinkEquiv k Q M
  refine ⟨fun h x r ↦ ?_, fun h x r ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x; rw [← e.map_smul, h (a := r), map_zero]
  · exact e.injective (by rw [e.map_smul, h (a := r), map_zero])

/-- `(quiverRepEquivalence k Q).functor.obj M` is annihilated by `arrowIdeal k Q ^ 2` if and only
if every length-two path acts as zero on `M`. -/
theorem isTorsionBySet_arrowIdeal_sq_quiverRepEquivalence_iff (M : QuiverRep.{u, v, w, t} k Q) :
    Module.IsTorsionBySet (pathAlgebra k Q) ((quiverRepEquivalence k Q).functor.obj M)
        ((arrowIdeal k Q ^ 2 : Ideal (pathAlgebra k Q)) : Set (pathAlgebra k Q)) ↔
      ∀ (a b c : Q) (f : a ⟶ b) (g : b ⟶ c),
        (M.map g.toPath).hom.comp (M.map f.toPath).hom = 0 := by
  classical
  rw [← isTorsionBySet_arrowIdeal_sq_asModuleShrink_iff M]
  let e := (quiverRepEquivalenceFunctorObjShrinkIso k Q M).toLinearEquiv
  refine ⟨fun h x r ↦ ?_, fun h x r ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x; rw [← e.map_smul, h (a := r), map_zero]
  · exact e.injective (by rw [e.map_smul, h (a := r), map_zero])

end ArrowIdealSq

/-! ### 4. Auslander–Reiten Translate Hom Vanishing Criterion -/

open scoped ModuleCat.Algebra

/-- For a finite-dimensional module `M`, an arbitrary module `N` over a finite-dimensional
`k`-algebra `Λ`, and any finite minimal projective presentation `P` of `M`, `Hom_Λ(N, τ M) = 0`
if and only if `P.p.lcomp k N : Hom_Λ(P.P₀, N) →ₗ[k] Hom_Λ(P.P₁, N)` is surjective. -/
theorem subsingleton_hom_arTranslate_iff_surjective_lcomp {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] [FiniteDimensional k Λ] {M N : ModuleCat.{u} Λ}
    [FiniteDimensional k M]
    (P : TauCeti.FiniteProjectivePresentation M)
    (hP : TauCeti.IsMinimalProjectivePresentation P.p P.π) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    Subsingleton (N ⟶ arTranslate k M) ↔ Function.Surjective (P.p.lcomp k N) := by
  dsimp only
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨eT⟩ := nonempty_iso_arTranslate k M P hP
  have h1 : Subsingleton (N ⟶ arTranslate k M) ↔
      Subsingleton (N ⟶ ModuleCat.of Λ (AuslanderReitenTranslate k P.p)) :=
    ⟨fun _ ↦ ⟨fun f g ↦ by
        simpa [Category.assoc] using (Subsingleton.elim (f ≫ eT.inv) (g ≫ eT.inv)) =≫ eT.hom⟩,
      fun _ ↦ ⟨fun f g ↦ by
        simpa [Category.assoc] using (Subsingleton.elim (f ≫ eT.hom) (g ≫ eT.hom)) =≫ eT.inv⟩⟩
  have h2 : Subsingleton (N ⟶ ModuleCat.of Λ (AuslanderReitenTranslate k P.p)) ↔
      Subsingleton (Module.Dual k ((P.P₁ →ₗ[Λ] N) ⧸ LinearMap.range (P.p.lcomp k N))) := by
    let eHom := (ModuleCat.homEquiv (M := N)
      (N := ModuleCat.of Λ (AuslanderReitenTranslate k P.p))).trans
      (LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := N) P.p).toEquiv.symm
    exact eHom.subsingleton_congr
  rw [h1, h2, Module.subsingleton_dual_iff k]
  constructor
  · intro _ g
    have hg : (Submodule.Quotient.mk g :
        (P.P₁ →ₗ[Λ] N) ⧸ LinearMap.range (P.p.lcomp k N)) = 0 := Subsingleton.elim _ 0
    exact LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hg)
  · intro hsurj
    refine ⟨fun a b ↦ ?_⟩
    suffices hzero : ∀ c : (P.P₁ →ₗ[Λ] N) ⧸ LinearMap.range (P.p.lcomp k N), c = 0 by
      rw [hzero a, hzero b]
    intro c
    induction c using Submodule.Quotient.induction_on with | _ g =>
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hsurj g)

end ModuleCat
