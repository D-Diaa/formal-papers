module

public import PaperLib.Algebra.Coalgebra.MatrixDividedPower
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic

/-!
# Bridge Between Scalar Roots of Unity, `SL₂` Borel Points, Center, and Matrix Coalgebra Duals

This module establishes the explicit bridge connecting the roots-of-unity group scheme $\mu_n$,
the center of $\mathrm{SL}_n$, the upper-triangular Borel subgroup $\mathrm{SL}_2\text{-Borel}$
and its Hopf-algebra functor of points, and the scalar trace functionals in the convolution dual of
the matrix coalgebra $M_n^c(R)$:

1. **Borel diagonal embedding and exact center restriction**: defines
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarSL2Borel` sending $\zeta \in \mu_2(A)$
   to the diagonal Borel matrix `TauCeti.SL2Borel.mk ζ 0`, establishes its `@[simp]`, injectivity,
   centrality, and ring-homomorphism functoriality API, lifts it to
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarBorelPoints`, and proves
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityCenter_borelRestriction_exact`, showing that
   every universally central point of $\mathrm{SL}_2$ vanishes on the lower-left coordinate and
   lifts uniquely through the Borel coordinate Hopf algebra into the range of
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarBorelPoints`.
2. **Base-change and functoriality API**: proves
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarPoints_baseChange_simp` together with
   naturality and functoriality for `TauCeti.SpecialLinear.rootsOfUnityScalarSL`,
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarBorelPoints`,
   `TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom`, and
   `TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv`.
3. **Scalar matrix coalgebra functionals**: defines
   `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityMatrixConvDual` mapping
   $\zeta \in \mu_n(R)$ to the central convolution-dual trace functional $A \mapsto \zeta \cdot
   \mathrm{tr}(A)$ on $M_n^c(R)$, identifies its image under
   `Coalgebra.MatrixCoalgebra.convDualAlgEquiv` with `TauCeti.SpecialLinear.rootsOfUnityScalarSL`,
   proves centrality, torsion, positive-rank injectivity, and entrywise agreement with
   `TauCeti.SpecialLinear.rootsOfUnityScalarPoints`.
4. **Explicit non-vacuity examples**: unnamed `example` blocks verify order-$2$ witnesses over
   $\mathbb{Z}$ (derived for any commutative ring with $2 \neq 0$ using $-1 \in \mu_2$) and
   order-$4$ witnesses for $\mu_4(\mathbb{Z}/5\mathbb{Z})$ using $2 \in
   (\mathbb{Z}/5\mathbb{Z})^\times$.

All declarations are proved using standard Lean axioms.

## Main definitions

- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarSL2Borel`: embedding $\mu_2(A) \to
  \mathrm{SL}_2\text{-Borel}(A)$.
- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarBorelPoints`: lift of the scalar
  embedding to Hopf-algebra points of the Borel subgroup scheme of $\mathrm{SL}_2$.
- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityMatrixConvDual`: scalar trace functionals
  from $\mu_n(R)$ into the convolution dual of $M_n^c(R)$.

## Main results

- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityCenter_borelRestriction_exact`: exactness of
  the restriction of the universal center of $\mathrm{SL}_2$ to the Borel subgroup.
- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarPoints_baseChange_simp`,
  `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarBorelPoints_baseChange_simp`,
  `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarCenterHom_baseChange_simp`,
  `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityScalarCenterMulEquiv_baseChange_simp`:
  base-change naturality API (`@[simp↓]` / `@[scoped simp↓]`).
- `PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityMatrixConvDual_mem_center` and
`PaperLib.Algebra.SLHopfBicrossedInterop.rootsOfUnityMatrixConvDual_convDualAlgEquiv_pointsMulEquiv`
  give centrality and functor-of-points compatibility for scalar matrix coalgebra functionals.

## References

- William C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag, New York, 1979
  (DOI: `10.1007/978-1-4612-6217-6`).
- James S. Milne, *Algebraic Groups*, Cambridge University Press, 2017
  (DOI: `10.1017/9781316711736`).
- Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, American Mathematical Society, 1993 (DOI: `10.1090/cbms/082`).
- Christian Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New
  York, 1995 (DOI: `10.1007/978-1-4612-0783-2`).
-/

public section

open CategoryTheory WithConv

open scoped MatrixGroups

namespace PaperLib.Algebra.SLHopfBicrossedInterop

universe u v w z

/-! ### 1. Transport of `rootsOfUnityScalarSL` into `SL2Borel` and Borel Center Restriction -/

private theorem rootsOfUnity_two_inv_coe {A : Type v} [CommRing A] (ζ : rootsOfUnity 2 A) :
    (((ζ : Aˣ)⁻¹ : Aˣ) : A) = ((ζ : Aˣ) : A) := by
  have hsq : (ζ : Aˣ) * (ζ : Aˣ) = 1 := by
    simpa [sq] using (mem_rootsOfUnity 2 (ζ : Aˣ)).mp ζ.2
  exact congrArg Units.val (inv_eq_of_mul_eq_one_left hsq)

/-- The canonical monoid homomorphism embedding $\mu_2(A)$ into `TauCeti.SL2Borel A` as scalar
diagonal determinant-one upper-triangular matrices `SL2Borel.mk ζ 0`. -/
def rootsOfUnityScalarSL2Borel (A : Type v) [CommRing A] :
    rootsOfUnity 2 A →* TauCeti.SL2Borel A where
  toFun ζ := TauCeti.SL2Borel.mk (ζ : Aˣ) 0
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' ζ ξ := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rootsOfUnity_two_inv_coe, mul_comm]

/-- Definitional characterization of `rootsOfUnityScalarSL2Borel` as a function. -/
theorem rootsOfUnityScalarSL2Borel_def (A : Type v) [CommRing A] :
    ⇑(rootsOfUnityScalarSL2Borel A) =
      fun ζ : rootsOfUnity 2 A ↦ TauCeti.SL2Borel.mk (ζ : Aˣ) 0 := by
  ext ζ
  rw [rootsOfUnityScalarSL2Borel]
  rfl

/-- Pointwise formula expressing `rootsOfUnityScalarSL2Borel A ζ` via `TauCeti.SL2Borel.mk`. -/
theorem rootsOfUnityScalarSL2Borel_eq_mk (A : Type v) [CommRing A] (ζ : rootsOfUnity 2 A) :
    rootsOfUnityScalarSL2Borel A ζ = TauCeti.SL2Borel.mk (ζ : Aˣ) 0 := by
  rw [rootsOfUnityScalarSL2Borel]
  rfl

/-- Coercing `rootsOfUnityScalarSL2Borel A ζ` to `SL(2, A)` yields
`TauCeti.SpecialLinear.rootsOfUnityScalarSL 2 ζ`. -/
@[simp]
theorem rootsOfUnityScalarSL2Borel_coe (A : Type v) [CommRing A] (ζ : rootsOfUnity 2 A) :
    ((rootsOfUnityScalarSL2Borel A ζ : TauCeti.SL2Borel A) :
        Matrix.SpecialLinearGroup (Fin 2) A) =
      TauCeti.SpecialLinear.rootsOfUnityScalarSL 2 ζ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rootsOfUnityScalarSL2Borel_eq_mk, rootsOfUnity_two_inv_coe, Matrix.scalar_apply]

/-- The diagonal unit parameter of `rootsOfUnityScalarSL2Borel A ζ` is `(ζ : Aˣ)`. -/
@[simp]
theorem rootsOfUnityScalarSL2Borel_diag (A : Type v) [CommRing A] (ζ : rootsOfUnity 2 A) :
    TauCeti.SL2Borel.diag (rootsOfUnityScalarSL2Borel A ζ) = (ζ : Aˣ) := by
  rw [rootsOfUnityScalarSL2Borel_eq_mk, TauCeti.SL2Borel.diag_mk]

/-- The upper-right entry of `rootsOfUnityScalarSL2Borel A ζ` is zero. -/
@[simp]
theorem rootsOfUnityScalarSL2Borel_upperRight (A : Type v) [CommRing A]
    (ζ : rootsOfUnity 2 A) :
    TauCeti.SL2Borel.upperRight (rootsOfUnityScalarSL2Borel A ζ) = 0 := by
  rw [rootsOfUnityScalarSL2Borel_eq_mk, TauCeti.SL2Borel.upperRight_mk]

/-- The scalar roots-of-unity embedding into `TauCeti.SL2Borel A` is injective. -/
theorem rootsOfUnityScalarSL2Borel_injective (A : Type v) [CommRing A] :
    Function.Injective (rootsOfUnityScalarSL2Borel A) := by
  intro ζ ξ h
  apply Subtype.ext
  simpa only [rootsOfUnityScalarSL2Borel_diag] using congrArg TauCeti.SL2Borel.diag h

/-- Every scalar root-of-unity matrix commutes with every element of `TauCeti.SL2Borel A`. -/
theorem rootsOfUnityScalarSL2Borel_commute (A : Type v) [CommRing A]
    (ζ : rootsOfUnity 2 A) (b : TauCeti.SL2Borel A) :
    Commute (rootsOfUnityScalarSL2Borel A ζ) b := by
  rw [commute_iff_eq]
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    rootsOfUnityScalarSL2Borel_coe, TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL]
  exact (Matrix.scalar_commute ((ζ : Aˣ) : A) (fun r ↦ Commute.all _ r) b.1.1).eq

/-- Every image of `rootsOfUnityScalarSL2Borel A` lies in the center of `TauCeti.SL2Borel A`. -/
theorem rootsOfUnityScalarSL2Borel_mem_center (A : Type v) [CommRing A]
    (ζ : rootsOfUnity 2 A) :
    rootsOfUnityScalarSL2Borel A ζ ∈ Subgroup.center (TauCeti.SL2Borel A) :=
  Subgroup.mem_center_iff.mpr fun b ↦ (rootsOfUnityScalarSL2Borel_commute A ζ b).symm.eq

/-- Entrywise mapping along a ring homomorphism commutes with `rootsOfUnityScalarSL2Borel`. -/
@[simp]
theorem rootsOfUnityScalarSL2Borel_map {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (φ : A →+* B) (ζ : rootsOfUnity 2 A) :
    TauCeti.SL2Borel.map φ (rootsOfUnityScalarSL2Borel A ζ) =
      rootsOfUnityScalarSL2Borel B (restrictRootsOfUnity φ 2 ζ) := by
  rw [rootsOfUnityScalarSL2Borel_eq_mk, TauCeti.SL2Borel.map_mk,
    rootsOfUnityScalarSL2Borel_eq_mk, map_zero]
  congr 1

/-- Functoriality of `rootsOfUnityScalarSL2Borel` with respect to the identity ring hom. -/
theorem rootsOfUnityScalarSL2Borel_map_id (A : Type v) [CommRing A] :
    (TauCeti.SL2Borel.map (RingHom.id A)).comp (rootsOfUnityScalarSL2Borel A) =
      rootsOfUnityScalarSL2Borel A := by
  ext ζ
  simp

/-- Functoriality of `rootsOfUnityScalarSL2Borel` with respect to ring-hom composition. -/
theorem rootsOfUnityScalarSL2Borel_map_comp {A : Type v} {B : Type w} {C : Type z}
    [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    (TauCeti.SL2Borel.map (ψ.comp φ)).comp (rootsOfUnityScalarSL2Borel A) =
      (TauCeti.SL2Borel.map ψ).comp
        ((TauCeti.SL2Borel.map φ).comp (rootsOfUnityScalarSL2Borel A)) := by
  ext ζ
  simp

/-- The Hopf-algebra-points lift of `rootsOfUnityScalarSL2Borel`, mapping $\mu_2(A)$-points to
points of the standard Borel subgroup scheme of $\mathrm{SL}_2$. -/
noncomputable def rootsOfUnityScalarBorelPoints
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] :
    WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A) →*
      TauCeti.HopfAlgebra.points (R := R)
        (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R A) :=
  (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm.toMonoidHom.comp <|
    (rootsOfUnityScalarSL2Borel A).comp
      (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) 2).toMonoidHom

/-- Definitional unfolding of `rootsOfUnityScalarBorelPoints`. -/
theorem rootsOfUnityScalarBorelPoints_def
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] :
    ⇑(rootsOfUnityScalarBorelPoints (R := R) (A := A)) =
      fun f ↦ (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm
        (rootsOfUnityScalarSL2Borel A
          (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) 2 f)) := by
  ext f
  rw [rootsOfUnityScalarBorelPoints]
  rfl

/-- Under `SpecialLinear.Borel.pointsMulEquiv`, `rootsOfUnityScalarBorelPoints` agrees with
`rootsOfUnityScalarSL2Borel`. -/
@[simp]
theorem rootsOfUnityScalarBorelPoints_pointsMulEquiv
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) =
      rootsOfUnityScalarSL2Borel A
        (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) 2 f) := by
  simp [rootsOfUnityScalarBorelPoints]

/-- Including `rootsOfUnityScalarBorelPoints` into `SL₂`-points via `quotientPointsHom` recovers
`TauCeti.SpecialLinear.rootsOfUnityScalarPoints 2`. -/
@[simp]
theorem rootsOfUnityScalarBorelPoints_quotientPointsHom
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    TauCeti.CommHopfAlgCat.quotientPointsHom
        (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
        (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) =
      TauCeti.SpecialLinear.rootsOfUnityScalarPoints 2 f := by
  apply (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2).injective
  rw [TauCeti.SpecialLinear.Borel.pointsMulEquiv_coe,
    rootsOfUnityScalarBorelPoints_pointsMulEquiv,
    rootsOfUnityScalarSL2Borel_coe,
    TauCeti.SpecialLinear.pointsMulEquiv_rootsOfUnityScalarPoints]

/-- `rootsOfUnityScalarBorelPoints` is injective over any commutative ring `R` and `R`-algebra
`A`. -/
theorem rootsOfUnityScalarBorelPoints_injective
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] :
    Function.Injective (rootsOfUnityScalarBorelPoints (R := R) (A := A)) := by
  intro f g h
  apply (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) 2).injective
  apply rootsOfUnityScalarSL2Borel_injective A
  have h' := congrArg (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)) h
  rw [rootsOfUnityScalarBorelPoints_pointsMulEquiv,
    rootsOfUnityScalarBorelPoints_pointsMulEquiv] at h'
  exact h'

/-- Every universally central `A`-point of `SL₂` vanishes on
`SpecialLinear.Borel.lowerLeftCoordinate R`. -/
theorem rootsOfUnityCenter_apply_lowerLeftCoordinate
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A) :
    g.1.ofConv (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0 := by
  have hg : TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g.1 ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) A) :=
    MulEquivClass.apply_mem_center _ (TauCeti.HopfAlgebra.center_le_center g.2)
  obtain ⟨r, _, hscal⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have h10 : (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g.1 :
      Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
    rw [← hscal]
    simp [Matrix.scalar_apply]
  have hcoord : TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R =
      (TauCeti.GeneralLinear.genericMatrix R 2).map
        (TauCeti.SpecialLinear.coordinateMap R 2).hom 1 0 := by
    rw [TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def,
      TauCeti.GeneralLinear.Borel.lowerLeftCoordinate_def,
      Matrix.map_apply, TauCeti.GeneralLinear.genericMatrix_apply]
  rw [hcoord, ← TauCeti.SpecialLinear.coe_pointsMulEquiv_apply, h10]

/-- Every universally central `A`-point of `SL₂` lies in the defining points subgroup of the
standard Borel subgroup. -/
theorem rootsOfUnityCenter_mem_borelDefiningPointsSubgroup
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A) :
    g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
      (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A) := by
  rw [TauCeti.SpecialLinear.Borel.mem_definingPointsSubgroup_iff, TauCeti.SL2Borel.mem_iff]
  have hcoord : TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R =
      (TauCeti.GeneralLinear.genericMatrix R 2).map
        (TauCeti.SpecialLinear.coordinateMap R 2).hom 1 0 := by
    rw [TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def,
      TauCeti.GeneralLinear.Borel.lowerLeftCoordinate_def,
      Matrix.map_apply, TauCeti.GeneralLinear.genericMatrix_apply]
  rw [TauCeti.SpecialLinear.coe_pointsMulEquiv_apply, ← hcoord]
  exact rootsOfUnityCenter_apply_lowerLeftCoordinate g

/-- Every universally central `A`-point of `SL₂` lifts uniquely to a Borel point in the range of
`rootsOfUnityScalarBorelPoints` whose `quotientPointsHom` image is `g.1`. -/
theorem rootsOfUnityCenter_existsUnique_borelLift
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A) :
    ∃! b : TauCeti.HopfAlgebra.points (R := R)
        (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R A),
      b ∈ MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A))
        (rootsOfUnityScalarBorelPoints (R := R) (A := A)) ∧
      TauCeti.CommHopfAlgCat.quotientPointsHom
        (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
        (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A) b = g.1 := by
  have hg : TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g.1 ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) A) :=
    MulEquivClass.apply_mem_center _ (TauCeti.HopfAlgebra.center_le_center g.2)
  let c : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) A) :=
    ⟨TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g.1, hg⟩
  let ζ : rootsOfUnity 2 A :=
    Matrix.SpecialLinearGroup.centerMulEquivRootsOfUnityFin 2 (by decide) A c
  let f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A) :=
    (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) 2).symm ζ
  have hlift : TauCeti.CommHopfAlgCat.quotientPointsHom
      (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
      (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)
      (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) = g.1 := by
    rw [rootsOfUnityScalarBorelPoints_quotientPointsHom]
    apply (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) 2).injective
    apply Subtype.ext
    rw [TauCeti.SpecialLinear.coe_pointsMulEquiv_rootsOfUnityScalarPoints]
    simp only [f, MulEquiv.apply_symm_apply, ζ]
    rw [← Matrix.SpecialLinearGroup.coe_centerMulEquivRootsOfUnityFin_symm_apply 2 (by decide) A
      (Matrix.SpecialLinearGroup.centerMulEquivRootsOfUnityFin 2 (by decide) A c)]
    simpa only [c] using congrArg
      (fun x : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) A) ↦
        ((x : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A))
      ((Matrix.SpecialLinearGroup.centerMulEquivRootsOfUnityFin 2 (by decide) A).symm_apply_apply
        c)
  refine ⟨rootsOfUnityScalarBorelPoints (R := R) (A := A) f, ⟨⟨f, rfl⟩, hlift⟩, ?_⟩
  rintro b' ⟨_, hb'⟩
  apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
    (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)
  exact hb'.trans hlift.symm

private theorem rootsOfUnityScalarPoints_isCentralPoint_poly
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.HopfAlgebra.IsCentralPoint
      (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f) := by
  rw [TauCeti.HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ g
  apply (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := B) n).injective
  rw [map_mul, map_mul, TauCeti.SpecialLinear.mapValue_rootsOfUnityScalarPoints,
    TauCeti.SpecialLinear.pointsMulEquiv_rootsOfUnityScalarPoints]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL]
  exact (Matrix.scalar_commute _ (fun r ↦ Commute.all _ r)
    (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := B) n g).1).eq

/-- Pushing the range of `rootsOfUnityScalarBorelPoints` along `quotientPointsHom` equals the
universal center subgroup `HopfAlgebra.center R (SpecialLinear.coordinateHopfAlgebra R 2) A`. -/
theorem rootsOfUnityCenter_borelPoints_map_eq_center
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] :
    (MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A))
        (rootsOfUnityScalarBorelPoints (R := R) (A := A))).map
        (TauCeti.CommHopfAlgCat.quotientPointsHom
          (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
          (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)).hom =
      TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A := by
  ext x
  constructor
  · rintro ⟨b, ⟨f, rfl⟩, rfl⟩
    rw [TauCeti.HopfAlgebra.mem_center]
    change TauCeti.HopfAlgebra.IsCentralPoint
      (TauCeti.CommHopfAlgCat.quotientPointsHom
        (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
        (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f))
    rw [rootsOfUnityScalarBorelPoints_quotientPointsHom]
    exact rootsOfUnityScalarPoints_isCentralPoint_poly 2 f
  · intro hx
    obtain ⟨b, ⟨hb, hbq⟩, _⟩ := rootsOfUnityCenter_existsUnique_borelLift ⟨x, hx⟩
    exact ⟨b, hb, hbq⟩

/-- **Exact Borel restriction of the center of `SL₂`**:
1. Every universally central point `g` of `SL₂` vanishes on
   `SpecialLinear.Borel.lowerLeftCoordinate R`, hence lies in the Borel defining points subgroup,
   and lifts uniquely to a Borel point `b` in the range of `rootsOfUnityScalarBorelPoints` whose
   `quotientPointsHom` image is `g.1`.
2. Equivalently, `rootsOfUnityScalarBorelPoints` is injective and its image under
   `quotientPointsHom` equals the range of `rootsOfUnityScalarCenterHom 2 A`, which is the entire
   universal center `HopfAlgebra.center R (SpecialLinear.coordinateHopfAlgebra R 2) A`. -/
theorem rootsOfUnityCenter_borelRestriction_exact
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [_root_.Algebra R A] :
    (∀ g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A,
      g.1.ofConv (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0 ∧
      g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
        (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A) ∧
      ∃! b : TauCeti.HopfAlgebra.points (R := R)
          (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R A),
        b ∈ MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A))
          (rootsOfUnityScalarBorelPoints (R := R) (A := A)) ∧
        TauCeti.CommHopfAlgCat.quotientPointsHom
          (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
          (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A) b = g.1) ∧
    Function.Injective (rootsOfUnityScalarBorelPoints (R := R) (A := A)) ∧
    Set.image
        (TauCeti.CommHopfAlgCat.quotientPointsHom
          (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
          (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A))
        (Set.range (rootsOfUnityScalarBorelPoints (R := R) (A := A))) =
      Set.range (fun f ↦ (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom 2 A f).1) ∧
    Set.range (fun f ↦ (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom 2 A f).1) =
      (TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) A :
        Set (TauCeti.HopfAlgebra.points (R := R)
          (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R 2) (CommAlgCat.of R A))) := by
  refine ⟨fun g ↦ ⟨rootsOfUnityCenter_apply_lowerLeftCoordinate g,
    rootsOfUnityCenter_mem_borelDefiningPointsSubgroup g,
    rootsOfUnityCenter_existsUnique_borelLift g⟩,
    rootsOfUnityScalarBorelPoints_injective, ?_, ?_⟩
  · ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨b, ⟨f, rfl⟩, rfl⟩
      refine ⟨f, ?_⟩
      rw [TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
        rootsOfUnityScalarBorelPoints_quotientPointsHom]
    · rintro ⟨f, rfl⟩
      refine ⟨rootsOfUnityScalarBorelPoints (R := R) (A := A) f, ⟨f, rfl⟩, ?_⟩
      rw [rootsOfUnityScalarBorelPoints_quotientPointsHom,
        TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply]
  · ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom 2 A f).2
    · intro hx
      obtain ⟨f, hf⟩ := (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom_bijective
        (S := R) 2 (by decide) A).2 ⟨x, hx⟩
      exact ⟨f, congrArg Subtype.val hf⟩

/-! ### 2. Central Subgroup Functoriality and Base Change `@[simp]` API -/

/-- Base-change compatibility of `TauCeti.SpecialLinear.rootsOfUnityScalarPoints` with
`AlgHom.mapValue`. -/
@[scoped simp↓]
theorem rootsOfUnityScalarPoints_baseChange_simp
    {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [CommRing A] [CommRing B] [_root_.Algebra R A] [_root_.Algebra R B]
    (φ : A →ₐ[R] B) (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
        (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f) =
      TauCeti.SpecialLinear.rootsOfUnityScalarPoints n
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f) :=
  TauCeti.SpecialLinear.mapValue_rootsOfUnityScalarPoints n φ f

/-- Identity functoriality of `AlgHom.mapValue` on `SpecialLinear.rootsOfUnityScalarPoints`. -/
theorem rootsOfUnityScalarPoints_mapValue_id
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A] (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (AlgHom.id R A)
        (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f) =
      TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f := by
  simp

/-- Composition functoriality of `AlgHom.mapValue` on `SpecialLinear.rootsOfUnityScalarPoints`.
-/
theorem rootsOfUnityScalarPoints_mapValue_comp
    {R : Type u} [CommRing R] {A : Type v} {B : Type w} {C : Type z}
    [CommRing A] [CommRing B] [CommRing C] [_root_.Algebra R A] [_root_.Algebra R B]
      [_root_.Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (ψ.comp φ)
        (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f) =
      AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) ψ
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f)) := by
  rw [AlgHom.mapValue_comp]
  rfl

/-- Exact compatibility of `SpecialLinear.rootsOfUnityScalarPoints` base change with
`SpecialLinear.pointsMulEquiv`. -/
theorem rootsOfUnityScalarPoints_pointsMulEquiv_mapValue
    {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [CommRing A] [CommRing B] [_root_.Algebra R A] [_root_.Algebra R B]
    (φ : A →ₐ[R] B) (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := B) n
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f)) =
      Matrix.SpecialLinearGroup.map φ.toRingHom
        (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) n
          (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f)) :=
  TauCeti.SpecialLinear.pointsMulEquiv_mapValue (R := R) n φ _

/-- Entrywise ring-homomorphism functoriality for `TauCeti.SpecialLinear.rootsOfUnityScalarSL`. -/
@[scoped simp]
theorem rootsOfUnityScalarCenter_map_rootsOfUnityScalarSL
    {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (ζ : rootsOfUnity n A) :
    Matrix.SpecialLinearGroup.map φ (TauCeti.SpecialLinear.rootsOfUnityScalarSL n ζ) =
      TauCeti.SpecialLinear.rootsOfUnityScalarSL n (restrictRootsOfUnity φ n ζ) := by
  apply Subtype.ext
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, restrictRootsOfUnity_coe_apply]

/-- Identity ring-homomorphism functoriality for `TauCeti.SpecialLinear.rootsOfUnityScalarSL`. -/
theorem rootsOfUnityScalarCenter_rootsOfUnityScalarSL_map_id
    (A : Type v) [CommRing A] (n : ℕ) :
    (Matrix.SpecialLinearGroup.map (RingHom.id A)).comp
        (TauCeti.SpecialLinear.rootsOfUnityScalarSL n) =
      TauCeti.SpecialLinear.rootsOfUnityScalarSL n := by
  ext ζ i j
  simp

/-- Composition ring-homomorphism functoriality for `TauCeti.SpecialLinear.rootsOfUnityScalarSL`.
-/
theorem rootsOfUnityScalarCenter_rootsOfUnityScalarSL_map_comp
    {A : Type v} {B : Type w} {C : Type z} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (n : ℕ) :
    (Matrix.SpecialLinearGroup.map (ψ.comp φ)).comp
        (TauCeti.SpecialLinear.rootsOfUnityScalarSL n) =
      (Matrix.SpecialLinearGroup.map ψ).comp
        ((Matrix.SpecialLinearGroup.map φ).comp
          (TauCeti.SpecialLinear.rootsOfUnityScalarSL n)) := by
  ext ζ i j
  simp

/-- Base-change compatibility of `rootsOfUnityScalarBorelPoints` with `AlgHom.mapValue`. -/
@[simp↓]
theorem rootsOfUnityScalarBorelPoints_baseChange_simp
    {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [CommRing A] [CommRing B] [_root_.Algebra R A] [_root_.Algebra R B]
    (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) φ
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) =
      rootsOfUnityScalarBorelPoints (R := R) (A := B)
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod 2))) φ f) := by
  apply (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := B)).injective
  rw [AlgHom.mapValue_apply, TauCeti.SpecialLinear.Borel.pointsMulEquiv_mapValue,
    rootsOfUnityScalarBorelPoints_pointsMulEquiv,
    rootsOfUnityScalarBorelPoints_pointsMulEquiv, rootsOfUnityScalarSL2Borel_map,
    TauCeti.RootsOfUnityGroup.pointsMulEquiv_mapValue]
  rfl

/-- Identity functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarBorelPoints`. -/
theorem rootsOfUnityScalarBorelPoints_mapValue_id
    {R : Type u} [CommRing R] {A : Type v} [CommRing A] [_root_.Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (AlgHom.id R A)
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) =
      rootsOfUnityScalarBorelPoints (R := R) (A := A) f := by
  simp

/-- Composition functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarBorelPoints`. -/
theorem rootsOfUnityScalarBorelPoints_mapValue_comp
    {R : Type u} [CommRing R] {A : Type v} {B : Type w} {C : Type z}
    [CommRing A] [CommRing B] [CommRing C] [_root_.Algebra R A] [_root_.Algebra R B]
      [_root_.Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (ψ.comp φ)
        (rootsOfUnityScalarBorelPoints (R := R) (A := A) f) =
      AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) ψ
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) φ
          (rootsOfUnityScalarBorelPoints (R := R) (A := A) f)) := by
  rw [AlgHom.mapValue_comp]
  rfl

/-- Exact compatibility of `rootsOfUnityScalarBorelPoints` base change with
`SpecialLinear.Borel.pointsMulEquiv`. -/
theorem rootsOfUnityScalarBorelPoints_pointsMulEquiv_mapValue
    {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [CommRing A] [CommRing B] [_root_.Algebra R A] [_root_.Algebra R B]
    (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := B)
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) φ
          (rootsOfUnityScalarBorelPoints (R := R) (A := A) f)) =
      TauCeti.SL2Borel.map φ.toRingHom
        (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)
          (rootsOfUnityScalarBorelPoints (R := R) (A := A) f)) := by
  rw [AlgHom.mapValue_apply, TauCeti.SpecialLinear.Borel.pointsMulEquiv_mapValue]

/-- Base-change naturality of `TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom`. -/
@[scoped simp↓]
theorem rootsOfUnityScalarCenterHom_baseChange_simp
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n B
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f) =
      ⟨AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1,
        TauCeti.HopfAlgebra.mapValue_mem_center φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).2⟩ := by
  apply Subtype.ext
  change (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n B
      (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f)).1 =
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
      (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1
  rw [TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    rootsOfUnityScalarPoints_baseChange_simp]

/-- Base-change naturality of the forward equivalence `rootsOfUnityScalarCenterMulEquiv`. -/
@[scoped simp↓]
theorem rootsOfUnityScalarCenterMulEquiv_baseChange_simp
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ) (hn : 0 < n)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn B
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f) =
      ⟨AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1,
        TauCeti.HopfAlgebra.mapValue_mem_center φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).2⟩ := by
  apply Subtype.ext
  change (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn B
      (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f)).1 =
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
      (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1
  rw [TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    rootsOfUnityScalarPoints_baseChange_simp]

/-- Base-change naturality of the inverse equivalence `rootsOfUnityScalarCenterMulEquiv.symm`. -/
@[scoped simp↓]
theorem rootsOfUnityScalarCenterMulEquiv_symm_baseChange_simp
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ) (hn : 0 < n)
    (g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R n) A) :
    (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv (S := R) n hn B).symm
        ⟨AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ g.1,
          TauCeti.HopfAlgebra.mapValue_mem_center φ g.2⟩ =
      AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ
        ((TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv (S := R) n hn A).symm g) := by
  apply (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv (S := R) n hn B).injective
  rw [MulEquiv.apply_symm_apply, rootsOfUnityScalarCenterMulEquiv_baseChange_simp,
    MulEquiv.apply_symm_apply]

/-- Compatibility of `SpecialLinear.pointsMulEquiv` with base change on
`rootsOfUnityScalarCenterMulEquiv`. -/
theorem rootsOfUnityScalarCenterMulEquiv_pointsMulEquiv_mapValue
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ) (hn : 0 < n)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := B) n
        (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn B
          (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f)).1 =
      Matrix.SpecialLinearGroup.map φ.toRingHom
        (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) n
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1) := by
  rw [TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    ← rootsOfUnityScalarPoints_baseChange_simp,
    TauCeti.SpecialLinear.pointsMulEquiv_mapValue]

/-- Identity functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarCenterHom`. -/
theorem rootsOfUnityScalarCenterHom_mapValue_id
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [_root_.Algebra R A] (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (AlgHom.id R A)
        (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1 =
      (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1 := by
  simp

/-- Composition functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarCenterHom`. -/
theorem rootsOfUnityScalarCenterHom_mapValue_comp
    {R : Type u} [CommRing R] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [_root_.Algebra R A] [_root_.Algebra R B] [_root_.Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
      (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n C
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n)))
          (ψ.comp φ) f)).1 =
      AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) ψ
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1) := by
  rw [AlgHom.mapValue_comp, MonoidHom.comp_apply,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    rootsOfUnityScalarPoints_baseChange_simp,
    rootsOfUnityScalarPoints_baseChange_simp]

/-- Exact compatibility of `SpecialLinear.pointsMulEquiv` with base change on
`rootsOfUnityScalarCenterHom`. -/
theorem rootsOfUnityScalarCenterHom_pointsMulEquiv_mapValue
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := B) n
        (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n B
          (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n))) φ f)).1 =
      Matrix.SpecialLinearGroup.map φ.toRingHom
        (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) n
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom n A f).1) := by
  rw [TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply,
    ← rootsOfUnityScalarPoints_baseChange_simp,
    TauCeti.SpecialLinear.pointsMulEquiv_mapValue]

/-- Identity functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarCenterMulEquiv`. -/
theorem rootsOfUnityScalarCenterMulEquiv_mapValue_id
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [_root_.Algebra R A] (n : ℕ) (hn : 0 < n)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (AlgHom.id R A)
        (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1 =
      (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1 := by
  simp

/-- Composition functoriality of `AlgHom.mapValue` on `rootsOfUnityScalarCenterMulEquiv`. -/
theorem rootsOfUnityScalarCenterMulEquiv_mapValue_comp
    {R : Type u} [CommRing R] {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [_root_.Algebra R A] [_root_.Algebra R B] [_root_.Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C)
    (n : ℕ) (hn : 0 < n)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn C
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (ZMod n)))
          (ψ.comp φ) f)).1 =
      AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) ψ
        (AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ
          (TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv n hn A f).1) := by
  rw [AlgHom.mapValue_comp, MonoidHom.comp_apply,
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_apply,
    rootsOfUnityScalarPoints_baseChange_simp,
    rootsOfUnityScalarPoints_baseChange_simp]

/-- Base-change naturality for extracting the underlying root of unity from a central `SLₙ` point
via `TauCeti.SpecialLinear.rootsOfUnityOfCenterPoint`. -/
theorem rootsOfUnityScalarCenter_ofCenterPoint_mapValue
    {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [_root_.Algebra R A] [_root_.Algebra R B] (φ : A →ₐ[R] B) (n : ℕ) (hn : 0 < n)
    (g : TauCeti.HopfAlgebra.center R (TauCeti.SpecialLinear.coordinateHopfAlgebra R n) A) :
    TauCeti.SpecialLinear.rootsOfUnityOfCenterPoint (S := R) n hn
        ⟨AlgHom.mapValue (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) φ g.1,
          TauCeti.HopfAlgebra.mapValue_mem_center φ g.2⟩ =
      restrictRootsOfUnity φ.toMonoidHom n
        (TauCeti.SpecialLinear.rootsOfUnityOfCenterPoint (S := R) n hn g) := by
  apply (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := B) n).symm.injective
  rw [← TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_symm_apply (S := R) n hn B,
    rootsOfUnityScalarCenterMulEquiv_symm_baseChange_simp,
    TauCeti.SpecialLinear.rootsOfUnityScalarCenterMulEquiv_symm_apply,
    TauCeti.RootsOfUnityGroup.mapValue_pointsMulEquiv_symm_apply]

/-! ### 3. Scalar Matrix Coalgebra Functionals from `μ_n` -/

/-- The monoid homomorphism sending an $n$-th root of unity $\zeta \in \mu_n(R)$ to the scalar
trace functional $A \mapsto \zeta \cdot \mathrm{tr}(A)$ in `TauCeti.ConvolutionDual R
(Coalgebra.MatrixCoalgebra (Fin n) R)`. -/
noncomputable def rootsOfUnityMatrixConvDual (R : Type u) [CommRing R] (n : ℕ) :
    rootsOfUnity n R →* TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin n) R) where
  toFun ζ := WithConv.toConv
    (((ζ : Rˣ) : R) • Coalgebra.counit (R := R) (A := Coalgebra.MatrixCoalgebra (Fin n) R))
  map_one' := by
    apply WithConv.ofConv_injective
    apply Coalgebra.MatrixCoalgebra.linearMap_ext
    intro i j
    simp
  map_mul' ζ ξ := by
    apply WithConv.ofConv_injective
    apply Coalgebra.MatrixCoalgebra.linearMap_ext
    intro i j
    rw [WithConv.ofConv_toConv, LinearMap.convMul_apply,
      Coalgebra.MatrixCoalgebra.comul_stdBasis, map_sum]
    simp only [_root_.TensorProduct.map_tmul, LinearMap.smul_apply,
      Coalgebra.MatrixCoalgebra.counit_stdBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Definitional evaluation formula for `rootsOfUnityMatrixConvDual`. -/
theorem rootsOfUnityMatrixConvDual_def (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) (A : Coalgebra.MatrixCoalgebra (Fin n) R) :
    (rootsOfUnityMatrixConvDual R n ζ).ofConv A = ((ζ : Rˣ) : R) * A.toMatrix.trace := by
  change (((ζ : Rˣ) : R) • Coalgebra.counit (R := R) A) = _
  rw [smul_eq_mul, Coalgebra.MatrixCoalgebra.counit_apply]

/-- Evaluation of `rootsOfUnityMatrixConvDual R n ζ` on a matrix-unit generator `stdBasis R i j`.
-/
@[simp]
theorem rootsOfUnityMatrixConvDual_apply_stdBasis (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) (i j : Fin n) :
    (rootsOfUnityMatrixConvDual R n ζ).ofConv (Coalgebra.MatrixCoalgebra.stdBasis R i j) =
      if i = j then ((ζ : Rˣ) : R) else 0 := by
  rw [rootsOfUnityMatrixConvDual_def]
  have htr : (Coalgebra.MatrixCoalgebra.stdBasis R i j).toMatrix.trace =
      if i = j then (1 : R) else 0 := by
    rw [← Coalgebra.MatrixCoalgebra.counit_apply, Coalgebra.MatrixCoalgebra.counit_stdBasis]
  rw [htr, mul_ite, mul_one, mul_zero]

/-- Evaluation of `rootsOfUnityMatrixConvDual R n ζ` on `ofMatrix (Fin n) R M`. -/
@[simp]
theorem rootsOfUnityMatrixConvDual_apply_ofMatrix (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) (M : Matrix (Fin n) (Fin n) R) :
    (rootsOfUnityMatrixConvDual R n ζ).ofConv
        (Coalgebra.MatrixCoalgebra.ofMatrix (Fin n) R M) =
      ((ζ : Rˣ) : R) * M.trace := by
  rw [rootsOfUnityMatrixConvDual_def, Coalgebra.MatrixCoalgebra.toMatrix_ofMatrix]

/-- Under `convDualAlgEquiv`, `rootsOfUnityMatrixConvDual R n ζ` corresponds to the underlying
scalar matrix of `SpecialLinear.rootsOfUnityScalarSL n ζ`. -/
@[simp]
theorem rootsOfUnityMatrixConvDual_convDualAlgEquiv (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) :
    Coalgebra.MatrixCoalgebra.convDualAlgEquiv (Fin n) R (rootsOfUnityMatrixConvDual R n ζ) =
      (TauCeti.SpecialLinear.rootsOfUnityScalarSL n ζ : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [Coalgebra.MatrixCoalgebra.convDualAlgEquiv_apply,
    rootsOfUnityMatrixConvDual_apply_stdBasis,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL, Matrix.scalar_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Every scalar trace functional coming from $\mu_n(R)$ is $n$-torsion in the convolution dual. -/
@[simp]
theorem rootsOfUnityMatrixConvDual_pow (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) :
    (rootsOfUnityMatrixConvDual R n ζ) ^ n = 1 := by
  have hζ : ζ ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n _).mp ζ.2)
  rw [← map_pow, hζ, map_one]

/-- The matrix corresponding to `rootsOfUnityMatrixConvDual R n ζ` under `convDualAlgEquiv` has
determinant `1`. -/
theorem rootsOfUnityMatrixConvDual_det_convDualAlgEquiv (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) :
    (Coalgebra.MatrixCoalgebra.convDualAlgEquiv (Fin n) R
      (rootsOfUnityMatrixConvDual R n ζ)).det = 1 := by
  rw [rootsOfUnityMatrixConvDual_convDualAlgEquiv]
  exact (TauCeti.SpecialLinear.rootsOfUnityScalarSL n ζ).det_coe

/-- For positive rank `0 < n`, `rootsOfUnityMatrixConvDual R n` is injective. -/
theorem rootsOfUnityMatrixConvDual_injective (R : Type u) [CommRing R] {n : ℕ} (hn : 0 < n) :
    Function.Injective (rootsOfUnityMatrixConvDual R n) := by
  intro ζ ξ h
  apply Subtype.ext
  apply Units.ext
  have h00 := congrArg
    (fun ψ : TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin n) R) ↦
      ψ.ofConv (Coalgebra.MatrixCoalgebra.stdBasis R ⟨0, hn⟩ ⟨0, hn⟩)) h
  simpa only [rootsOfUnityMatrixConvDual_apply_stdBasis, ↓reduceIte] using h00

/-- Every scalar trace functional `rootsOfUnityMatrixConvDual R n ζ` commutes with every element
of the convolution dual of `MatrixCoalgebra (Fin n) R`. -/
theorem rootsOfUnityMatrixConvDual_commute (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R)
    (ψ : TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin n) R)) :
    Commute (rootsOfUnityMatrixConvDual R n ζ) ψ := by
  rw [commute_iff_eq]
  apply (Coalgebra.MatrixCoalgebra.convDualAlgEquiv (Fin n) R).injective
  rw [map_mul, map_mul, rootsOfUnityMatrixConvDual_convDualAlgEquiv,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL]
  exact (Matrix.scalar_commute ((ζ : Rˣ) : R) (fun r ↦ Commute.all _ r) _).eq

/-- Every scalar trace functional `rootsOfUnityMatrixConvDual R n ζ` lies in the center of the
convolution dual algebra `TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin n) R)`. -/
theorem rootsOfUnityMatrixConvDual_mem_center (R : Type u) [CommRing R] (n : ℕ)
    (ζ : rootsOfUnity n R) :
    rootsOfUnityMatrixConvDual R n ζ ∈
      Submonoid.center (TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin n) R)) :=
  Submonoid.mem_center_iff.mpr fun ψ ↦ (rootsOfUnityMatrixConvDual_commute R n ζ ψ).symm.eq

/-- Entrywise compatibility between `TauCeti.SpecialLinear.rootsOfUnityScalarPoints n` and
`rootsOfUnityMatrixConvDual R n` on generic matrix coordinates and matrix-unit generators. -/
theorem rootsOfUnityMatrixConvDual_eq_rootsOfUnityScalarPoints_genericMatrix
    (R : Type u) [CommRing R] (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] R)) (i j : Fin n) :
    (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f).ofConv
        ((TauCeti.SpecialLinear.coordinateMap R n).hom
          (TauCeti.GeneralLinear.genericMatrix R n i j)) =
      (rootsOfUnityMatrixConvDual R n
          (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) n f)).ofConv
        (Coalgebra.MatrixCoalgebra.stdBasis R i j) := by
  have hgen : (TauCeti.SpecialLinear.coordinateMap R n).hom
      (TauCeti.GeneralLinear.genericMatrix R n i j) =
      (TauCeti.GeneralLinear.genericMatrix R n).map
        (TauCeti.SpecialLinear.coordinateMap R n).hom i j := rfl
  rw [hgen, ← TauCeti.SpecialLinear.coe_pointsMulEquiv_apply,
    TauCeti.SpecialLinear.coe_pointsMulEquiv_rootsOfUnityScalarPoints,
    rootsOfUnityMatrixConvDual_apply_stdBasis, Matrix.scalar_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Matrix-level compatibility between `convDualAlgEquiv (Fin n) R ∘ rootsOfUnityMatrixConvDual`
and `SpecialLinear.pointsMulEquiv n ∘ SpecialLinear.rootsOfUnityScalarPoints n`. -/
theorem rootsOfUnityMatrixConvDual_convDualAlgEquiv_pointsMulEquiv
    (R : Type u) [CommRing R] (n : ℕ)
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] R)) :
    Coalgebra.MatrixCoalgebra.convDualAlgEquiv (Fin n) R
        (rootsOfUnityMatrixConvDual R n
          (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) n f)) =
      (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n
        (TauCeti.SpecialLinear.rootsOfUnityScalarPoints n f) : Matrix (Fin n) (Fin n) R) := by
  rw [rootsOfUnityMatrixConvDual_convDualAlgEquiv,
    TauCeti.SpecialLinear.coe_pointsMulEquiv_rootsOfUnityScalarPoints,
    TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL]

/-! ### 4. Explicit `μ_n` and `SL₂` Borel Center Non-Vacuity Witnesses -/

/- The canonical root `-1 ∈ μ₂(R)` over any commutative ring `R`. -/
private def rootsOfUnityScalarCenterNegOne (R : Type u) [CommRing R] : rootsOfUnity 2 R :=
  ⟨-1, by simp [mem_rootsOfUnity]⟩

/- Over any commutative ring `R` with `(2 : R) ≠ 0`, the root `-1 ∈ μ₂(R)` is nontrivial. -/
private theorem slTwoBorelCenter_negOneRoot_ne_one {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    rootsOfUnityScalarCenterNegOne R ≠ 1 := by
  intro h
  have hval := congrArg (fun ζ : rootsOfUnity 2 R ↦ ((ζ : Rˣ) : R)) h
  simp only [rootsOfUnityScalarCenterNegOne, Subgroup.coe_one, Units.val_neg,
    Units.val_one] at hval
  apply h2
  calc
    (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = (-1 : R) + 1 := by rw [hval]
    _ = 0 := neg_add_cancel 1

/- Over any commutative ring `R` with `(2 : R) ≠ 0`, `rootsOfUnityScalarCenterNegOne R` has order
exactly `2`. -/
private theorem slTwoBorelCenter_negOneRoot_orderOf {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    orderOf (rootsOfUnityScalarCenterNegOne R) = 2 := by
  refine orderOf_eq_prime ?_ (slTwoBorelCenter_negOneRoot_ne_one h2)
  exact Subtype.ext ((mem_rootsOfUnity 2 _).mp (rootsOfUnityScalarCenterNegOne R).2)

/- Explicit non-vacuity and order-2 witness over any commutative ring `R` with `(2 : R) ≠ 0`
for `rootsOfUnityScalarSL2Borel R`, `HopfAlgebra.center R (coordinateHopfAlgebra R 2) R`, and
`rootsOfUnityMatrixConvDual R 2`. -/
private theorem slTwoBorelCenter_witness_of_two_ne_zero {R : Type u} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    let ζ := rootsOfUnityScalarCenterNegOne R
    let g := TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom 2 R
      ((TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm ζ)
    rootsOfUnityScalarSL2Borel R ζ ≠ 1 ∧
    (rootsOfUnityScalarSL2Borel R ζ) ^ 2 = 1 ∧
    orderOf (rootsOfUnityScalarSL2Borel R ζ) = 2 ∧
    rootsOfUnityScalarSL2Borel R ζ ∈ Subgroup.center (TauCeti.SL2Borel R) ∧
    g ≠ 1 ∧
    g ^ 2 = 1 ∧
    orderOf g = 2 ∧
    g.1.ofConv (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0 ∧
    (∃ b ∈ MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] R))
        (rootsOfUnityScalarBorelPoints (R := R) (A := R)),
      TauCeti.CommHopfAlgCat.quotientPointsHom
        (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
        (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R R) b = g.1) ∧
    rootsOfUnityMatrixConvDual R 2 ζ ≠ 1 ∧
    (rootsOfUnityMatrixConvDual R 2 ζ) ^ 2 = 1 ∧
    orderOf (rootsOfUnityMatrixConvDual R 2 ζ) = 2 ∧
    rootsOfUnityMatrixConvDual R 2 ζ ∈
      Submonoid.center (TauCeti.ConvolutionDual R (Coalgebra.MatrixCoalgebra (Fin 2) R)) := by
  intro ζ g
  have hζne : ζ ≠ 1 := slTwoBorelCenter_negOneRoot_ne_one h2
  have hζord : orderOf ζ = 2 := slTwoBorelCenter_negOneRoot_orderOf h2
  have hζsq : ζ ^ 2 = 1 := Subtype.ext ((mem_rootsOfUnity 2 _).mp ζ.2)
  have hBne : rootsOfUnityScalarSL2Borel R ζ ≠ 1 :=
    fun h ↦ hζne (rootsOfUnityScalarSL2Borel_injective R (h.trans (map_one _).symm))
  have hBord : orderOf (rootsOfUnityScalarSL2Borel R ζ) = 2 := by
    rw [orderOf_injective _ (rootsOfUnityScalarSL2Borel_injective R) ζ, hζord]
  have hfne : (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm ζ ≠ 1 := by
    intro h
    exact hζne ((TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm.injective
      (h.trans (map_one _).symm))
  have hg_inj : Function.Injective (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom 2 R) :=
    (TauCeti.SpecialLinear.rootsOfUnityScalarCenterHom_bijective (S := R) 2 (by decide) R).1
  have hgne : g ≠ 1 := fun h ↦ hfne (hg_inj (h.trans (map_one _).symm))
  have hgord : orderOf g = 2 := by
    let e := (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm.toMonoidHom
    have hinj : Function.Injective e :=
      (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm.injective
    rw [orderOf_injective _ hg_inj _]
    change orderOf (e ζ) = 2
    rw [orderOf_injective e hinj ζ, hζord]
  have hMne : rootsOfUnityMatrixConvDual R 2 ζ ≠ 1 :=
    fun h ↦ hζne (rootsOfUnityMatrixConvDual_injective R (by decide) (h.trans (map_one _).symm))
  have hMord : orderOf (rootsOfUnityMatrixConvDual R 2 ζ) = 2 := by
    rw [orderOf_injective _ (rootsOfUnityMatrixConvDual_injective R (by decide)) ζ, hζord]
  refine ⟨hBne, by dsimp only [ζ]; rw [← map_pow, hζsq, map_one], hBord,
    rootsOfUnityScalarSL2Borel_mem_center R ζ, hgne, ?_, hgord,
    rootsOfUnityCenter_apply_lowerLeftCoordinate g, ?_, hMne,
    rootsOfUnityMatrixConvDual_pow R 2 ζ, hMord, rootsOfUnityMatrixConvDual_mem_center R 2 ζ⟩
  · dsimp only [g, ζ]
    rw [← map_pow, ← map_pow, hζsq, map_one, map_one]
  · refine ⟨rootsOfUnityScalarBorelPoints (R := R) (A := R)
      ((TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm ζ),
      ⟨_, rfl⟩, ?_⟩
    rw [rootsOfUnityScalarBorelPoints_quotientPointsHom]
    exact (TauCeti.SpecialLinear.coe_rootsOfUnityScalarCenterHom_apply 2 R _).symm

/- Non-vacuity witness for the `SL₂` Borel center over `ℤ`: exhibits `-1 ∈ μ₂(ℤ)` and the
induced universally central point of `SL₂(ℤ)`, proving nontriviality, order `2`, centrality in
`SL2Borel ℤ`, vanishing on `lowerLeftCoordinate ℤ`, Borel liftability, and nontriviality plus
centrality in `ConvolutionDual ℤ (MatrixCoalgebra (Fin 2) ℤ)`. -/
example :
    ∃ (ζ : rootsOfUnity 2 ℤ)
      (g : TauCeti.HopfAlgebra.center ℤ (TauCeti.SpecialLinear.coordinateHopfAlgebra ℤ 2) ℤ),
      ((ζ : ℤˣ) : ℤ) = -1 ∧
      rootsOfUnityScalarSL2Borel ℤ ζ ≠ 1 ∧
      (rootsOfUnityScalarSL2Borel ℤ ζ) ^ 2 = 1 ∧
      orderOf (rootsOfUnityScalarSL2Borel ℤ ζ) = 2 ∧
      rootsOfUnityScalarSL2Borel ℤ ζ ∈ Subgroup.center (TauCeti.SL2Borel ℤ) ∧
      g ≠ 1 ∧
      g ^ 2 = 1 ∧
      orderOf g = 2 ∧
      g.1.ofConv (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate ℤ) = 0 ∧
      (∃ b ∈ MonoidHom.range (G := WithConv (MonoidAlgebra ℤ (Multiplicative (ZMod 2)) →ₐ[ℤ] ℤ))
          (rootsOfUnityScalarBorelPoints (R := ℤ) (A := ℤ)),
        TauCeti.CommHopfAlgCat.quotientPointsHom
          (TauCeti.SpecialLinear.coordinateHopfAlgebra ℤ 2)
          (TauCeti.SpecialLinear.Borel.definingHopfIdeal ℤ) (CommAlgCat.of ℤ ℤ) b = g.1) ∧
      rootsOfUnityMatrixConvDual ℤ 2 ζ ≠ 1 ∧
      (rootsOfUnityMatrixConvDual ℤ 2 ζ) ^ 2 = 1 ∧
      orderOf (rootsOfUnityMatrixConvDual ℤ 2 ζ) = 2 ∧
      rootsOfUnityMatrixConvDual ℤ 2 ζ ∈
        Submonoid.center (TauCeti.ConvolutionDual ℤ (Coalgebra.MatrixCoalgebra (Fin 2) ℤ)) :=
  ⟨rootsOfUnityScalarCenterNegOne ℤ, _, rfl, slTwoBorelCenter_witness_of_two_ne_zero (by decide)⟩

/- The unit `2 ∈ (ZMod 5)ˣ` with inverse `3`. -/
private def rootsOfUnityScalarCenterZMod5Unit : (ZMod 5)ˣ :=
  ⟨2, 3, by decide, by decide⟩

/- The unit `2 ∈ (ZMod 5)ˣ` viewed in `rootsOfUnity 4 (ZMod 5)`. -/
private def rootsOfUnityScalarCenterZMod5Root : rootsOfUnity 4 (ZMod 5) :=
  ⟨rootsOfUnityScalarCenterZMod5Unit, by
    rw [mem_rootsOfUnity]
    ext
    decide⟩

/- The square of `rootsOfUnityScalarCenterZMod5Root` is not `1`. -/
private theorem slFourRootsUnity_zmod5_sq_ne_one :
    rootsOfUnityScalarCenterZMod5Root ^ 2 ≠ 1 := by
  intro h
  have hval := congrArg (fun ζ : rootsOfUnity 4 (ZMod 5) ↦ ((ζ : (ZMod 5)ˣ) : ZMod 5)) h
  revert hval
  decide

/- The element `rootsOfUnityScalarCenterZMod5Root` has exact multiplicative order `4`. -/
private theorem slFourRootsUnity_zmod5_orderOf :
    orderOf rootsOfUnityScalarCenterZMod5Root = 4 := by
  have h4 : rootsOfUnityScalarCenterZMod5Root ^ 4 = 1 :=
    Subtype.ext ((mem_rootsOfUnity 4 _).mp rootsOfUnityScalarCenterZMod5Root.2)
  have h1 : rootsOfUnityScalarCenterZMod5Root ≠ 1 := by
    intro h
    apply slFourRootsUnity_zmod5_sq_ne_one
    rw [h, one_pow]
  have hdvd : orderOf rootsOfUnityScalarCenterZMod5Root ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf rootsOfUnityScalarCenterZMod5Root :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩)
  have hne1 : orderOf rootsOfUnityScalarCenterZMod5Root ≠ 1 :=
    fun h ↦ h1 (orderOf_eq_one_iff.mp h)
  have hne2 : orderOf rootsOfUnityScalarCenterZMod5Root ≠ 2 := by
    intro h
    apply slFourRootsUnity_zmod5_sq_ne_one
    rw [← h, pow_orderOf_eq_one]
  have hle : orderOf rootsOfUnityScalarCenterZMod5Root ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf rootsOfUnityScalarCenterZMod5Root <;> simp_all

private theorem slFourRootsUnity_scalarSL_injective {A : Type v} [CommRing A] {n : ℕ}
    (hn : 0 < n) :
    Function.Injective (TauCeti.SpecialLinear.rootsOfUnityScalarSL (A := A) n) := by
  intro ζ ξ h
  apply Subtype.ext
  apply Units.ext
  have h00 := congrArg
    (fun M : Matrix.SpecialLinearGroup (Fin n) A ↦
      (M : Matrix (Fin n) (Fin n) A) ⟨0, hn⟩ ⟨0, hn⟩) h
  simpa only [TauCeti.SpecialLinear.coe_rootsOfUnityScalarSL, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] using h00

/- Concrete order-4 witness for `SpecialLinear.rootsOfUnityScalarSL 4` and
`rootsOfUnityMatrixConvDual (ZMod 5) 4` at the unit `2 ∈ (ZMod 5)ˣ`. -/
example :
    ∃ ζ : rootsOfUnity 4 (ZMod 5),
      let s := TauCeti.SpecialLinear.rootsOfUnityScalarSL 4 ζ
      let φ := rootsOfUnityMatrixConvDual (ZMod 5) 4 ζ
      ((ζ : (ZMod 5)ˣ) : ZMod 5) = 2 ∧
      ζ ^ 2 ≠ 1 ∧
      orderOf ζ = 4 ∧
      s ≠ 1 ∧
      s ^ 2 ≠ 1 ∧
      s ^ 4 = 1 ∧
      orderOf s = 4 ∧
      φ ≠ 1 ∧
      φ ^ 2 ≠ 1 ∧
      φ ^ 4 = 1 ∧
      orderOf φ = 4 ∧
      φ ∈ Submonoid.center (TauCeti.ConvolutionDual (ZMod 5)
        (Coalgebra.MatrixCoalgebra (Fin 4) (ZMod 5))) ∧
      Coalgebra.MatrixCoalgebra.convDualAlgEquiv (Fin 4) (ZMod 5) φ =
        (s : Matrix (Fin 4) (Fin 4) (ZMod 5)) := by
  refine ⟨rootsOfUnityScalarCenterZMod5Root, ?_⟩
  intro s φ
  have hs_inj : Function.Injective (TauCeti.SpecialLinear.rootsOfUnityScalarSL (A := ZMod 5) 4) :=
    slFourRootsUnity_scalarSL_injective (by decide)
  have hφ_inj : Function.Injective (rootsOfUnityMatrixConvDual (ZMod 5) 4) :=
    rootsOfUnityMatrixConvDual_injective (ZMod 5) (by decide)
  have h1 : rootsOfUnityScalarCenterZMod5Root ≠ 1 :=
    fun h ↦ slFourRootsUnity_zmod5_sq_ne_one (by rw [h, one_pow])
  have h4 : rootsOfUnityScalarCenterZMod5Root ^ 4 = 1 :=
    Subtype.ext ((mem_rootsOfUnity 4 _).mp rootsOfUnityScalarCenterZMod5Root.2)
  refine ⟨rfl, slFourRootsUnity_zmod5_sq_ne_one, slFourRootsUnity_zmod5_orderOf,
    fun h ↦ h1 (hs_inj (h.trans (map_one _).symm)),
    fun h ↦ slFourRootsUnity_zmod5_sq_ne_one (hs_inj (by rw [map_pow, map_one]; exact h)),
    by dsimp only [s]; rw [← map_pow, h4, map_one],
    by dsimp only [s]; rw [orderOf_injective _ hs_inj rootsOfUnityScalarCenterZMod5Root,
      slFourRootsUnity_zmod5_orderOf],
    fun h ↦ h1 (hφ_inj (h.trans (map_one _).symm)),
    fun h ↦ slFourRootsUnity_zmod5_sq_ne_one (hφ_inj (by rw [map_pow, map_one]; exact h)),
    rootsOfUnityMatrixConvDual_pow (ZMod 5) 4 rootsOfUnityScalarCenterZMod5Root,
    by dsimp only [φ]; rw [orderOf_injective _ hφ_inj rootsOfUnityScalarCenterZMod5Root,
      slFourRootsUnity_zmod5_orderOf],
    rootsOfUnityMatrixConvDual_mem_center (ZMod 5) 4 rootsOfUnityScalarCenterZMod5Root,
    rootsOfUnityMatrixConvDual_convDualAlgEquiv (ZMod 5) 4 rootsOfUnityScalarCenterZMod5Root⟩

end PaperLib.Algebra.SLHopfBicrossedInterop
