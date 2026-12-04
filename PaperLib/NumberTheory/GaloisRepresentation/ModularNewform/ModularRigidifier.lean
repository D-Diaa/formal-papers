module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveCover

import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Modular `j`-Line Cover: Rigidifier Descent and the `Y₁(4)` Model Away from `2`

Building on `ModularCurveReduction` and `ModularCurveCover`, this module provides:

1. **Standard étaleness and `j`-line maps**: `etale_adjoinRoot_of_isUnit_derivative`,
   `etale_localizationAway_adjoinRoot_of_dvd_pow`, the `j`-invariant algebra homomorphism
   `y1JAlgHom R L h4 : R[X] →ₐ[R] Y1CoordRing R L`, its general family analogue `ellObjJRingHom`,
   and the dictionary `etale_localizationAway_iff_etale_preimage_basicOpen`.
2. **Rigidifier descent**: `injective_appTop_of_etale_surjective` and
   `finite_and_etale_of_rigidifier`, descending finiteness and étaleness away from `j(j - 1728)`
   from any finite étale surjective rigidifier to `Y₁(L)`.
3. **Explicit `Y₁(4)` model on `D(2)`**: the monic sextic model `YOneFourRing R h2`, its
   isomorphism `yOneFourRingEquivY1CoordRing : YOneFourRing R h2 ≃ₐ[R[X]] Y1CoordRing R 4` over
   any integral domain `R` with `IsUnit (2 : R)`, and the resulting finiteness and étaleness
   theorem `finite_and_etale_of_isUnit_two`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§2.2, 4.7, 8.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), 143–316.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Polynomial TensorProduct
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier

universe u

/-! ### 1. Standard Étaleness Criterion and `j`-Line Algebra Maps -/

section JLineBasics

/-- If `f : A[X]` is monic and `f'(AdjoinRoot.root f)` is a unit in `AdjoinRoot f`, then
`AdjoinRoot f` is étale over `A`. -/
theorem etale_adjoinRoot_of_isUnit_derivative {A : Type u} [CommRing A] {f : A[X]}
    (hf : f.Monic) (hderiv : IsUnit (aeval (AdjoinRoot.root f) f.derivative)) :
    Algebra.Etale A (AdjoinRoot f) := by
  obtain ⟨u, hu⟩ := hderiv
  obtain ⟨p₁, hp₁⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot f)
  have h1 : AdjoinRoot.mk f (f.derivative * p₁ - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hp₁, ← AdjoinRoot.aeval_eq, ← hu, Units.mul_inv, sub_self]
  have hmem : f.derivative * p₁ - 1 ∈ Ideal.span ({f} : Set A[X]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  let P : StandardEtalePair A :=
    { f := f
      monic_f := hf
      g := 1
      cond := ⟨p₁, -q, 0, by rw [pow_zero]; linear_combination hq⟩ }
  have e1 : P.Ring ≃ₐ[A] Localization.Away (1 : AdjoinRoot f) := by
    have hmk : AdjoinRoot.mk P.f P.g = (1 : AdjoinRoot f) := map_one _
    exact hmk ▸ P.equivAwayAdjoinRoot
  have e2 : Localization.Away (1 : AdjoinRoot f) ≃ₐ[A] AdjoinRoot f :=
    (IsLocalization.atUnits (AdjoinRoot f) (Submonoid.powers (1 : AdjoinRoot f))
      (S := Localization.Away (1 : AdjoinRoot f)) (by
        rintro _ ⟨n, rfl⟩
        simp)).symm.restrictScalars A
  exact Algebra.Etale.of_equiv (e1.trans e2)

/-- Base change of `AdjoinRoot f` to `Localization.Away d` is canonically isomorphic to
`Localization.Away (algebraMap A (AdjoinRoot f) d)`. -/
private noncomputable def adjoinRootMapLocalizationEquiv {A : Type u} [CommRing A] (f : A[X])
    (d : A) :
    let B := Localization.Away d
    let C := Localization.Away (algebraMap A (AdjoinRoot f) d)
    let : Algebra B C :=
      (IsLocalization.Away.map B C (algebraMap A (AdjoinRoot f)) d).toAlgebra
    AdjoinRoot (f.map (algebraMap A B)) ≃ₐ[B] C := by
  let B := Localization.Away d
  let C := Localization.Away (algebraMap A (AdjoinRoot f) d)
  let : Algebra B C :=
    (IsLocalization.Away.map B C (algebraMap A (AdjoinRoot f)) d).toAlgebra
  have hst : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
  let rC : C := algebraMap (AdjoinRoot f) C (AdjoinRoot.root f)
  have hrC : aeval rC (f.map (algebraMap A B)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      map_zero]
  let fwd : AdjoinRoot (f.map (algebraMap A B)) →ₐ[B] C :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId B C) rC hrC
  let gA : AdjoinRoot f →ₐ[A] AdjoinRoot (f.map (algebraMap A B)) :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId A _) (AdjoinRoot.root _) (by
      have h := AdjoinRoot.eval₂_root (f.map (algebraMap A B))
      rw [eval₂_map] at h
      exact h)
  have hd_unit : IsUnit (gA (algebraMap A (AdjoinRoot f) d)) := by
    rw [AlgHom.commutes]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) d).map
      (algebraMap B (AdjoinRoot (f.map (algebraMap A B))))
  let bwdA : C →ₐ[A] AdjoinRoot (f.map (algebraMap A B)) :=
    IsLocalization.Away.liftAlgHom (algebraMap A (AdjoinRoot f) d) hd_unit
  let bwd : C →ₐ[B] AdjoinRoot (f.map (algebraMap A B)) :=
    { toRingHom := bwdA.toRingHom
      commutes' := fun b ↦ by
        obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers d) b
        have hu : IsUnit (algebraMap B (AdjoinRoot (f.map (algebraMap A B)))
            (algebraMap A B (d ^ n))) := by
          rw [map_pow]
          exact ((IsLocalization.Away.algebraMap_isUnit (S := B) d).pow n).map _
        apply hu.mul_right_cancel
        have h1 : bwdA (algebraMap B C b) *
              algebraMap B (AdjoinRoot (f.map (algebraMap A B))) (algebraMap A B (d ^ n)) =
            bwdA (algebraMap B C (b * algebraMap A B (d ^ n))) := by
          rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply A B C, AlgHom.commutes,
            IsScalarTower.algebraMap_apply A B (AdjoinRoot (f.map (algebraMap A B)))]
        change bwdA (algebraMap B C b) * _ = _
        rw [h1, hb, ← IsScalarTower.algebraMap_apply A B C, AlgHom.commutes,
          IsScalarTower.algebraMap_apply A B (AdjoinRoot (f.map (algebraMap A B))),
          ← map_mul, ← hb] }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (AdjoinRoot f) d))
    apply AdjoinRoot.ringHom_ext
    · ext a
      change fwd (bwd (algebraMap (AdjoinRoot f) C (algebraMap A (AdjoinRoot f) a))) =
        algebraMap (AdjoinRoot f) C (algebraMap A (AdjoinRoot f) a)
      rw [← IsScalarTower.algebraMap_apply A (AdjoinRoot f) C,
        IsScalarTower.algebraMap_apply A B C, AlgHom.commutes, AlgHom.commutes]
    · change fwd (bwd rC) = rC
      have hbwd_r : bwd rC = AdjoinRoot.root (f.map (algebraMap A B)) := by
        change bwdA (algebraMap (AdjoinRoot f) C (AdjoinRoot.root f)) = _
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hbwd_r]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · apply AdjoinRoot.algHom_ext
    change bwd (fwd (AdjoinRoot.root _)) = AdjoinRoot.root _
    rw [show fwd (AdjoinRoot.root _) = rC from AdjoinRoot.liftAlgHom_root _ _ _ _]
    change bwdA (algebraMap (AdjoinRoot f) C (AdjoinRoot.root f)) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem adjoinRootMapLocalizationEquiv_root {A : Type u} [CommRing A] (f : A[X]) (d : A) :
    let B := Localization.Away d
    let C := Localization.Away (algebraMap A (AdjoinRoot f) d)
    let : Algebra B C :=
      (IsLocalization.Away.map B C (algebraMap A (AdjoinRoot f)) d).toAlgebra
    (adjoinRootMapLocalizationEquiv f d) (AdjoinRoot.root (f.map (algebraMap A B))) =
      algebraMap (AdjoinRoot f) C (AdjoinRoot.root f) := by
  intro B C _
  simp only [adjoinRootMapLocalizationEquiv, AlgEquiv.ofAlgHom_apply]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- If `f : A[X]` is monic and `f'(AdjoinRoot.root f)` divides a power of `d : A` in
`AdjoinRoot f`, then the localization of `A →+* AdjoinRoot f` away from `d` is étale. -/
theorem etale_localizationAway_adjoinRoot_of_dvd_pow {A : Type u} [CommRing A] {f : A[X]}
    (hf : f.Monic) (d : A) {n : ℕ} {u : AdjoinRoot f}
    (hdu : aeval (AdjoinRoot.root f) f.derivative * u =
      algebraMap A (AdjoinRoot f) (d ^ n)) :
    (IsLocalization.Away.map (Localization.Away d)
      (Localization.Away (algebraMap A (AdjoinRoot f) d))
      (algebraMap A (AdjoinRoot f)) d).Etale := by
  let B := Localization.Away d
  let C := Localization.Away (algebraMap A (AdjoinRoot f) d)
  let : Algebra B C :=
    (IsLocalization.Away.map B C (algebraMap A (AdjoinRoot f)) d).toAlgebra
  rw [show IsLocalization.Away.map B C (algebraMap A (AdjoinRoot f)) d = algebraMap B C from rfl,
    RingHom.etale_algebraMap]
  let e := adjoinRootMapLocalizationEquiv f d
  have hderiv : IsUnit (aeval (AdjoinRoot.root (f.map (algebraMap A B)))
      (f.map (algebraMap A B)).derivative) := by
    have hmap := congrArg (fun x ↦ e.symm (algebraMap (AdjoinRoot f) C x)) hdu
    have hroot : e.symm (algebraMap (AdjoinRoot f) C (AdjoinRoot.root f)) =
        AdjoinRoot.root (f.map (algebraMap A B)) :=
      e.symm_apply_eq.mpr (adjoinRootMapLocalizationEquiv_root f d).symm
    have hderiv_eq : e.symm (algebraMap (AdjoinRoot f) C (aeval (AdjoinRoot.root f) f.derivative)) =
        aeval (AdjoinRoot.root (f.map (algebraMap A B))) (f.map (algebraMap A B)).derivative := by
      rw [Polynomial.derivative_map, aeval_map_algebraMap, ← hroot]
      have hst : IsScalarTower A B C :=
        IsScalarTower.of_algebraMap_eq'
          (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
      let g1 : AdjoinRoot f →ₐ[A] C := IsScalarTower.toAlgHom A (AdjoinRoot f) C
      let g2 : C →ₐ[A] AdjoinRoot (f.map (algebraMap A B)) := e.symm.toAlgHom.restrictScalars A
      change g2 (g1 (aeval (AdjoinRoot.root f) f.derivative)) =
        aeval (g2 (g1 (AdjoinRoot.root f))) f.derivative
      rw [← aeval_algHom_apply g1, ← aeval_algHom_apply g2]
    have hd_rhs : e.symm (algebraMap (AdjoinRoot f) C (algebraMap A (AdjoinRoot f) (d ^ n))) =
        algebraMap B (AdjoinRoot (f.map (algebraMap A B))) (algebraMap A B d ^ n) := by
      have hst : IsScalarTower A B C :=
        IsScalarTower.of_algebraMap_eq'
          (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
      rw [← IsScalarTower.algebraMap_apply A (AdjoinRoot f) C,
        IsScalarTower.algebraMap_apply A B C, AlgEquiv.commutes, map_pow]
    rw [map_mul, map_mul, hderiv_eq, hd_rhs] at hmap
    exact isUnit_of_mul_isUnit_left (hmap.symm ▸
      ((IsLocalization.Away.algebraMap_isUnit (S := B) d).pow n).map
        (algebraMap B (AdjoinRoot (f.map (algebraMap A B)))))
  have : Algebra.Etale B (AdjoinRoot (f.map (algebraMap A B))) :=
    etale_adjoinRoot_of_isUnit_derivative (hf.map _) hderiv
  exact Algebra.Etale.of_equiv e

/-- The `j`-invariant algebra homomorphism `R[X] →ₐ[R] Y1CoordRing R L` sending `X` to
`y1JInvariant R L` (`4 ≤ L`). -/
noncomputable def y1JAlgHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (_h4 : 4 ≤ L) :
    R[X] →ₐ[R] Y1CoordRing R L :=
  Polynomial.aeval (y1JInvariant R L)

@[simp]
theorem y1JAlgHom_X (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1JAlgHom R L h4 X = y1JInvariant R L :=
  Polynomial.aeval_X _

@[simp]
theorem y1JAlgHom_C (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : R) :
    y1JAlgHom R L h4 (C r) = algebraMap R (Y1CoordRing R L) r :=
  Polynomial.aeval_C _ _

/-- Functoriality of `y1JAlgHom` with respect to ring homomorphisms `φ : R →+* S`. -/
theorem y1JAlgHom_naturality {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1CoordRingMap φ L h4).comp (y1JAlgHom R L h4).toRingHom =
      (y1JAlgHom S L h4).toRingHom.comp (Polynomial.mapRingHom φ) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_mapRingHom, Polynomial.map_C, y1JAlgHom_C]
    exact y1CoordRingMap_algebraMap φ L h4 r
  · simp [Polynomial.coe_mapRingHom, y1CoordRingMap_y1JInvariant]

/-- General `j`-invariant ring homomorphism `R[X] →+* Γ(E.base, ⊤)` for `E : EllObj (Spec R)`. -/
noncomputable def ellObjJRingHom {R : Type u} [CommRing R] (E : EllObj (Spec (.of R))) :
    R[X] →+* Γ(E.base, ⊤) :=
  Polynomial.eval₂RingHom
    ((E.structureMap.appTop).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) E.curve.j

theorem ellObjJRingHom_C {R : Type u} [CommRing R] (E : EllObj (Spec (.of R))) (r : R) :
    ellObjJRingHom E (C r) = (E.structureMap.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) :=
  Polynomial.eval₂_C _ _

theorem ellObjJRingHom_X {R : Type u} [CommRing R] (E : EllObj (Spec (.of R))) :
    ellObjJRingHom E X = E.curve.j :=
  Polynomial.eval₂_X _ _

theorem ellObjJRingHom_yOne (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    ellObjJRingHom (EllObj.yOne (Spec (.of R)) L) = (y1JAlgHom R L h4).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [ellObjJRingHom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1JAlgHom_C]
    rfl
  · rw [ellObjJRingHom_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1JAlgHom_X]
    exact (y1JInvariant_eq_curve_j R L).symm

/-- For any morphism `a : V ⟶ U` in `EllObj (Spec R)`, pulling back along `a.base` intertwines
`ellObjJRingHom U` and `ellObjJRingHom V`. -/
theorem appTop_comp_ellObjJRingHom {R : Type u} [CommRing R]
    {V U : EllObj (Spec (.of R))} (a : V ⟶ U) :
    (a.base.appTop).hom.comp (ellObjJRingHom U) = ellObjJRingHom V := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, ellObjJRingHom_C]
    have h := congrArg (fun f ↦ (f.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))
      a.base_structureMap
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h
  · simp only [RingHom.comp_apply, ellObjJRingHom_X]
    exact EllipticCurveGeom.appTop_j_of_isPullback a.isPullback a.zero_total

/-- Scheme-level `j`-invariant morphism `E.base ⟶ Spec R[X]` for an affine-base elliptic family
`E : EllObj (Spec R)`. -/
private noncomputable def ellObjJMorphism {R : Type u} [CommRing R] (E : EllObj (Spec (.of R)))
    [IsAffine E.base] : E.base ⟶ Spec (.of R[X]) :=
  E.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (ellObjJRingHom E))

private theorem comp_ellObjJMorphism {R : Type u} [CommRing R] {V U : EllObj (Spec (.of R))}
    [IsAffine V.base] [IsAffine U.base] (a : V ⟶ U) :
    a.base ≫ ellObjJMorphism U = ellObjJMorphism V := by
  dsimp only [ellObjJMorphism]
  have hiso : a.base ≫ U.base.isoSpec.hom =
      V.base.isoSpec.hom ≫ Spec.map a.base.appTop := by
    change a.base ≫ U.base.toSpecΓ = V.base.toSpecΓ ≫ Spec.map a.base.appTop
    exact Scheme.toSpecΓ_naturality a.base
  rw [← Category.assoc, hiso, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact appTop_comp_ellObjJRingHom a

private theorem appTop_ellObjJMorphism_spec {R : Type u} [CommRing R] (E : EllObj (Spec (.of R)))
    [IsAffine E.base] (p : R[X]) :
    ((ellObjJMorphism E).appTop).hom ((Scheme.ΓSpecIso (.of R[X])).inv.hom p) =
      ellObjJRingHom E p := by
  dsimp only [ellObjJMorphism]
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hnat := congrArg (fun g : CommRingCat.of R[X] ⟶ _ ↦ g.hom p)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ellObjJRingHom E))).symm
  dsimp at hnat
  rw [hnat]
  change (E.base.toSpecΓ.appTop).hom ((Scheme.ΓSpecIso Γ(E.base, ⊤)).inv.hom (ellObjJRingHom E p)) =
    ellObjJRingHom E p
  rw [Scheme.toSpecΓ_appTop]
  exact congrArg (fun g : Γ(E.base, ⊤) ⟶ _ ↦ g.hom (ellObjJRingHom E p))
    (Scheme.ΓSpecIso Γ(E.base, ⊤)).inv_hom_id

/-- Translating étaleness of `f : X ⟶ Spec A` restricted over `D(d)` into étaleness of the
localized ring homomorphism `A[d⁻¹] →+* Γ(X, ⊤)[f*(d)⁻¹]`. -/
theorem etale_localizationAway_iff_etale_preimage_basicOpen {A : Type u} [CommRing A]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (.of A)) (d : A) :
    let φ : A →+* Γ(X, ⊤) := (f.appTop).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom
    (IsLocalization.Away.map (Localization.Away d) (Localization.Away (φ d)) φ d).Etale ↔
      Etale (f ∣_ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv.hom d)) := by
  intro φ
  let dS : Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom d
  let U := (Spec (.of A)).basicOpen dS
  let V := f ⁻¹ᵁ U
  have hU : IsAffineOpen U := (isAffineOpen_top (Spec (.of A))).basicOpen dS
  have hV_eq : V = X.basicOpen (φ d) := by
    change f ⁻¹ᵁ (Spec (.of A)).basicOpen dS = X.basicOpen ((f.appTop).hom dS)
    exact Scheme.preimage_basicOpen f dS
  have hV : IsAffineOpen V := by
    rw [hV_eq]
    exact (isAffineOpen_top X).basicOpen (φ d)
  have hres : Etale (f ∣_ U) ↔ (f.appLE U V le_rfl).hom.Etale := by
    have : IsAffine (U : Scheme) := hU
    have : IsAffine (V : Scheme) := hV
    rw [HasRingHomProperty.iff_of_isAffine (P := @Etale), Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE, morphismRestrict_appLE]
    exact f.appLE_congr _ (Scheme.Opens.ι_image_top U) (Scheme.Opens.ι_image_top V)
      (fun g ↦ g.hom.Etale)
  rw [hres]
  let : Algebra A Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  have hUloc : IsLocalization.Away dS Γ(Spec (.of A), U) :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_basicOpen dS
  let : Algebra Γ(X, ⊤) Γ(X, V) := (X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have hVloc : IsLocalization.Away (φ d) Γ(X, V) :=
    (isAffineOpen_top X).isLocalization_of_eq_basicOpen (φ d) (homOfLE le_top) hV_eq
  let eA : Localization.Away d ≃+* Γ(Spec (.of A), U) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers d) (T := Submonoid.powers dS)
      (Localization.Away d) Γ(Spec (.of A), U)
      (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv (by
        ext x
        simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, by rw [map_pow]; rfl⟩
        · rintro ⟨n, rfl⟩
          exact ⟨d ^ n, ⟨n, rfl⟩, by rw [map_pow]; rfl⟩)
  let eX : Localization.Away (φ d) ≃+* Γ(X, V) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (φ d))
      (T := Submonoid.powers (φ d)) (Localization.Away (φ d)) Γ(X, V) (RingEquiv.refl _)
      (by ext x; simp)
  have hcomm : eX.toRingHom.comp
      (IsLocalization.Away.map (Localization.Away d) (Localization.Away (φ d)) φ d) =
      (f.appLE U V le_rfl).hom.comp eA.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      IsLocalization.Away.map, IsLocalization.map_eq]
    have h1 : eX (algebraMap Γ(X, ⊤) (Localization.Away (φ d)) (φ a)) =
        (X.presheaf.map (homOfLE le_top).op).hom (φ a) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    have h2 : eA (algebraMap A (Localization.Away d) a) =
        ((Spec (.of A)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom a) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [h1, h2]
    have hsq : f.appTop ≫ X.presheaf.map (homOfLE le_top).op =
        (Spec (.of A)).presheaf.map (homOfLE le_top).op ≫ f.appLE U V le_rfl := by
      simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]
      rw [f.naturality_assoc, ← Functor.map_comp]
      congr 2
    have hnat := congrArg (fun g : Γ(Spec (.of A), ⊤) ⟶ _ ↦
        g.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) hsq
    simpa only [φ, RingHom.comp_apply, CommRingCat.comp_apply] using hnat
  constructor
  · intro h
    have h' : (eX.toRingHom.comp (IsLocalization.Away.map (Localization.Away d)
        (Localization.Away (φ d)) φ d)).Etale :=
      RingHom.Etale.stableUnderComposition _ _ h (RingHom.Etale.of_bijective eX.bijective)
    rw [hcomm] at h'
    have h'' : (((f.appLE U V le_rfl).hom.comp eA.toRingHom).comp eA.symm.toRingHom).Etale :=
      RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eA.symm.bijective) h'
    rwa [RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, RingHom.comp_id] at h''
  · intro h
    have h' : ((f.appLE U V le_rfl).hom.comp eA.toRingHom).Etale :=
      RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eA.bijective) h
    rw [← hcomm] at h'
    have h'' : (eX.symm.toRingHom.comp (eX.toRingHom.comp (IsLocalization.Away.map
        (Localization.Away d) (Localization.Away (φ d)) φ d))).Etale :=
      RingHom.Etale.stableUnderComposition _ _ h' (RingHom.Etale.of_bijective eX.symm.bijective)
    rwa [← RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.symm_comp, RingHom.id_comp] at h''

end JLineBasics

/-! ### 2. General Rigidifier Descent for Finiteness and Étaleness over `R[j]` -/

section RigidifierDescent

/-- If `f : X ⟶ Y` is an étale surjective morphism between affine schemes, its ring map on global
sections is faithfully flat, hence injective. -/
theorem injective_appTop_of_etale_surjective {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [Etale f] [Surjective f] : Function.Injective (f.appTop).hom := by
  have hflat : (f.appTop).hom.Flat := HasRingHomProperty.appTop @Flat f inferInstance
  let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := (f.appTop).hom.toAlgebra
  have : Module.Flat Γ(Y, ⊤) Γ(X, ⊤) := RingHom.flat_algebraMap_iff.mp hflat
  have hsurj_spec : Function.Surjective (Spec.map f.appTop) := by
    have hcomm : f ≫ Y.isoSpec.hom = X.isoSpec.hom ≫ Spec.map f.appTop := by
      change f ≫ Y.toSpecΓ = X.toSpecΓ ≫ Spec.map f.appTop
      exact Scheme.toSpecΓ_naturality f
    have hs1 : Function.Surjective (f ≫ Y.isoSpec.hom) :=
      Scheme.Hom.surjective (f ≫ Y.isoSpec.hom)
    rw [hcomm] at hs1
    exact Function.Surjective.of_comp hs1
  have hcomap : Function.Surjective (PrimeSpectrum.comap (algebraMap Γ(Y, ⊤) Γ(X, ⊤))) :=
    hsurj_spec
  have : Module.FaithfullyFlat Γ(Y, ⊤) Γ(X, ⊤) :=
    Module.FaithfullyFlat.of_comap_surjective hcomap
  exact FaithfulSMul.algebraMap_injective Γ(Y, ⊤) Γ(X, ⊤)

/-- Over a Noetherian ring `R` with `IsUnit (L : R)` (`4 ≤ L`), if a rigidifying moduli problem
`Q` is finite, étale, and surjective over `Ell / Spec R` and represented by an affine-base family
`U` whose `j`-morphism is finite and étale away from `j(j - 1728)`, then `y1JAlgHom R L h4` is
finite and étale away from `j(j - 1728)`. -/
theorem finite_and_etale_of_rigidifier {R : Type u} [CommRing R] [IsNoetherianRing R]
    {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    {Q : ModuliProblem (Spec (.of R))} {U : EllObj (Spec (.of R))}
    (RQ : Q.RepresentableBy U) (DQ : Q.RelRepData)
    (hQfin : DQ.HasProperty @IsFinite) (hQet : DQ.HasProperty @Etale)
    (hQsurj : DQ.HasProperty @Surjective)
    [IsAffine U.base]
    (hUfin : (ellObjJRingHom U).Finite)
    (hUet : (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (ellObjJRingHom U (X * (X - 1728))))
      (ellObjJRingHom U) (X * (X - 1728))).Etale) :
    (y1JAlgHom R L h4).toRingHom.Finite ∧
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (y1JAlgHom R L h4 (X * (X - 1728))))
      (y1JAlgHom R L h4).toRingHom (X * (X - 1728))).Etale := by
  let B := Spec (.of R)
  have hLB : ∀ b : B, (L : B.residueField b) ≠ 0 := by
    intro b
    have := hLR.map (algebraMap R (B.residueField b))
    simpa [map_natCast] using this.ne_zero
  let Y := EllObj.yOne B L
  have : IsAffine Y.base := isAffine_yOne_of_isUnit R L hLR
  let RP := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) (N := L) h4
  let DP := ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := L)
  let V := Y.baseChangeFunctor.obj (DQ.rep Y)
  let S := DQ.tensorRepresentableBy RP
  let π₁ : V ⟶ Y := Y.baseChangeFunctorHom (DQ.rep Y)
  let π₂ : V ⟶ U := RQ.homEquiv.symm (S.homEquiv (𝟙 V)).1
  have hπ₂_eq : RQ.homEquiv π₂ = (S.homEquiv (𝟙 V)).1 := RQ.homEquiv.apply_symm_apply _
  have : IsFinite π₁.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact DQ.hasProperty_iff.mp hQfin Y
  have : Etale π₁.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact DQ.hasProperty_iff.mp hQet Y
  have : Surjective π₁.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact DQ.hasProperty_iff.mp hQsurj Y
  have : MorphismProperty.RespectsIso @IsFinite.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsFinite π₂.base :=
    DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
      ((DP.hasProperty_iff.mp (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData hLB)) U)
  have : Etale π₂.base :=
    DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
      ((DP.hasProperty_iff.mp (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hLB)) U)
  have : IsAffine V.base := isAffine_of_isAffineHom π₁.base
  have hfin : (y1JAlgHom R L h4).toRingHom.Finite := by
    have hπ₂_fin : (π₂.base.appTop).hom.Finite := Scheme.Hom.finite_appTop π₂.base
    have hV_fin : (ellObjJRingHom V).Finite := by
      rw [← appTop_comp_ellObjJRingHom π₂]
      exact RingHom.finite_stableUnderComposition _ _ hUfin hπ₂_fin
    have hπ₁_inj : Function.Injective (π₁.base.appTop).hom :=
      injective_appTop_of_etale_surjective π₁.base
    rw [← ellObjJRingHom_yOne R L h4]
    let : Algebra R[X] Γ(Y.base, ⊤) := (ellObjJRingHom Y).toAlgebra
    let : Algebra R[X] Γ(V.base, ⊤) := (ellObjJRingHom V).toAlgebra
    have : Module.Finite R[X] Γ(V.base, ⊤) := hV_fin
    have hlin : ∀ p : R[X], (π₁.base.appTop).hom (ellObjJRingHom Y p) = ellObjJRingHom V p :=
      fun p ↦ congrArg (fun g : R[X] →+* _ ↦ g p) (appTop_comp_ellObjJRingHom π₁)
    let fLin : Γ(Y.base, ⊤) →ₗ[R[X]] Γ(V.base, ⊤) :=
      { toFun := (π₁.base.appTop).hom
        map_add' := map_add _
        map_smul' := fun p y ↦ by
          change (π₁.base.appTop).hom (ellObjJRingHom Y p * y) =
            ellObjJRingHom V p * (π₁.base.appTop).hom y
          rw [map_mul, hlin] }
    exact Module.Finite.of_injective fLin hπ₁_inj
  have het : (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (y1JAlgHom R L h4 (X * (X - 1728))))
      (y1JAlgHom R L h4).toRingHom (X * (X - 1728))).Etale := by
    let d : R[X] := X * (X - 1728)
    let Uopen := (Spec (.of R[X])).basicOpen ((Scheme.ΓSpecIso (.of R[X])).inv.hom d)
    have hφY : ((ellObjJMorphism Y).appTop).hom.comp (Scheme.ΓSpecIso (.of R[X])).inv.hom =
        (y1JAlgHom R L h4).toRingHom := by
      refine RingHom.ext fun p ↦ ?_
      rw [RingHom.comp_apply, appTop_ellObjJMorphism_spec, ellObjJRingHom_yOne]
    have hφU : ((ellObjJMorphism U).appTop).hom.comp (Scheme.ΓSpecIso (.of R[X])).inv.hom =
        ellObjJRingHom U := by
      refine RingHom.ext fun p ↦ ?_
      rw [RingHom.comp_apply, appTop_ellObjJMorphism_spec]
    have hUet_sch : Etale (ellObjJMorphism U ∣_ Uopen) := by
      have hiff := etale_localizationAway_iff_etale_preimage_basicOpen (ellObjJMorphism U) d
      dsimp only at hiff
      rw [hφU] at hiff
      exact hiff.mp hUet
    have hcomm1 : π₁.base ≫ ellObjJMorphism Y = ellObjJMorphism V := comp_ellObjJMorphism π₁
    have hcomm2 : π₂.base ≫ ellObjJMorphism U = ellObjJMorphism V := comp_ellObjJMorphism π₂
    let g₁ := π₁.base ∣_ (ellObjJMorphism Y ⁻¹ᵁ Uopen)
    let fY := ellObjJMorphism Y ∣_ Uopen
    have hEtV : Etale (ellObjJMorphism V ∣_ Uopen) := by
      have h1 : Etale (π₂.base ∣_ (ellObjJMorphism U ⁻¹ᵁ Uopen)) :=
        MorphismProperty.of_isPullback (isPullback_morphismRestrict π₂.base _).flip inferInstance
      rw [← hcomm2, morphismRestrict_comp]
      exact MorphismProperty.comp_mem @Etale _ _ h1 hUet_sch
    have : Etale (g₁ ≫ fY) := by
      have h := hEtV
      rw [← hcomm1, morphismRestrict_comp] at h
      exact h
    have : Flat g₁ :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict π₁.base _).flip inferInstance
    have : Surjective g₁ :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict π₁.base _).flip inferInstance
    have : LocallyOfFinitePresentation (ellObjJMorphism Y) := by
      have hfp : (ellObjJRingHom Y).FinitePresentation := by
        rw [ellObjJRingHom_yOne R L h4]
        exact RingHom.FinitePresentation.of_finiteType.mp hfin.finiteType
      have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (ellObjJRingHom Y))) :=
        HasRingHomProperty.Spec_iff.mpr hfp
      dsimp only [ellObjJMorphism]
      infer_instance
    have : LocallyOfFinitePresentation fY := inferInstance
    have hYet_sch : Etale fY := Etale.of_comp_surjective g₁ fY
    have hiff := etale_localizationAway_iff_etale_preimage_basicOpen (ellObjJMorphism Y) d
    dsimp only at hiff
    rw [hφY] at hiff
    exact hiff.mpr hYet_sch
  exact ⟨hfin, het⟩

end RigidifierDescent

/-! ### 3. Explicit Model of `Y₁(4)` over Rings Where `2` Is Invertible -/

section YOneFourModel

/-- Over any field `F` with `b ≠ 0`, `(0, 0)` on `tateNormalForm a b` satisfies
`2 • (0, 0) = (-b, (a - 1) * b)` and `4 • (0, 0) = 0 ↔ a = 1`. -/
private theorem four_nsmul_tateNormalForm_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) :
    let W := WeierstrassCurve.tateNormalForm a b
    let P : W.toAffine.Point := .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)
    4 • P = 0 ↔ a = 1 := by
  intro W P
  have h0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero a hb
  have hnegY : (0 : F) ≠ W.toAffine.negY 0 0 := by
    simp only [W, WeierstrassCurve.Affine.negY, WeierstrassCurve.tateNormalForm_a₁,
      WeierstrassCurve.tateNormalForm_a₃, neg_zero, mul_zero, sub_self, zero_sub, ne_eq,
      zero_eq_neg]
    exact hb
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnegY]
    simp [W]
  have haddX : W.toAffine.addX 0 0 0 = -b := by
    simp [W, WeierstrassCurve.Affine.addX]
  have haddY : W.toAffine.addY 0 0 0 0 = (a - 1) * b := by
    simp [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY]
    ring
  have hnot : ¬(0 = (0 : F) ∧ (0 : F) = W.toAffine.negY 0 0) := fun h ↦ hnegY h.2
  have h2P : 2 • P = .some (-b) ((a - 1) * b)
      (by
        have h := WeierstrassCurve.Affine.nonsingular_add h0 h0 hnot
        rwa [hslope, haddX, haddY] at h) := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hnot]
    simp only [hslope, haddX, haddY]
  have h4_eq : (4 : ℕ) • P = (2 : ℕ) • P + (2 : ℕ) • P := add_nsmul P 2 2
  have h4_iff : (4 : ℕ) • P = 0 ↔ (2 : ℕ) • P = -((2 : ℕ) • P) := by
    rw [h4_eq]
    constructor
    · exact eq_neg_of_add_eq_zero_left
    · intro h2
      calc (2 : ℕ) • P + (2 : ℕ) • P = -((2 : ℕ) • P) + (2 : ℕ) • P := by rw [← h2]
        _ = 0 := neg_add_cancel _
  rw [h4_iff, h2P, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq]
  have hneg_val : W.toAffine.negY (-b) ((a - 1) * b) = 0 := by
    simp [W, WeierstrassCurve.Affine.negY]
    ring
  rw [hneg_val]
  simp only [true_and, mul_eq_zero, sub_eq_zero, hb, or_false]

/-- Over any field `F`, `(1, b)` lies in `tateNormalFormExactOrder F 4` whenever `b ≠ 0` and
`1 - 16 * b ≠ 0`. -/
private theorem mem_tateNormalFormExactOrder_four {F : Type*} [Field F] [DecidableEq F]
    {b : F} (hb : b ≠ 0) (h16 : 1 - 16 * b ≠ 0) :
    (1, b) ∈ TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder F 4 := by
  let W := WeierstrassCurve.tateNormalForm (1 : F) b
  have hΔ : W.Δ = b ^ 4 * (1 - 16 * b) := by
    rw [WeierstrassCurve.tateNormalForm_Δ]
    ring
  have hEll : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (hΔ ▸ mul_ne_zero (pow_ne_zero 4 hb) h16)⟩
  rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
  refine ⟨hb, ?_⟩
  rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff]
  dsimp only
  rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_def]
  refine ⟨hEll, ?_⟩
  let P : W.toAffine.Point := .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb)
  change addOrderOf P = 4
  have h4 : 4 • P = 0 := (four_nsmul_tateNormalForm_zero_iff (a := (1 : F)) hb).mpr rfl
  have h1 : P ≠ 0 := by intro h; dsimp [P] at h; cases h
  have h2 : 2 • P ≠ 0 := by
    have hnegY : (0 : F) ≠ W.toAffine.negY 0 0 := by
      simp only [W, WeierstrassCurve.Affine.negY, WeierstrassCurve.tateNormalForm_a₁,
        WeierstrassCurve.tateNormalForm_a₃, neg_zero, mul_zero, sub_self, zero_sub, ne_eq,
        zero_eq_neg]
      exact hb
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some (fun h ↦ hnegY h.2)]
    intro h; cases h
  have h3 : 3 • P ≠ 0 := by
    intro h3
    have : P = 0 := by
      have h := congrArg (· - 3 • P) h4
      rw [show (4 : ℕ) • P = (3 : ℕ) • P + P from succ_nsmul P 3,
        add_sub_cancel_left, h3, sub_zero] at h
      exact h
    exact h1 this
  refine (addOrderOf_eq_iff (by decide)).mpr ⟨h4, fun m hm hpos ↦ ?_⟩
  interval_cases m
  · simp [h1]
  · exact h2
  · exact h3

/-- Over any reduced ring `R` with `IsUnit (2 : R)`, the universal coordinate `y1CoordA R 4` equals
`1`. -/
private theorem y1CoordA_four_eq_one (R : Type u) [CommRing R] [IsReduced R]
    (h2 : IsUnit (2 : R)) : y1CoordA R 4 (le_refl 4) = 1 := by
  have h4R : IsUnit (4 : R) := by convert h2.pow 2 using 1; norm_num
  have : Algebra.Smooth R (Y1CoordRing R 4) := smooth_y1CoordRing_of_isUnit R 4 (le_refl 4) h4R
  have : IsReduced (Y1CoordRing R 4) := TauCeti.isReduced_of_smooth R (Y1CoordRing R 4)
  suffices hnil : y1CoordA R 4 (le_refl 4) - 1 ∈ nilradical (Y1CoordRing R 4) from
    sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  let : P.IsPrime := hP
  let K := FractionRing (Y1CoordRing R 4 ⧸ P)
  let : DecidableEq K := Classical.decEq K
  let q : Y1CoordRing R 4 →+* K :=
    (algebraMap (Y1CoordRing R 4 ⧸ P) K).comp (Ideal.Quotient.mk P)
  have h4K : IsUnit (4 : K) := by simpa [map_ofNat] using h4R.map (algebraMap R K)
  let ψ : Y1CoordRing K 4 →ₐ[K] K :=
    (Algebra.TensorProduct.lift (Algebra.ofId K K)
      ({ toRingHom := q
         commutes' := fun r ↦ by
           change algebraMap (Y1CoordRing R 4 ⧸ P) K
             (algebraMap (Y1CoordRing R 4) (Y1CoordRing R 4 ⧸ P)
               (algebraMap R (Y1CoordRing R 4) r)) = algebraMap R K r
           rw [← IsScalarTower.algebraMap_apply R (Y1CoordRing R 4) (Y1CoordRing R 4 ⧸ P),
             ← IsScalarTower.algebraMap_apply R (Y1CoordRing R 4 ⧸ P) K] } :
        Y1CoordRing R 4 →ₐ[R] K)
      (fun _ _ ↦ Commute.all _ _)).comp
      (y1CoordRingBaseChangeEquiv R K 4 (le_refl 4) h4R).symm.toAlgHom
  have hψ_comp : ∀ x : Y1CoordRing R 4,
      ψ (y1CoordRingMap (algebraMap R K) 4 (le_refl 4) x) = q x := by
    intro x
    have htmul : y1CoordRingBaseChangeEquiv R K 4 (le_refl 4) h4R (1 ⊗ₜ[R] x) =
        y1CoordRingMap (algebraMap R K) 4 (le_refl 4) x := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
    rw [← htmul]
    simp [ψ]
  have hmem := eval_y1Coord_mem_tateNormalFormExactOrder K 4 (le_refl 4) h4K ψ
  have ha1 : ψ (y1CoordA K 4 (le_refl 4)) = 1 := by
    generalize ψ (y1CoordA K 4 (le_refl 4)) = aK at hmem ⊢
    generalize ψ (y1CoordB K 4 (le_refl 4)) = bK at hmem
    rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hmem
    obtain ⟨hb, hord⟩ := hmem
    rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff] at hord
    dsimp only at hord
    have h4pt : 4 • (TauCeti.PointedWeierstrassCurve.tateNormalForm aK hb).point = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero
        (TauCeti.PointedWeierstrassCurve.tateNormalForm aK hb).point
      rwa [hord.2] at h0
    rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_def] at h4pt
    exact (four_nsmul_tateNormalForm_zero_iff hb).mp h4pt
  have hqA : q (y1CoordA R 4 (le_refl 4)) = 1 := by
    rw [← hψ_comp, y1CoordRingMap_y1CoordA]
    exact ha1
  have hqsub : q (y1CoordA R 4 (le_refl 4) - 1) = 0 := by rw [map_sub, hqA, map_one, sub_self]
  have hmk0 : Ideal.Quotient.mk P (y1CoordA R 4 (le_refl 4) - 1) = 0 :=
    (IsFractionRing.injective (Y1CoordRing R 4 ⧸ P) K) (by simpa [q] using hqsub)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

/-- Monic degree-6 defining polynomial of `Y₁(4)` over `R[j]` when `2` is invertible in `R`:
`(T² - T + 1/16)³ - (j / 16³) T⁴ (1 - 16 T)`. -/
noncomputable def yOneFourPoly (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) : R[X][X] :=
  let u16 : R := ↑(h2.pow 4).unit⁻¹
  (X ^ 2 - X + C (C u16)) ^ 3 - C (C (u16 ^ 3) * X) * (X ^ 4 * (1 - C (C (16 : R)) * X))

theorem monic_yOneFourPoly (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) :
    (yOneFourPoly R h2).Monic := by
  unfold yOneFourPoly
  dsimp only
  by_cases hnt : Nontrivial R
  · let u16 : R := ↑(h2.pow 4).unit⁻¹
    have hlt2 : (-X + C (C u16) : R[X][X]).degree < (X ^ 2 : R[X][X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) ?_
      rw [max_lt_iff, degree_neg, degree_X]
      exact ⟨by decide, lt_of_le_of_lt degree_C_le (by decide)⟩
    have hq : (X ^ 2 - X + C (C u16) : R[X][X]).Monic := by
      rw [show (X ^ 2 - X + C (C u16) : R[X][X]) = X ^ 2 + (-X + C (C u16)) by ring]
      exact monic_X_pow_add (by rwa [degree_X_pow] at hlt2)
    have hd2 : (X ^ 2 - X + C (C u16) : R[X][X]).natDegree = 2 := by
      refine natDegree_eq_of_degree_eq_some ?_
      rw [show (X ^ 2 - X + C (C u16) : R[X][X]) = X ^ 2 + (-X + C (C u16)) by ring,
        degree_add_eq_left_of_degree_lt hlt2, degree_X_pow]
    refine (hq.pow 3).sub_of_left ?_
    rw [degree_eq_natDegree (hq.pow 3).ne_zero, hq.natDegree_pow, hd2]
    change (C (C (u16 ^ 3) * X) * (X ^ 4 * (1 - C (C (16 : R)) * X)) : R[X][X]).degree < (6 : ℕ)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_mul_le _ _)) ?_
    rw [zero_add]
    refine lt_of_le_of_lt (add_le_add (degree_X_pow_le 4) (degree_sub_le _ _)) ?_
    have hlin : max (1 : R[X][X]).degree (C (C (16 : R)) * X : R[X][X]).degree ≤ 1 := by
      rw [max_le_iff]
      exact ⟨degree_one_le.trans (by decide),
        (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))⟩
    exact lt_of_le_of_lt (add_le_add (le_refl (4 : WithBot ℕ)) hlin) (by decide)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

theorem natDegree_yOneFourPoly (R : Type u) [CommRing R] [Nontrivial R] (h2 : IsUnit (2 : R)) :
    (yOneFourPoly R h2).natDegree = 6 := by
  unfold yOneFourPoly
  dsimp only
  let u16 : R := ↑(h2.pow 4).unit⁻¹
  have hlt2 : (-X + C (C u16) : R[X][X]).degree < (X ^ 2 : R[X][X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) ?_
    rw [max_lt_iff, degree_neg, degree_X]
    exact ⟨by decide, lt_of_le_of_lt degree_C_le (by decide)⟩
  have hq : (X ^ 2 - X + C (C u16) : R[X][X]).Monic := by
    rw [show (X ^ 2 - X + C (C u16) : R[X][X]) = X ^ 2 + (-X + C (C u16)) by ring]
    exact monic_X_pow_add (by rwa [degree_X_pow] at hlt2)
  have hd2 : (X ^ 2 - X + C (C u16) : R[X][X]).natDegree = 2 := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [show (X ^ 2 - X + C (C u16) : R[X][X]) = X ^ 2 + (-X + C (C u16)) by ring,
      degree_add_eq_left_of_degree_lt hlt2, degree_X_pow]
  have hd6 : ((X ^ 2 - X + C (C u16) : R[X][X]) ^ 3).degree = (6 : ℕ) := by
    rw [degree_eq_natDegree (hq.pow 3).ne_zero, hq.natDegree_pow, hd2]
  have hlt : (C (C (u16 ^ 3) * X) *
      (X ^ 4 * (1 - C (C (16 : R)) * X)) : R[X][X]).degree <
      ((X ^ 2 - X + C (C u16) : R[X][X]) ^ 3).degree := by
    rw [hd6]
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_mul_le _ _)) ?_
    rw [zero_add]
    refine lt_of_le_of_lt (add_le_add (degree_X_pow_le 4) (degree_sub_le _ _)) ?_
    have hlin : max (1 : R[X][X]).degree (C (C (16 : R)) * X : R[X][X]).degree ≤ 1 := by
      rw [max_le_iff]
      exact ⟨degree_one_le.trans (by decide),
        (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))⟩
    exact lt_of_le_of_lt (add_le_add (le_refl (4 : WithBot ℕ)) hlin) (by decide)
  exact natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt hlt).trans hd6)

/-- Coordinate ring model of `Y₁(4)` over `R[j]` (`2` invertible in `R`). -/
abbrev YOneFourRing (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) : Type u :=
  AdjoinRoot (yOneFourPoly R h2)

private theorem yOneFourRing_rel (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) :
    let b : YOneFourRing R h2 := AdjoinRoot.root (yOneFourPoly R h2)
    let j : YOneFourRing R h2 := algebraMap R[X] (YOneFourRing R h2) X
    (1 - 16 * b + 16 * b ^ 2) ^ 3 = j * b ^ 4 * (1 - 16 * b) := by
  intro b j
  have hu : (16 : R) * (↑(h2.pow 4).unit⁻¹ : R) = 1 := by
    have h := (h2.pow 4).mul_val_inv
    simpa only [show (2 : R) ^ 4 = 16 by norm_num] using h
  set u : YOneFourRing R h2 := algebraMap R (YOneFourRing R h2) (↑(h2.pow 4).unit⁻¹)
  have huY : (16 : YOneFourRing R h2) * u = 1 := by
    have h := congrArg (algebraMap R (YOneFourRing R h2)) hu
    simpa only [map_mul, map_ofNat, map_one, u] using h
  have hroot : aeval b (yOneFourPoly R h2) = 0 := AdjoinRoot.eval₂_root _
  simp only [yOneFourPoly, map_sub, map_pow, map_add, map_mul, aeval_X, map_one, aeval_C,
    map_ofNat] at hroot
  have hC : ∀ r : R, algebraMap R[X] (YOneFourRing R h2) (C r) =
      algebraMap R (YOneFourRing R h2) r := fun r ↦ rfl
  simp only [hC] at hroot
  have hroot' : (b ^ 2 - b + u) ^ 3 - u ^ 3 * j * (b ^ 4 * (1 - 16 * b)) = 0 := hroot
  have h16 : (16 : YOneFourRing R h2) ^ 3 *
      ((b ^ 2 - b + u) ^ 3 - u ^ 3 * j * (b ^ 4 * (1 - 16 * b))) = 0 := by
    rw [hroot', mul_zero]
  linear_combination h16 -
    ((16 * b ^ 2 - 16 * b + 16 * u) ^ 2 +
      (16 * b ^ 2 - 16 * b + 16 * u) * (1 - 16 * b + 16 * b ^ 2) +
      (1 - 16 * b + 16 * b ^ 2) ^ 2) * huY +
    j * b ^ 4 * (1 - 16 * b) * ((16 * u) ^ 2 + 16 * u + 1) * huY

private theorem isUnit_yOneFourRing_b (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit (AdjoinRoot.root (yOneFourPoly R h2)) := by
  set b := AdjoinRoot.root (yOneFourPoly R h2)
  set j := algebraMap R[X] (YOneFourRing R h2) X
  refine IsUnit.of_mul_eq_one (j * b ^ 3 * (1 - 16 * b) + 48 - 816 * b + 5632 * b ^ 2 -
      13056 * b ^ 3 + 12288 * b ^ 4 - 4096 * b ^ 5) ?_
  linear_combination -(yOneFourRing_rel R h2)

private theorem isUnit_yOneFourRing_one_sub_16b (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit (1 - 16 * AdjoinRoot.root (yOneFourPoly R h2)) := by
  set b := AdjoinRoot.root (yOneFourPoly R h2)
  set j := algebraMap R[X] (YOneFourRing R h2) X
  set d := 1 - 16 * b
  refine IsUnit.of_mul_eq_one (4096 * j * b ^ 4 - 42 - 591 * d - 2828 * d ^ 2 -
      591 * d ^ 3 - 42 * d ^ 4 - d ^ 5) ?_
  have hrel := yOneFourRing_rel R h2
  have h16 : 16 * (1 - 16 * b + 16 * b ^ 2) = 1 + 14 * d + d ^ 2 := by dsimp [d]; ring
  have hcube : (1 + 14 * d + d ^ 2) ^ 3 = 4096 * j * b ^ 4 * d := by
    rw [← h16]; linear_combination 4096 * hrel
  linear_combination -hcube

private theorem etale_yOneFourRing_away (R : Type u) [CommRing R] (h2 : IsUnit (2 : R)) :
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (algebraMap R[X] (YOneFourRing R h2) (X * (X - 1728))))
      (algebraMap R[X] (YOneFourRing R h2)) (X * (X - 1728))).Etale := by
  set b := AdjoinRoot.root (yOneFourPoly R h2)
  set j := algebraMap R[X] (YOneFourRing R h2) X
  let u16 : R := ↑(h2.pow 4).unit⁻¹
  set u := algebraMap R (YOneFourRing R h2) u16
  have hu : (16 : YOneFourRing R h2) * u = 1 := by
    have h := congrArg (algebraMap R (YOneFourRing R h2)) (h2.pow 4).mul_val_inv
    simpa only [show (2 : R) ^ 4 = 16 by norm_num, map_mul, map_ofNat, map_one, u, u16] using h
  have hderiv : (16 : YOneFourRing R h2) ^ 3 * aeval b (yOneFourPoly R h2).derivative =
      3 * (1 - 16 * b + 16 * b ^ 2) ^ 2 * (-16 + 32 * b) - j * (4 * b ^ 3 - 80 * b ^ 4) := by
    have hdp : (yOneFourPoly R h2).derivative =
        3 * (X ^ 2 - X + C (C u16)) ^ 2 * (2 * X - 1) -
          C (C (u16 ^ 3) * X) *
            (4 * X ^ 3 * (1 - C (C (16 : R)) * X) + X ^ 4 * (-C (C (16 : R)))) := by
      unfold yOneFourPoly
      simp [derivative_sub, derivative_pow, derivative_mul, derivative_add, derivative_C,
        derivative_X, map_ofNat]
      ring
    rw [hdp]
    simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_ofNat, aeval_X, aeval_C]
    have hC : ∀ r : R, algebraMap R[X] (YOneFourRing R h2) (C r) =
        algebraMap R (YOneFourRing R h2) r := fun r ↦ rfl
    simp only [hC]
    linear_combination
      3 * (2 * b - 1) * 16 * ((16 * b ^ 2 - 16 * b + 16 * u) + (1 - 16 * b + 16 * b ^ 2)) * hu -
      j * (4 * b ^ 3 - 80 * b ^ 4) * ((16 * u) ^ 2 + 16 * u + 1) * hu
  set c4 := 1 - 16 * b + 16 * b ^ 2
  set c6 := -1 + 24 * b - 120 * b ^ 2 - 64 * b ^ 3
  set Δ := b ^ 4 * (1 - 16 * b)
  have hrel : c4 ^ 3 = j * Δ := by
    have h := yOneFourRing_rel R h2
    dsimp [c4, Δ]
    linear_combination h
  have hQ : (16 : YOneFourRing R h2) ^ 3 * aeval b (yOneFourPoly R h2).derivative *
      (b * (1 - 16 * b)) = 4 * c4 ^ 2 * c6 := by
    rw [hderiv]
    dsimp [c4, c6, Δ] at hrel ⊢
    linear_combination (4 - 80 * b) * hrel
  have hc6_sq : c6 ^ 2 = (j - 1728) * Δ := by
    have hid : c4 ^ 3 - c6 ^ 2 = 1728 * Δ := by dsimp [c4, c6, Δ]; ring
    linear_combination hrel - hid
  have hpow6 : ((16 : YOneFourRing R h2) ^ 3 * aeval b (yOneFourPoly R h2).derivative *
      (b * (1 - 16 * b))) ^ 6 = 4096 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7 := by
    rw [hQ]
    calc (4 * c4 ^ 2 * c6) ^ 6 = 4096 * (c4 ^ 3) ^ 4 * (c6 ^ 2) ^ 3 := by ring
      _ = 4096 * (j * Δ) ^ 4 * ((j - 1728) * Δ) ^ 3 := by rw [hrel, hc6_sq]
      _ = 4096 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7 := by ring
  have hΔ_unit : IsUnit Δ :=
    ((isUnit_yOneFourRing_b R h2).pow 4).mul (isUnit_yOneFourRing_one_sub_16b R h2)
  have h4096_unit : IsUnit (4096 : YOneFourRing R h2) := by
    have h := (h2.pow 12).map (algebraMap R (YOneFourRing R h2))
    simpa only [show (2 : R) ^ 12 = 4096 by norm_num, map_ofNat] using h
  have hj_eq : algebraMap R[X] (YOneFourRing R h2) ((X * (X - 1728)) ^ 4) =
      j ^ 4 * (j - 1728) ^ 4 := by
    simp only [map_pow, map_mul, map_sub, map_ofNat]
    dsimp [j]
    ring
  refine etale_localizationAway_adjoinRoot_of_dvd_pow (monic_yOneFourPoly R h2)
    (X * (X - 1728) : R[X]) (n := 4)
    (u := ((16 : YOneFourRing R h2) ^ 18 * aeval b (yOneFourPoly R h2).derivative ^ 5 *
      (b * (1 - 16 * b)) ^ 6) * ↑h4096_unit.unit⁻¹ * ↑(hΔ_unit.pow 7).unit⁻¹ * (j - 1728)) ?_
  rw [hj_eq]
  have hinv1 := h4096_unit.mul_val_inv
  have hinv2 := (hΔ_unit.pow 7).mul_val_inv
  have hlhs : aeval b (yOneFourPoly R h2).derivative *
      ((16 : YOneFourRing R h2) ^ 18 * aeval b (yOneFourPoly R h2).derivative ^ 5 *
        (b * (1 - 16 * b)) ^ 6) =
      ((16 : YOneFourRing R h2) ^ 3 * aeval b (yOneFourPoly R h2).derivative *
        (b * (1 - 16 * b))) ^ 6 := by ring
  calc aeval b (yOneFourPoly R h2).derivative *
        ((16 ^ 18 * aeval b (yOneFourPoly R h2).derivative ^ 5 * (b * (1 - 16 * b)) ^ 6) *
          ↑h4096_unit.unit⁻¹ * ↑(hΔ_unit.pow 7).unit⁻¹ * (j - 1728))
      = ((16 ^ 3 * aeval b (yOneFourPoly R h2).derivative * (b * (1 - 16 * b))) ^ 6) *
          ↑h4096_unit.unit⁻¹ * ↑(hΔ_unit.pow 7).unit⁻¹ * (j - 1728) := by
            rw [← hlhs]; ring
    _ = (4096 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7) *
          ↑h4096_unit.unit⁻¹ * ↑(hΔ_unit.pow 7).unit⁻¹ * (j - 1728) := by rw [hpow6]
    _ = j ^ 4 * (j - 1728) ^ 4 * (4096 * ↑h4096_unit.unit⁻¹) *
          (Δ ^ 7 * ↑(hΔ_unit.pow 7).unit⁻¹) := by ring
    _ = j ^ 4 * (j - 1728) ^ 4 := by rw [hinv1, hinv2, _root_.mul_one, _root_.mul_one]

/-- Over a reduced affine scheme `Spec A`, two sections `f, g : Spec A ⟶ X` of a separated
`Spec A`-scheme that agree after base change to every residue field are equal. -/
private theorem eq_of_comp_residueField_eq {A : Type u} [CommRing A] [IsReduced A]
    {X : Scheme.{u}} {π : X ⟶ Spec (.of A)} [IsSeparated π]
    {f g : Spec (.of A) ⟶ X} (hf : f ≫ π = 𝟙 _) (hg : g ≫ π = 𝟙 _)
    (hpt : ∀ p : PrimeSpectrum A,
      Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)) ≫ g) :
    f = g := by
  let S' : Over (Spec (.of A)) := Over.mk (𝟙 (Spec (.of A)))
  let X' : Over (Spec (.of A)) := Over.mk π
  let f' : S' ⟶ X' := Over.homMk f (by simpa [S', X'] using hf)
  let g' : S' ⟶ X' := Over.homMk g (by simpa [S', X'] using hg)
  have : IsSeparated X'.hom := ‹_›
  have : IsClosedImmersion (equalizer.ι f' g').left :=
    isClosedImmersion_equalizer_ι_left f' g'
  have : IsAffine S'.left := inferInstanceAs (IsAffine (Spec (.of A)))
  have : IsAffine (equalizer f' g').left := isAffine_of_isAffineHom (equalizer.ι f' g').left
  have hsurj_ring : Function.Surjective ((equalizer.ι f' g').left.appTop).hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine (equalizer.ι f' g').left).2
  have hker : RingHom.ker ((equalizer.ι f' g').left.appTop).hom = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have haA : (Scheme.ΓSpecIso (.of A)).hom.hom a ∈ nilradical A := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      let p : PrimeSpectrum A := ⟨P, hP⟩
      have : p.asIdeal.IsPrime := p.isPrime
      let φ : A →+* p.asIdeal.ResidueField := algebraMap A p.asIdeal.ResidueField
      let K' : Over (Spec (.of A)) := Over.mk (Spec.map (CommRingCat.ofHom φ))
      let k' : K' ⟶ S' := Over.homMk (Spec.map (CommRingCat.ofHom φ)) (by simp [K', S'])
      let l : K' ⟶ equalizer f' g' := equalizer.lift k' (by ext1; exact hpt p)
      have hl : l.left ≫ (equalizer.ι f' g').left = Spec.map (CommRingCat.ofHom φ) := by
        rw [← Over.comp_left, equalizer.lift_ι]; rfl
      have h0 : ((Spec.map (CommRingCat.ofHom φ)).appTop).hom a = 0 := by
        rw [← hl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, RingHom.mem_ker.mp ha, map_zero]
      have hnat := congrArg (fun k : CommRingCat.of A ⟶ _ ↦
          k.hom ((Scheme.ΓSpecIso (.of A)).hom.hom a))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
      have hid := congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ _ ↦ k.hom a)
        (Scheme.ΓSpecIso (.of A)).hom_inv_id
      dsimp at hnat hid
      rw [hid, h0] at hnat
      have hφ0 : φ ((Scheme.ΓSpecIso (.of A)).hom.hom a) = 0 := by
        have hinj : Function.Injective (Scheme.ΓSpecIso (.of p.asIdeal.ResidueField)).inv.hom :=
          (Scheme.ΓSpecIso (.of p.asIdeal.ResidueField)).symm.commRingCatIsoToRingEquiv.injective
        exact hinj (by rw [map_zero]; exact hnat.symm)
      exact Ideal.algebraMap_residueField_eq_zero.mp hφ0
    have h0 := IsReduced.eq_zero _ haA
    have hinj : Function.Injective (Scheme.ΓSpecIso (.of A)).hom.hom :=
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.injective
    exact hinj (h0.trans (map_zero _).symm)
  have hbij : Function.Bijective ((equalizer.ι f' g').left.appTop).hom :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker, hsurj_ring⟩
  have : IsIso (equalizer.ι f' g').left.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (equalizer.ι f' g').left := by
    have hcomm : (equalizer.ι f' g').left ≫ (Spec (.of A)).isoSpec.hom =
        (equalizer f' g').left.isoSpec.hom ≫ Spec.map (equalizer.ι f' g').left.appTop := by
      change (equalizer.ι f' g').left ≫ (Spec (.of A)).toSpecΓ =
        (equalizer f' g').left.toSpecΓ ≫ Spec.map (equalizer.ι f' g').left.appTop
      exact Scheme.toSpecΓ_naturality (equalizer.ι f' g').left
    have : IsIso ((equalizer.ι f' g').left ≫ (Spec (.of A)).isoSpec.hom) := by
      rw [hcomm]; infer_instance
    exact IsIso.of_isIso_comp_right (equalizer.ι f' g').left (Spec (.of A)).isoSpec.hom
  have hcond := congrArg Over.Hom.left (equalizer.condition f' g')
  rw [Over.comp_left, Over.comp_left] at hcond
  exact (cancel_epi (equalizer.ι f' g').left).mp hcond

/-- Over an integral domain `R` with `IsUnit (2 : R)`, `YOneFourRing R h2` is reduced. -/
private theorem isReduced_yOneFourRing (R : Type u) [CommRing R] [IsDomain R]
    (h2 : IsUnit (2 : R)) : IsReduced (YOneFourRing R h2) := by
  let K := FractionRing R[X]
  have : Module.Free R[X] (YOneFourRing R h2) := (monic_yOneFourPoly R h2).free_adjoinRoot
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := R[X]) (A := K) (B := YOneFourRing R h2)) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R[X] K)
  let d : R[X] := X * (X - 1728)
  have hd_ne : d ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hX | hX1728
    · exact X_ne_zero hX
    · have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) hX1728
      rw [coeff_sub, coeff_X_one, show (1728 : R[X]) = C (1728 : R) from rfl,
        coeff_C_of_ne_zero one_ne_zero, sub_zero, coeff_zero] at h1
      exact one_ne_zero h1
  have hdK : IsUnit (algebraMap R[X] K d) :=
    isUnit_iff_ne_zero.mpr (by simpa [map_zero] using (IsFractionRing.injective R[X] K).ne hd_ne)
  let : Algebra (Localization.Away d) K :=
    (IsLocalization.Away.lift d (g := algebraMap R[X] K) hdK).toAlgebra
  have : IsScalarTower R[X] (Localization.Away d) K :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp d hdK).symm
  let B := Localization.Away d
  let C := Localization.Away (algebraMap R[X] (YOneFourRing R h2) d)
  let : Algebra B C :=
    (IsLocalization.Away.map B C (algebraMap R[X] (YOneFourRing R h2)) d).toAlgebra
  have hstBC : IsScalarTower R[X] B C :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
  have : Algebra.Etale B C :=
    (RingHom.etale_algebraMap (R := B) (S := C)).mp (etale_yOneFourRing_away R h2)
  have : Algebra.Etale K (K ⊗[B] C) := inferInstance
  have : IsReduced (K ⊗[B] C) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[B] C)
  let f : K ⊗[R[X]] YOneFourRing R h2 →ₐ[K] K ⊗[B] C :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      ({ toRingHom :=
           (Algebra.TensorProduct.includeRight (R := B) (A := K) (B := C)).toRingHom.comp
             (algebraMap (YOneFourRing R h2) C)
         commutes' := fun p ↦ by
           change (1 : K) ⊗ₜ[B]
               algebraMap (YOneFourRing R h2) C (algebraMap R[X] (YOneFourRing R h2) p) =
             algebraMap R[X] K p ⊗ₜ[B] (1 : C)
           rw [← IsScalarTower.algebraMap_apply R[X] (YOneFourRing R h2) C,
             IsScalarTower.algebraMap_apply R[X] B C,
             ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
             ← IsScalarTower.algebraMap_apply R[X] B K] } :
        YOneFourRing R h2 →ₐ[R[X]] K ⊗[B] C)
      (fun _ _ ↦ Commute.all _ _)
  have hd_tens : IsUnit (Algebra.TensorProduct.includeRight (R := R[X]) (A := K)
      (B := YOneFourRing R h2) (algebraMap R[X] (YOneFourRing R h2) d)) := by
    rw [Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact hdK.map (algebraMap K (K ⊗[R[X]] YOneFourRing R h2))
  let invMapR : C →ₐ[R[X]] K ⊗[R[X]] YOneFourRing R h2 :=
    IsLocalization.Away.liftAlgHom (algebraMap R[X] (YOneFourRing R h2) d) hd_tens
  let invMap : C →ₐ[B] K ⊗[R[X]] YOneFourRing R h2 :=
    { toRingHom := invMapR.toRingHom
      commutes' := fun b ↦ by
        obtain ⟨n, p, hb⟩ := IsLocalization.Away.surj d b
        have hb' : b * algebraMap R[X] B (d ^ n) = algebraMap R[X] B p := by
          simpa only [map_pow] using hb
        have hu : IsUnit (algebraMap R[X] (K ⊗[R[X]] YOneFourRing R h2) (d ^ n)) := by
          rw [IsScalarTower.algebraMap_apply R[X] K (K ⊗[R[X]] YOneFourRing R h2), map_pow]
          exact (hdK.pow n).map (algebraMap K (K ⊗[R[X]] YOneFourRing R h2))
        apply hu.mul_right_cancel
        have hcomm_base : ∀ q : R[X],
            invMapR (algebraMap B C (algebraMap R[X] B q)) =
              algebraMap R[X] (K ⊗[R[X]] YOneFourRing R h2) q := fun q ↦ by
          rw [← IsScalarTower.algebraMap_apply R[X] B C]
          exact invMapR.commutes q
        change invMapR (algebraMap B C b) * algebraMap R[X] _ (d ^ n) = _
        have h1 : invMapR (algebraMap B C b) * algebraMap R[X] _ (d ^ n) =
            invMapR (algebraMap B C (b * algebraMap R[X] B (d ^ n))) := by
          calc invMapR (algebraMap B C b) * algebraMap R[X] _ (d ^ n)
              = invMapR (algebraMap B C b) *
                  invMapR (algebraMap B C (algebraMap R[X] B (d ^ n))) := by
                rw [hcomm_base]
            _ = invMapR (algebraMap B C (b * algebraMap R[X] B (d ^ n))) := by
                rw [← map_mul, ← map_mul]
        rw [h1, hb', hcomm_base]
        have h2 : algebraMap B (K ⊗[R[X]] YOneFourRing R h2) b *
              algebraMap R[X] _ (d ^ n) =
            algebraMap B (K ⊗[R[X]] YOneFourRing R h2) (b * algebraMap R[X] B (d ^ n)) := by
          rw [map_mul, ← IsScalarTower.algebraMap_apply R[X] B _]
        rw [h2, hb', ← IsScalarTower.algebraMap_apply R[X] B _] }
  let gBack : K ⊗[B] C →ₐ[K] K ⊗[R[X]] YOneFourRing R h2 :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) invMap (fun _ _ ↦ Commute.all _ _)
  have hgf : ∀ x : K ⊗[R[X]] YOneFourRing R h2, gBack (f x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul k y =>
      have h1 : f (k ⊗ₜ[R[X]] y) = k ⊗ₜ[B] algebraMap (YOneFourRing R h2) C y := by
        simp [f]
      rw [h1]
      change algebraMap K (K ⊗[R[X]] YOneFourRing R h2) k *
          invMapR (algebraMap (YOneFourRing R h2) C y) = k ⊗ₜ[R[X]] y
      rw [show invMapR (algebraMap (YOneFourRing R h2) C y) = 1 ⊗ₜ[R[X]] y by
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl]
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    | add x1 x2 ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hgf
  have : IsReduced (K ⊗[R[X]] YOneFourRing R h2) := isReduced_of_injective f hf_inj
  exact isReduced_of_injective _ hinj

/-- Over an integral domain `R` with `IsUnit (2 : R)`,
`YOneFourRing R h2 ≃ₐ[R[X]] Y1CoordRing R 4`. -/
noncomputable def yOneFourRingEquivY1CoordRing (R : Type u) [CommRing R] [IsDomain R]
    (h2 : IsUnit (2 : R)) :
    let : Algebra R[X] (Y1CoordRing R 4) := (y1JAlgHom R 4 (le_refl 4)).toRingHom.toAlgebra
    YOneFourRing R h2 ≃ₐ[R[X]] Y1CoordRing R 4 := by
  have h4R : IsUnit (4 : R) := by convert h2.pow 2 using 1; norm_num
  have hA1 : y1CoordA R 4 (le_refl 4) = 1 := y1CoordA_four_eq_one R h2
  let : Algebra R[X] (Y1CoordRing R 4) := (y1JAlgHom R 4 (le_refl 4)).toRingHom.toAlgebra
  have : IsScalarTower R R[X] (Y1CoordRing R 4) :=
    IsScalarTower.of_algebraMap_eq' (y1JAlgHom R 4 (le_refl 4)).comp_algebraMap.symm
  have hrelY : aeval (y1CoordB R 4 (le_refl 4)) (yOneFourPoly R h2) = 0 := by
    set bY := y1CoordB R 4 (le_refl 4)
    set jY := y1JInvariant R 4
    have : (WeierstrassCurve.tateNormalForm (y1CoordA R 4 (le_refl 4)) bY).IsElliptic :=
      ⟨isUnit_tateNormalForm_y1Coord_Δ R 4 (le_refl 4)⟩
    have hj_eq := y1JInvariant_eq_tateNormalForm_j R 4 (le_refl 4)
    have hmul0 : jY * (WeierstrassCurve.tateNormalForm (y1CoordA R 4 (le_refl 4)) bY).Δ =
        (WeierstrassCurve.tateNormalForm (y1CoordA R 4 (le_refl 4)) bY).c₄ ^ 3 := by
      dsimp only [jY, bY]
      rw [hj_eq, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_comm, ← _root_.mul_assoc,
        Units.mul_inv, _root_.one_mul]
    rw [hA1] at hmul0
    have hΔY : (WeierstrassCurve.tateNormalForm (1 : Y1CoordRing R 4) bY).Δ =
        bY ^ 4 * (1 - 16 * bY) := by
      rw [WeierstrassCurve.tateNormalForm_Δ]; ring
    have hc4Y : (WeierstrassCurve.tateNormalForm (1 : Y1CoordRing R 4) bY).c₄ =
        1 - 16 * bY + 16 * bY ^ 2 := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
        WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄]
      ring
    have hmul : jY * (bY ^ 4 * (1 - 16 * bY)) = (1 - 16 * bY + 16 * bY ^ 2) ^ 3 := by
      rwa [hΔY, hc4Y] at hmul0
    have hu : (16 : Y1CoordRing R 4) *
        algebraMap R (Y1CoordRing R 4) (↑(h2.pow 4).unit⁻¹) = 1 := by
      have h := congrArg (algebraMap R (Y1CoordRing R 4)) (h2.pow 4).mul_val_inv
      simpa only [show (2 : R) ^ 4 = 16 by norm_num, map_mul, map_ofNat, map_one] using h
    have h16u : IsUnit (16 : Y1CoordRing R 4) := IsUnit.of_mul_eq_one _ hu
    apply (h16u.pow 3).mul_left_cancel
    rw [mul_zero]
    simp only [yOneFourPoly, map_sub, map_pow, map_add, map_mul, aeval_X, map_one, aeval_C,
      map_ofNat]
    have hX : algebraMap R[X] (Y1CoordRing R 4) X = jY := y1JAlgHom_X R 4 (le_refl 4)
    have hC : ∀ r : R, algebraMap R[X] (Y1CoordRing R 4) (C r) =
        algebraMap R (Y1CoordRing R 4) r := fun r ↦ y1JAlgHom_C R 4 (le_refl 4) r
    simp only [hX, hC]
    set u := algebraMap R (Y1CoordRing R 4) (↑(h2.pow 4).unit⁻¹)
    linear_combination -hmul +
      ((16 * bY ^ 2 - 16 * bY + 16 * u) ^ 2 +
        (16 * bY ^ 2 - 16 * bY + 16 * u) * (1 - 16 * bY + 16 * bY ^ 2) +
        (1 - 16 * bY + 16 * bY ^ 2) ^ 2) * hu -
      jY * bY ^ 4 * (1 - 16 * bY) * ((16 * u) ^ 2 + 16 * u + 1) * hu
  let fwd : YOneFourRing R h2 →ₐ[R[X]] Y1CoordRing R 4 :=
    AdjoinRoot.liftAlgHom (yOneFourPoly R h2) (Algebra.ofId R[X] (Y1CoordRing R 4))
      (y1CoordB R 4 (le_refl 4)) hrelY
  let A4 := YOneFourRing R h2
  have : IsReduced A4 := isReduced_yOneFourRing R h2
  let b4 : A4 := AdjoinRoot.root (yOneFourPoly R h2)
  let W4 : WeierstrassCurve A4 := WeierstrassCurve.tateNormalForm 1 b4
  have hΔ4 : IsUnit W4.Δ := by
    have h : W4.Δ = b4 ^ 4 * (1 - 16 * b4) := by rw [WeierstrassCurve.tateNormalForm_Δ]; ring
    rw [h]
    exact ((isUnit_yOneFourRing_b R h2).pow 4).mul (isUnit_yOneFourRing_one_sub_16b R h2)
  have : W4.IsElliptic := ⟨hΔ4⟩
  have h04 : W4.toAffine.Equation 0 0 := WeierstrassCurve.equation_tateNormalForm_zero 1 b4
  let Pt0 : Spec (.of A4) ⟶ W4.projModel := W4.projModelAffinePoint h04
  let P : 𝟙_ (Over (Spec (.of A4))) ⟶ Over.mk W4.toEllipticCurveGeom.structureMap :=
    Over.homMk (Pt0 ≫ W4.toEllipticCurveGeomIso.inv) (by
      simp [Pt0, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
  have hP_pow : ∀ n : ℕ,
      (P ^ n).left = Pt0 ≫ W4.projModelMulBy n ≫ W4.toEllipticCurveGeomIso.inv := by
    intro n
    have h2 : (P ^ n).left = P.left ≫ (W4.toEllipticCurveGeom.mulBy n).left := by
      rw [← zpow_natCast, ← Category.comp_id P, ← GrpObj.comp_zpow, Over.comp_left,
        ← EllipticCurveGeom.mulBy_eq_zpow, Category.comp_id]
    rw [h2, W4.projModelMulBy_eq]
    simp only [P, Over.homMk_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hP4 : P ^ 4 = 1 := by
    ext1
    rw [hP_pow 4, EllipticCurveGeom.hom_one_left, Over.tensorUnit_hom]
    have h0_eq : Pt0 ≫ W4.projModelMulBy (4 : ℕ) = W4.projModelZero := by
      refine eq_of_comp_residueField_eq (π := W4.projModelOver) (by simp [Pt0]) (by simp) fun p ↦ ?_
      have : p.asIdeal.IsPrime := p.isPrime
      let K := p.asIdeal.ResidueField
      let : DecidableEq K := Classical.decEq K
      let φ : A4 →+* K := algebraMap A4 K
      have hbK : φ b4 ≠ 0 := ((isUnit_yOneFourRing_b R h2).map φ).ne_zero
      have hWmap : W4.map φ = WeierstrassCurve.tateNormalForm (1 : K) (φ b4) := by simp [W4]
      have hns : (W4.map φ).toAffine.Nonsingular 0 0 := by
        rw [hWmap]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hbK
      have h4z : ((4 : ℕ) : ℤ) • WeierstrassCurve.Affine.Point.some
          (W' := (W4.map φ).toAffine) 0 0 hns = 0 := by
        rw [natCast_zsmul]
        have hgen : ∀ (W' : WeierstrassCurve K), W' = WeierstrassCurve.tateNormalForm 1 (φ b4) →
            ∀ (hn : W'.toAffine.Nonsingular 0 0),
            (4 : ℕ) • WeierstrassCurve.Affine.Point.some (W' := W'.toAffine) 0 0 hn = 0 := by
          intro W' hW hn
          subst hW
          exact (four_nsmul_tateNormalForm_zero_iff (a := (1 : K)) hbK).mpr rfl
        exact hgen (W4.map φ) hWmap hns
      have hmul := WeierstrassCurve.projModelPoint_projModelMulBy_of_zsmul_eq_zero W4 φ
        (h := hns) (n := ((4 : ℕ) : ℤ)) h4z
      have hEq0 : (W4.toProjective.map φ).Equation ![0, 0, 1] := by
        rw [WeierstrassCurve.Projective.equation_some]
        change (W4.map φ).toAffine.Equation 0 0
        rw [hWmap]
        exact WeierstrassCurve.equation_tateNormalForm_zero (1 : K) (φ b4)
      have hPt0_pull : Spec.map (CommRingCat.ofHom φ) ≫ Pt0 =
          W4.projModelPoint φ (P := ![0, 0, 1]) hEq0 (i := 2) (by simp) := by
        dsimp only [Pt0]
        rw [WeierstrassCurve.projModelAffinePoint_def, WeierstrassCurve.SpecMap_projModelPoint]
        have hcomp : φ.comp (RingHom.id A4) = φ := RingHom.comp_id φ
        have hvec : φ ∘ ![0, 0, 1] = ![0, 0, 1] := by
          ext i; fin_cases i <;> simp
        generalize_proofs h1 h2
        congr 1
      rw [← Category.assoc, hPt0_pull, hmul]
    rw [← Category.assoc, h0_eq]
    change W4.projModelZero ≫ W4.toEllipticCurveGeomIso.inv =
      𝟙 (Spec (.of A4)) ≫ W4.toEllipticCurveGeom.zero
    rw [Category.id_comp, Iso.comp_inv_eq, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]
  have hP_ord : W4.toEllipticCurveGeom.IsOfNaiveExactOrder P 4 := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff]
    refine ⟨hP4, fun d hd hd4 ↦ ?_⟩
    rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
    intro s
    rw [hP_pow d]
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hdlt : d < 4 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hd) hd4
    intro heq
    have h1 := congrArg (W4.toEllipticCurveGeomIso.hom) heq
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Scheme.Hom.comp_apply, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom] at h1
    let s' : Spec (.of A4) := s
    have hne : (Pt0 ≫ W4.projModelMulBy d) s' ≠ W4.projModelZero s' := by
      rw [WeierstrassCurve.projModelAffinePoint_projModelMulBy_ne_projModelZero_iff h04 d s']
      intro hmem
      have : s'.asIdeal.IsPrime := PrimeSpectrum.isPrime s'
      let K := s'.asIdeal.ResidueField
      let : DecidableEq K := Classical.decEq K
      let φ : A4 →+* K := algebraMap A4 K
      have hbK : φ b4 ≠ 0 := ((isUnit_yOneFourRing_b R h2).map φ).ne_zero
      have h16K : 1 - 16 * φ b4 ≠ 0 := by
        have hu := (isUnit_yOneFourRing_one_sub_16b R h2).map φ
        simpa only [map_sub, map_one, map_mul, map_ofNat] using hu.ne_zero
      have hmemK := mem_tateNormalFormExactOrder_four hbK h16K
      rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hmemK
      obtain ⟨hbK', hordK⟩ := hmemK
      rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff] at hordK
      have hψ0 : ((W4.map φ).ψ d).evalEval 0 0 = 0 := by
        rw [WeierstrassCurve.map_ψ, ← map_zero φ, Polynomial.map_mapRingHom_evalEval, map_zero]
        exact Ideal.algebraMap_residueField_eq_zero.mpr hmem
      have hWmap : W4.map φ = WeierstrassCurve.tateNormalForm (1 : K) (φ b4) := by simp [W4]
      have hns : (W4.map φ).toAffine.Nonsingular 0 0 := by
        rw [hWmap]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hbK
      have hdz0 : (d : ℕ) • WeierstrassCurve.Affine.Point.some (W' := (W4.map φ).toAffine) 0 0 hns =
          0 := by
        have h := WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
          (WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero (W4.map φ) hns d hψ0)
        rwa [natCast_zsmul] at h
      have hdz : d • (TauCeti.PointedWeierstrassCurve.tateNormalForm (1 : K) hbK').point = 0 := by
        rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_def]
        have hgen : ∀ (W' : WeierstrassCurve K), W' = WeierstrassCurve.tateNormalForm 1 (φ b4) →
            ∀ (hn : W'.toAffine.Nonsingular 0 0),
            (d : ℕ) • WeierstrassCurve.Affine.Point.some (W' := W'.toAffine) 0 0 hn = 0 →
            d • WeierstrassCurve.Affine.Point.some
              (W' := (WeierstrassCurve.tateNormalForm 1 (φ b4)).toAffine) 0 0
              (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hbK') = 0 := by
          intro W' hW hn h0
          subst hW
          exact h0
        exact hgen (W4.map φ) hWmap hns hdz0
      exact nsmul_ne_zero_of_lt_addOrderOf hd0.ne' (hordK.2.symm ▸ hdlt) hdz
    exact hne h1
  let X4 : EllObj (Spec (.of R)) :=
    ⟨Spec (.of A4), Spec.map (CommRingCat.ofHom (algebraMap R A4)), W4.toEllipticCurveGeom⟩
  have hexk := exists_hom_yOne_of_point (B := Spec (.of R)) (X := X4) (L := 4)
    (le_refl 4) hP_ord
  let k := Classical.choose hexk
  have hkP := Classical.choose_spec hexk
  let bwdR : Y1CoordRing R 4 →ₐ[R] A4 :=
    { toRingHom := (Scheme.ΓSpecIso (.of A4)).hom.hom.comp (k.base.appTop).hom
      commutes' := fun r ↦ by
        have h := congrArg (fun f ↦
            (Scheme.ΓSpecIso (.of A4)).hom.hom
              ((f.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)))
          k.base_structureMap
        have hnat := congrArg (fun g : CommRingCat.of R ⟶ _ ↦ g.hom r)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A4))).symm
        have hid := congrArg (fun g : CommRingCat.of A4 ⟶ _ ↦ g.hom (algebraMap R A4 r))
          (Scheme.ΓSpecIso (.of A4)).inv_hom_id
        dsimp at hnat hid
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
        change (Scheme.ΓSpecIso (.of A4)).hom.hom ((k.base.appTop).hom
          (((EllObj.yOne (Spec (.of R)) 4).structureMap.appTop).hom
            ((Scheme.ΓSpecIso (.of R)).inv.hom r))) = algebraMap R A4 r
        rw [h, hnat, hid] }
  have hbwd_j : bwdR (y1JInvariant R 4) = algebraMap R[X] A4 X := by
    have hj1 := EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total
    have hj2 : (Scheme.ΓSpecIso (.of A4)).hom.hom X4.curve.j = W4.j := by
      have h := WeierstrassCurve.j_toEllipticCurveGeom W4
      change (Scheme.ΓSpecIso (.of A4)).hom.hom W4.toEllipticCurveGeom.j = W4.j
      rw [h]
      exact congrArg (fun g : CommRingCat.of A4 ⟶ _ ↦ g.hom W4.j)
        (Scheme.ΓSpecIso (.of A4)).inv_hom_id
    have hj3 : W4.j = algebraMap R[X] A4 X := by
      apply hΔ4.mul_right_cancel
      rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_comm (↑W4.Δ'⁻¹ : A4), _root_.mul_assoc,
        Units.inv_mul, _root_.mul_one]
      have hc4 : W4.c₄ = 1 - 16 * b4 + 16 * b4 ^ 2 := by
        simp only [W4, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
          WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄]
        ring
      have hΔ : W4.Δ = b4 ^ 4 * (1 - 16 * b4) := by rw [WeierstrassCurve.tateNormalForm_Δ]; ring
      rw [WeierstrassCurve.coe_Δ', hc4, hΔ]
      exact (yOneFourRing_rel R h2).trans (by ring)
    change (Scheme.ΓSpecIso (.of A4)).hom.hom ((k.base.appTop).hom
      (y1JInvariant R 4)) = _
    rw [y1JInvariant_eq_curve_j, hj1, hj2, hj3]
  let bwd : Y1CoordRing R 4 →ₐ[R[X]] A4 :=
    { toRingHom := bwdR.toRingHom
      commutes' := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          change bwdR (algebraMap R[X] (Y1CoordRing R 4) (p + q)) = algebraMap R[X] A4 (p + q)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hp hq
        | monomial n r =>
          change bwdR (algebraMap R[X] (Y1CoordRing R 4) (Polynomial.monomial n r)) =
            algebraMap R[X] A4 (Polynomial.monomial n r)
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
            map_pow]
          have hC : algebraMap R[X] (Y1CoordRing R 4) (C r) = algebraMap R (Y1CoordRing R 4) r :=
            y1JAlgHom_C R 4 (le_refl 4) r
          have hC' : algebraMap R[X] A4 (C r) = algebraMap R A4 r := rfl
          have hX : algebraMap R[X] (Y1CoordRing R 4) X = y1JInvariant R 4 :=
            y1JAlgHom_X R 4 (le_refl 4)
          rw [hC, hC', bwdR.commutes, hX, hbwd_j] }
  have hAB : bwd (y1CoordA R 4 (le_refl 4)) = 1 ∧ bwd (y1CoordB R 4 (le_refl 4)) = b4 :=
    appTop_y1Coord_of_hom_tateNormalForm (hEll := ⟨hΔ4⟩) 4 (le_refl 4) k hkP
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.restrictScalars_injective R
    apply y1CoordRing_algHom_ext 4 (le_refl 4) h4R
    · change fwd (bwd (y1CoordA R 4 (le_refl 4))) = y1CoordA R 4 (le_refl 4)
      rw [hAB.1, map_one, hA1]
    · change fwd (bwd (y1CoordB R 4 (le_refl 4))) = y1CoordB R 4 (le_refl 4)
      rw [hAB.2]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · apply AdjoinRoot.algHom_ext
    change bwd (fwd b4) = b4
    rw [show fwd b4 = y1CoordB R 4 (le_refl 4) from AdjoinRoot.liftAlgHom_root _ _ _ _, hAB.2]

/-- Over a Noetherian integral domain `R` with `IsUnit (2 : R)` and `IsUnit (L : R)` (`4 ≤ L`),
`y1JAlgHom R L h4` is finite and étale away from `X * (X - 1728)`. -/
theorem finite_and_etale_of_isUnit_two (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (h2 : IsUnit (2 : R))
    (hLR : IsUnit (L : R)) :
    (y1JAlgHom R L h4).toRingHom.Finite ∧
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (y1JAlgHom R L h4 (X * (X - 1728))))
      (y1JAlgHom R L h4).toRingHom (X * (X - 1728))).Etale := by
  have h4R : IsUnit (4 : R) := by convert h2.pow 2 using 1; norm_num
  have h4B : ∀ b : Spec (.of R), (4 : (Spec (.of R)).residueField b) ≠ 0 := fun b ↦ by
    simpa [map_ofNat] using (h4R.map (algebraMap R ((Spec (.of R)).residueField b))).ne_zero
  let : Algebra R[X] (Y1CoordRing R 4) := (y1JAlgHom R 4 (le_refl 4)).toRingHom.toAlgebra
  let e4 := yOneFourRingEquivY1CoordRing R h2
  have : IsAffine (EllObj.yOne (Spec (.of R)) 4).base := isAffine_yOne_of_isUnit R 4 h4R
  have hUfin : (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4)).Finite := by
    rw [ellObjJRingHom_yOne R 4 (le_refl 4)]
    have h1 : (algebraMap R[X] (YOneFourRing R h2)).Finite :=
      RingHom.finite_algebraMap.mpr (monic_yOneFourPoly R h2).finite_adjoinRoot
    have heq : (y1JAlgHom R 4 (le_refl 4)).toRingHom =
        e4.toRingHom.comp (algebraMap R[X] (YOneFourRing R h2)) := by
      refine RingHom.ext fun p ↦ ?_
      exact (e4.commutes p).symm
    rw [heq]
    exact RingHom.finite_stableUnderComposition _ _ h1
      (RingHom.Finite.of_surjective _ e4.surjective)
  have hUet : (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) (X * (X - 1728))))
      (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4)) (X * (X - 1728))).Etale := by
    let d : R[X] := X * (X - 1728)
    let eLoc : Localization.Away (algebraMap R[X] (YOneFourRing R h2) d) ≃+*
        Localization.Away (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) d) :=
      IsLocalization.ringEquivOfRingEquiv
        (M := Submonoid.powers (algebraMap R[X] (YOneFourRing R h2) d))
        (T := Submonoid.powers (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) d))
        _ _ e4.toRingEquiv (by
        ext x
        simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow]
          change (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) d) ^ n =
            (e4 (algebraMap R[X] (YOneFourRing R h2) d)) ^ n
          rw [e4.commutes, ellObjJRingHom_yOne R 4 (le_refl 4)]
          rfl
        · rintro ⟨n, rfl⟩
          refine ⟨_, ⟨n, rfl⟩, ?_⟩
          rw [map_pow]
          change (e4 (algebraMap R[X] (YOneFourRing R h2) d)) ^ n =
            (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) d) ^ n
          rw [e4.commutes, ellObjJRingHom_yOne R 4 (le_refl 4)]
          rfl)
    have hcomm : eLoc.toRingHom.comp
        (IsLocalization.Away.map (Localization.Away d)
          (Localization.Away (algebraMap R[X] (YOneFourRing R h2) d))
          (algebraMap R[X] (YOneFourRing R h2)) d) =
        IsLocalization.Away.map (Localization.Away d)
          (Localization.Away (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4) d))
          (ellObjJRingHom (EllObj.yOne (Spec (.of R)) 4)) d := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      refine RingHom.ext fun p ↦ ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        IsLocalization.Away.map, IsLocalization.map_eq, eLoc]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      congr 1
      change e4 (algebraMap R[X] (YOneFourRing R h2) p) = _
      rw [e4.commutes, ellObjJRingHom_yOne R 4 (le_refl 4)]
      rfl
    rw [← hcomm]
    exact RingHom.Etale.stableUnderComposition _ _ (etale_yOneFourRing_away R h2)
      (RingHom.Etale.of_bijective eLoc.bijective)
  exact finite_and_etale_of_rigidifier h4 hLR
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := Spec (.of R)) (N := 4) (le_refl 4))
    (ModuliProblem.gammaOneNaiveRelRepData (B := Spec (.of R)) (N := 4))
    (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData h4B)
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData h4B)
    (ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData h4B)
    hUfin hUet

end YOneFourModel

end PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier

end
