module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CurveExports
public import TauCeti.AlgebraicGeometry.ModularCurve.LegendreLine
public import TauCeti.AlgebraicGeometry.ModularCurve.LevelThreeLine
public import TauCeti.RingTheory.RegularLocalRing.Normal

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Scheme
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Transcendence, Normality, and Finiteness of `Y₁(L)` over the `j`-Line

For an integer level `L ≥ 4`, this module proves the fundamental algebraic geometry properties of
the affine modular curve `Y₁(L)` over `ℚ`, fields `K ↪ ℂ`, and `ℤ[1/L]`:

1. **Transcendence of the `j`-invariant**: evaluating `y1JInvariant ℂ L` at complex moduli points
   `y1ComplexPoint L h4 z` yields `TauCeti.ModularForm.j z`; surjectivity of the modular
   `j`-invariant gives `Transcendental ℂ (y1JInvariant ℂ L)` and
   `Transcendental K (y1JInvariant K L)` for every field `K` embedding into `ℂ`.
2. **Integrality and normality over `ℤ[1/L]`**: flat base change to `ℚ` shows `Y1CoordRing R L` is
   an integral domain for every subring `R ↪ ℚ` in which `L` is invertible, and smoothness of
   `Y₁(L)` over regular bases gives `IsRegularRing (Y1CoordRing R L)` and
   `IsIntegrallyClosed (Y1CoordRing R L)`.
3. **Finiteness over `R[j]` and function-field property**: using the finite covers
   `LegendreRing` (away from `2`) and `LevelThreeRing` (away from `3`) together with the finite
   exact-order scheme `E.exactOrderScheme L`, we prove `RingHom.Finite (y1JAlgHom R L).toRingHom`
   over `ℚ`, over every `R ↪ ℚ` where `2` or `3` is invertible, and by Zariski descent on
   `{D(2), D(3)}` over `ℤ[1/L]`. In particular `Y1FunctionField K L` is an algebraic function
   field of one variable over `K` (`TauCeti.IsFunctionField K (Y1FunctionField K L)`).

## References

* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§2.2, 3.6, 8.2.
-/

public section

open AlgebraicGeometry CategoryTheory IntermediateField Limits MonoidalCategory Opposite Polynomial
  TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open scoped UpperHalfPlane

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. The `j`-Line Algebra Homomorphism and Transcendence of `j` -/

section JInvariantTranscendence

/-- The canonical `R`-algebra homomorphism `R[X] →ₐ[R] Y1CoordRing R L` sending `X` to
`y1JInvariant R L`. -/
noncomputable def y1JAlgHom (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    R[X] →ₐ[R] Y1CoordRing R L :=
  Polynomial.aeval (y1JInvariant R L)

@[simp]
theorem y1JAlgHom_X (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    y1JAlgHom R L X = y1JInvariant R L := by
  simp [y1JAlgHom]

/-- Compatibility of `y1JAlgHom` with base-change maps `y1CoordRingMap`. -/
theorem y1CoordRingMap_comp_y1JAlgHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1CoordRingMap φ L h4).comp (y1JAlgHom R L).toRingHom =
      (y1JAlgHom S L).toRingHom.comp (Polynomial.mapRingHom φ) := by
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp [y1JAlgHom, y1CoordRingMap_algebraMap]
  · simp [y1JAlgHom, y1CoordRingMap_y1JInvariant]

/-- At a complex moduli point `z ∈ ℍ`, `y1JInvariant ℂ L` evaluates to the classical modular
`j`-invariant `TauCeti.ModularForm.j z`. -/
@[simp]
theorem y1ComplexPoint_y1JInvariant {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (z : ℍ) :
    y1ComplexPoint L h4 z (y1JInvariant ℂ L) = TauCeti.ModularForm.j z := by
  have : (WeierstrassCurve.tateNormalForm (y1CoordA ℂ L h4) (y1CoordB ℂ L h4)).IsElliptic :=
    ⟨isUnit_tateNormalForm_y1Coord_Δ ℂ L h4⟩
  have hmap : (WeierstrassCurve.tateNormalForm (y1CoordA ℂ L h4) (y1CoordB ℂ L h4)).map
        (y1ComplexPoint L h4 z).toRingHom =
      WeierstrassCurve.tateNormalForm
        (y1ComplexPoint L h4 z (y1CoordA ℂ L h4))
        (y1ComplexPoint L h4 z (y1CoordB ℂ L h4)) :=
    WeierstrassCurve.map_tateNormalForm _ _ _
  have : (WeierstrassCurve.tateNormalForm
      (y1ComplexPoint L h4 z (y1CoordA ℂ L h4))
      (y1ComplexPoint L h4 z (y1CoordB ℂ L h4))).IsElliptic := by
    rw [← hmap]
    infer_instance
  have h1 : y1ComplexPoint L h4 z (y1JInvariant ℂ L) =
      (WeierstrassCurve.tateNormalForm
        (y1ComplexPoint L h4 z (y1CoordA ℂ L h4))
        (y1ComplexPoint L h4 z (y1CoordB ℂ L h4))).j := by
    have hgen : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic],
        W = (WeierstrassCurve.tateNormalForm (y1CoordA ℂ L h4) (y1CoordB ℂ L h4)).map
          (y1ComplexPoint L h4 z).toRingHom →
        y1ComplexPoint L h4 z
            (WeierstrassCurve.tateNormalForm (y1CoordA ℂ L h4) (y1CoordB ℂ L h4)).j = W.j := by
      intro W _ hW
      subst hW
      exact (WeierstrassCurve.map_j
        (W := WeierstrassCurve.tateNormalForm (y1CoordA ℂ L h4) (y1CoordB ℂ L h4))
        (y1ComplexPoint L h4 z).toRingHom).symm
    rw [y1JInvariant_eq_tateNormalForm_j ℂ L h4]
    exact hgen _ hmap.symm
  have hmem := UpperHalfPlane.pointedWeierstrassCurve_mem_exactOrder (N := L) z
  have : (z.pointedWeierstrassCurve L).curve.IsElliptic :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
  have hord : addOrderOf (z.pointedWeierstrassCurve L).point = L :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
  obtain ⟨hb, C, hC⟩ := (z.pointedWeierstrassCurve L).exists_smul_eq_tateNormalForm
    (nsmul_ne_zero_of_lt_addOrderOf (by norm_num) (by omega))
    (nsmul_ne_zero_of_lt_addOrderOf (by norm_num) (by omega))
  have hC_curve : C • (z.pointedWeierstrassCurve L).curve =
      WeierstrassCurve.tateNormalForm
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
    have h := congrArg PointedWeierstrassCurve.curve hC
    simpa [PointedWeierstrassCurve.tateNormalForm_curve] using h
  have : (WeierstrassCurve.tateNormalForm
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).IsElliptic := by
    rw [← hC_curve]
    infer_instance
  have h1' : (WeierstrassCurve.tateNormalForm
        (y1ComplexPoint L h4 z (y1CoordA ℂ L h4))
        (y1ComplexPoint L h4 z (y1CoordB ℂ L h4))).j =
      (WeierstrassCurve.tateNormalForm
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).j := by
    have hcongr : ∀ {a₁ b₁ a₂ b₂ : ℂ}
        [(WeierstrassCurve.tateNormalForm a₁ b₁).IsElliptic]
        [(WeierstrassCurve.tateNormalForm a₂ b₂).IsElliptic],
        a₁ = a₂ → b₁ = b₂ →
        (WeierstrassCurve.tateNormalForm a₁ b₁).j = (WeierstrassCurve.tateNormalForm a₂ b₂).j := by
      rintro a₁ b₁ _ _ _ _ rfl rfl
      rfl
    exact hcongr (y1ComplexPoint_y1CoordA L h4 z) (y1ComplexPoint_y1CoordB L h4 z)
  rw [h1, h1']
  have hcurv : (WeierstrassCurve.tateNormalForm
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).j =
      (z.pointedWeierstrassCurve L).curve.j := by
    have hgen : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic],
        W = C • (z.pointedWeierstrassCurve L).curve →
        W.j = (z.pointedWeierstrassCurve L).curve.j := by
      intro W _ hW
      subst hW
      exact WeierstrassCurve.variableChange_j _ _
    exact hgen _ hC_curve.symm
  have hcurv_eq : (z.pointedWeierstrassCurve L).curve.j = z.periodPair.weierstrassCurve.j := by
    have hgen : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic],
        W = z.periodPair.weierstrassCurve → W.j = z.periodPair.weierstrassCurve.j := by
      intro W _ hW; subst hW; rfl
    exact hgen _ (UpperHalfPlane.pointedWeierstrassCurve_curve z)
  exact hcurv.trans (hcurv_eq.trans (UpperHalfPlane.weierstrassCurve_j_periodPair z))

/-- The modular `j`-invariant is transcendental over `ℂ` in `Y1CoordRing ℂ L`. -/
theorem transcendental_y1JInvariant_complex (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Transcendental ℂ (y1JInvariant ℂ L) := by
  intro ⟨P, hP_ne, hP_eval⟩
  apply hP_ne
  apply Polynomial.funext
  intro c
  obtain ⟨z, hz⟩ := TauCeti.ModularForm.j_surjective c
  have h := congrArg (y1ComplexPoint L h4 z) hP_eval
  rw [map_zero, ← Polynomial.aeval_algHom_apply, y1ComplexPoint_y1JInvariant h4 z, hz,
    Polynomial.aeval_def] at h
  change Polynomial.eval₂ (RingHom.id ℂ) c P = 0 at h
  rw [Polynomial.eval₂_id] at h
  simpa using h

/-- For any field `K` embedding into `ℂ`, `y1JInvariant K L` is transcendental over `K`. -/
theorem transcendental_y1JInvariant_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : Transcendental K (y1JInvariant K L) := by
  intro ⟨P, hP_ne, hP_eval⟩
  have hmap_ne : P.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr hP_ne
  apply transcendental_y1JInvariant_complex L h4
  refine ⟨P.map φ, hmap_ne, ?_⟩
  have h := congrArg (y1CoordRingMap φ L h4) hP_eval
  rw [map_zero] at h
  have hcomp : y1CoordRingMap φ L h4 (Polynomial.aeval (y1JInvariant K L) P) =
      Polynomial.aeval (y1JInvariant ℂ L) (P.map φ) := by
    have hc := DFunLike.congr_fun (y1CoordRingMap_comp_y1JAlgHom φ L h4) P
    simpa [y1JAlgHom] using hc
  exact hcomp.symm.trans h

/-- `y1JInvariant ℚ L` is transcendental over `ℚ`. -/
theorem transcendental_y1JInvariant_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Transcendental ℚ (y1JInvariant ℚ L) :=
  transcendental_y1JInvariant_of_ringHom_complex (algebraMap ℚ ℂ) L h4

/-- For any commutative ring `R` admitting an injective homomorphism into `ℂ`, the `j`-line map
`y1JAlgHom R L : R[X] →ₐ[R] Y1CoordRing R L` is injective. -/
theorem injective_y1JAlgHom_of_injective_complex {R : Type} [CommRing R] (φ : R →+* ℂ)
    (hφ : Function.Injective φ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (y1JAlgHom R L) := by
  have hC_inj : Function.Injective (y1JAlgHom ℂ L) := by
    intro p q hpq
    by_contra hne
    apply transcendental_y1JInvariant_complex L h4
    refine ⟨p - q, sub_ne_zero.mpr hne, ?_⟩
    simpa [y1JAlgHom, map_sub] using sub_eq_zero.mpr hpq
  have hpoly_inj : Function.Injective (Polynomial.mapRingHom φ) :=
    Polynomial.map_injective φ hφ
  have hcomp_inj : Function.Injective
      ((y1CoordRingMap φ L h4).comp (y1JAlgHom R L).toRingHom) := by
    rw [y1CoordRingMap_comp_y1JAlgHom φ L h4]
    exact hC_inj.comp hpoly_inj
  exact Function.Injective.of_comp hcomp_inj

end JInvariantTranscendence

/-! ### 2. Integrality, Regularity, and Normality of `Y1CoordRing R L` -/

section DomainAndNormality

/-- If `φ : R →+* S` is injective and `L ≥ 4` is invertible in `R`, then `y1CoordRingMap φ L h4`
is injective (by flatness of `Y1CoordRing R L` over `R`). -/
theorem injective_y1CoordRingMap_of_flat_injective {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) : Function.Injective (y1CoordRingMap φ L h4) := by
  let _ : Algebra R S := φ.toAlgebra
  have : Module.Flat R (Y1CoordRing R L) := flat_y1CoordRing_of_isUnit R L h4 hLR
  let e := y1CoordRingBaseChangeEquiv R S L h4 hLR
  have hfactor : (y1CoordRingMap φ L h4 : Y1CoordRing R L → Y1CoordRing S L) =
      (fun x ↦ e (1 ⊗ₜ[R] x)) := by
    funext x
    rw [y1CoordRingBaseChangeEquiv_tmul R S L h4 hLR 1 x, map_one, one_mul]
    rfl
  rw [hfactor]
  refine e.injective.comp ?_
  have hlin : Function.Injective
      (LinearMap.rTensor (Y1CoordRing R L) (Algebra.linearMap R S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap R S) hφ
  have hrid : Function.Injective (TensorProduct.lid R (Y1CoordRing R L)).symm :=
    (TensorProduct.lid R (Y1CoordRing R L)).symm.injective
  have heq : (TensorProduct.tmul R (1 : S) : Y1CoordRing R L → S ⊗[R] Y1CoordRing R L) =
      (LinearMap.rTensor (Y1CoordRing R L) (Algebra.linearMap R S)) ∘
        (TensorProduct.lid R (Y1CoordRing R L)).symm := by
    funext x
    simp
  change Function.Injective (TensorProduct.tmul R (1 : S))
  rw [heq]
  exact hlin.comp hrid

/-- For any subring `R ↪ ℚ` in which `L ≥ 4` is invertible, `Y1CoordRing R L` is an integral
domain. -/
theorem isDomain_y1CoordRing_of_injective_rat {R : Type} [CommRing R] (φ : R →+* ℚ)
    (hφ : Function.Injective φ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    IsDomain (Y1CoordRing R L) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact (injective_y1CoordRingMap_of_flat_injective φ hφ L h4 hLR).isDomain
    (y1CoordRingMap φ L h4)

/-- Canonical injective homomorphism `Localization.Away (m : ℤ) →+* ℚ` for `m ≠ 0`. -/
noncomputable def localizationAwayIntToRat (m : ℕ) [NeZero m] :
    Localization.Away (m : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (m : ℤ) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (show Int.castRingHom ℚ (m : ℤ) ≠ 0 by
      simpa using (Nat.cast_ne_zero (R := ℚ)).mpr (NeZero.ne m)))

theorem localizationAwayIntToRat_injective (m : ℕ) [NeZero m] :
    Function.Injective (localizationAwayIntToRat m) := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (m : ℤ)) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (m : ℤ)) y
  have hspec (c : ℤ) (u : Submonoid.powers (m : ℤ)) :
      localizationAwayIntToRat m (IsLocalization.mk' (Localization.Away (m : ℤ)) c u) *
        ((u : ℤ) : ℚ) = (c : ℚ) := by
    have h := congrArg (localizationAwayIntToRat m)
      (IsLocalization.mk'_spec (Localization.Away (m : ℤ)) c u)
    simpa [localizationAwayIntToRat, map_mul] using h
  have heqℚ : ((a * (t : ℤ) : ℤ) : ℚ) = ((b * (s : ℤ) : ℤ) : ℚ) := by
    simp only [Int.cast_mul]
    rw [← hspec a s, ← hspec b t, mul_right_comm, hxy, mul_right_comm]
  exact IsLocalization.mk'_eq_of_eq (by
    rw [mul_comm (t : ℤ), Int.cast_injective heqℚ, mul_comm])

/-- `Y1CoordRing (Localization.Away (L : ℤ)) L` (`4 ≤ L`) is an integral domain. -/
theorem isDomain_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing (Localization.Away (L : ℤ)) L) := by
  have hLR : IsUnit (L : Localization.Away (L : ℤ)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ))
  exact isDomain_y1CoordRing_of_injective_rat (localizationAwayIntToRat L)
    (localizationAwayIntToRat_injective L) L h4 hLR

/-- Over any regular ring `R` in which `L ≥ 4` is invertible, `Y1CoordRing R L` is a regular
ring. -/
theorem isRegularRing_y1CoordRing_of_isUnit (R : Type) [CommRing R] [IsRegularRing R]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    IsRegularRing (Y1CoordRing R L) := by
  have : IsAffine (EllObj.yOne (Spec (.of R)) L).base :=
    isAffine_yOne_of_isUnit R L hLR
  have : Smooth (EllObj.yOne (Spec (.of R)) L).structureMap :=
    smooth_yOne_of_isUnit R L h4 hLR
  have : Algebra.Smooth R (Y1CoordRing R L) :=
    smooth_y1CoordRing_of_isUnit R L h4 hLR
  have : Algebra.FiniteType R (Y1CoordRing R L) := Algebra.FiniteType.of_finitePresentation
  have : IsNoetherianRing (Y1CoordRing R L) := Algebra.FiniteType.isNoetherianRing R _
  have : ∀ s : Spec (.of R), IsRegularLocalRing ((Spec (.of R)).presheaf.stalk s) :=
    (isRegularRing_iff_isRegularLocalRing_stalk_Spec (.of R)).mp ‹IsRegularRing R›
  have hstalk : ∀ x : (EllObj.yOne (Spec (.of R)) L).base,
      IsRegularLocalRing ((EllObj.yOne (Spec (.of R)) L).base.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (EllObj.yOne (Spec (.of R)) L).structureMap
  have hreg_spec : ∀ y : Spec (.of (Y1CoordRing R L)),
      IsRegularLocalRing ((Spec (.of (Y1CoordRing R L))).presheaf.stalk y) := by
    intro y
    let e : (EllObj.yOne (Spec (.of R)) L).base ≅ Spec (.of (Y1CoordRing R L)) :=
      (EllObj.yOne (Spec (.of R)) L).base.isoSpec
    have : IsRegularLocalRing ((EllObj.yOne (Spec (.of R)) L).base.presheaf.stalk (e.inv y)) :=
      hstalk (e.inv y)
    let isoStalk : (EllObj.yOne (Spec (.of R)) L).base.presheaf.stalk (e.inv y) ≅
        (Spec (.of (Y1CoordRing R L))).presheaf.stalk y :=
      asIso (e.inv.stalkMap y)
    exact IsRegularLocalRing.of_ringEquiv isoStalk.commRingCatIsoToRingEquiv
  exact (isRegularRing_iff_isRegularLocalRing_stalk_Spec (.of (Y1CoordRing R L))).mpr hreg_spec

/-- `Y1CoordRing (Localization.Away (L : ℤ)) L` (`4 ≤ L`) is integrally closed. -/
theorem isIntegrallyClosed_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsIntegrallyClosed (Y1CoordRing (Localization.Away (L : ℤ)) L) := by
  have : IsDomain (Y1CoordRing (Localization.Away (L : ℤ)) L) :=
    isDomain_y1CoordRing_away L h4
  have hLR : IsUnit (L : Localization.Away (L : ℤ)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ))
  have : IsRegularRing (Localization.Away (L : ℤ)) :=
    TauCeti.IsRegularRing.isRegularRing_localization (Submonoid.powers (L : ℤ))
  have : IsRegularRing (Y1CoordRing (Localization.Away (L : ℤ)) L) :=
    isRegularRing_y1CoordRing_of_isUnit (Localization.Away (L : ℤ)) L h4 hLR
  exact TauCeti.IsRegularRing.isIntegrallyClosed _

/-- Over any field `K` in which `L ≥ 4` is invertible, `Y1CoordRing K L` is a regular ring. -/
theorem isRegularRing_y1CoordRing_field (K : Type) [Field K] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) : IsRegularRing (Y1CoordRing K L) :=
  isRegularRing_y1CoordRing_of_isUnit K L h4 hLK

end DomainAndNormality

/-! ### 3. Finiteness of `Y₁(L)` over `R[j]` via Finite Elliptic Covers -/

section FinitenessOverJLine

private theorem ringHomFinite_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) : f.Finite := by
  let _ : Algebra A B := f.toAlgebra
  exact Module.Finite.of_surjective (Algebra.linearMap A B) hf

private theorem isPullback_toEllipticCurveGeom_map {A B : Type} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B) :
    IsPullback
      ((WeierstrassCurve.toEllipticCurveGeomIso (W.map f)).hom ≫
        W.projModelBaseChange f ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv)
      (WeierstrassCurve.toEllipticCurveGeom (W.map f)).structureMap
      (WeierstrassCurve.toEllipticCurveGeom W).structureMap
      (Spec.map (CommRingCat.ofHom f)) :=
  (W.isPullback_projModelBaseChange f).of_iso
    (WeierstrassCurve.toEllipticCurveGeomIso (W.map f)).symm
    (WeierstrassCurve.toEllipticCurveGeomIso W).symm
    (.refl _) (.refl _)
    (by simp)
    (by simp [Iso.eq_inv_comp, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    (by simp [Iso.eq_inv_comp, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    (by simp)

private theorem zero_toEllipticCurveGeom_map {A B : Type} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B) :
    (WeierstrassCurve.toEllipticCurveGeom (W.map f)).zero ≫
      ((WeierstrassCurve.toEllipticCurveGeomIso (W.map f)).hom ≫
        W.projModelBaseChange f ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv) =
    Spec.map (CommRingCat.ofHom f) ≫ (WeierstrassCurve.toEllipticCurveGeom W).zero := by
  rw [← Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, ← Category.assoc,
    WeierstrassCurve.projModelZero_projModelBaseChange, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  exact (WeierstrassCurve.zero_toEllipticCurveGeomIso_hom W).symm

private noncomputable def variableChangeEllipticIso {K : Type} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂) :
    (WeierstrassCurve.toEllipticCurveGeom W₂).carrier ≅
      (WeierstrassCurve.toEllipticCurveGeom W₁).carrier := by
  subst hC
  exact WeierstrassCurve.toEllipticCurveGeomIso (C • W₁) ≪≫
    W₁.projModelVariableChangeIso C ≪≫ (WeierstrassCurve.toEllipticCurveGeomIso W₁).symm

private theorem variableChangeEllipticIso_hom_str {K : Type} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂) :
    (variableChangeEllipticIso C hC).hom ≫
        (WeierstrassCurve.toEllipticCurveGeom W₁).structureMap =
      (WeierstrassCurve.toEllipticCurveGeom W₂).structureMap := by
  subst hC
  simp only [variableChangeEllipticIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have h1 : (WeierstrassCurve.toEllipticCurveGeomIso W₁).inv ≫
      (WeierstrassCurve.toEllipticCurveGeom W₁).structureMap = W₁.projModelOver := by
    rw [Iso.inv_comp_eq, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  rw [h1, WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver,
    WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]

private theorem variableChangeEllipticIso_zero {K : Type} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) (hC : C • W₁ = W₂) :
    (WeierstrassCurve.toEllipticCurveGeom W₂).zero ≫ (variableChangeEllipticIso C hC).hom =
      (WeierstrassCurve.toEllipticCurveGeom W₁).zero := by
  subst hC
  simp only [variableChangeEllipticIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    WeierstrassCurve.zero_toEllipticCurveGeomIso_hom,
    WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom]
  rw [Iso.comp_inv_eq]
  exact (WeierstrassCurve.zero_toEllipticCurveGeomIso_hom W₁).symm

private theorem pointsPullback_exactOrderScheme_universal {S : Scheme.{0}} {T : Over S}
    (E : EllipticCurveGeom S) (E' : EllipticCurveGeom T.left) (L : ℕ)
    {g : E'.carrier ⟶ E.carrier}
    (hg : IsPullback g E'.structureMap E.structureMap T.hom)
    (h0 : E'.zero ≫ g = T.hom ≫ E.zero)
    (Q : { P // E'.IsOfExactOrder P L })
    (hEM_zero : (E.baseChange (E.exactOrderScheme L).hom).zero ≫
      ((E.baseChangeIso (E.exactOrderScheme L).hom).hom ≫ pullback.fst _ _) =
      (E.exactOrderScheme L).hom ≫ E.zero) :
    let M := E.exactOrderScheme L
    let mOver : T ⟶ M :=
      EllipticCurveGeom.exactOrderPointsEquivOfIsPullback L hg h0 Q
    let EM := E.baseChange M.hom
    let hEM_pb := E.isPullback_baseChange M.hom
    let gM : E'.carrier ⟶ EM.carrier :=
      hEM_pb.lift g (E'.structureMap ≫ mOver.left)
        (by rw [Category.assoc, Over.w mOver]; exact hg.w)
    let hpbM : IsPullback gM E'.structureMap EM.structureMap mOver.left :=
      IsPullback.of_right (by simpa [gM, Over.w mOver] using hg) (hEM_pb.lift_snd _ _ _) hEM_pb
    let h0M : E'.zero ≫ gM = mOver.left ≫ EM.zero := by
      refine hEM_pb.hom_ext ?_ ?_
      · rw [Category.assoc, hEM_pb.lift_fst, h0, Category.assoc, hEM_zero,
          ← Category.assoc, Over.w mOver]
      · rw [Category.assoc, hEM_pb.lift_snd, ← Category.assoc, E'.zero_comp, Category.id_comp,
          Category.assoc, EM.zero_comp, Category.comp_id]
    EllipticCurveGeom.pointsPullback hpbM h0M
        ((EllipticCurveGeom.exactOrderPointsEquivOfIsPullback L hEM_pb hEM_zero).symm (𝟙 M)).1 =
      Q.1 := by
  intro M mOver EM hEM_pb gM hpbM h0M
  refine ((EllipticCurveGeom.eq_pointsPullback_iff hpbM h0M).mpr ?_).symm
  refine hEM_pb.hom_ext ?_ ?_
  · rw [Category.assoc, hEM_pb.lift_fst, Category.assoc]
    have h1 := EllipticCurveGeom.exactOrderPointsEquivOfIsPullback_symm_apply_left_comp
      (E := E) (E' := EM) (hg := hEM_pb) (h0 := hEM_zero) (𝟙 M)
    have h2 := EllipticCurveGeom.exactOrderPointsEquivOfIsPullback_apply_left_comp
      (E := E) (T := T) (E' := E') (hg := hg) (h0 := h0) Q
    simp only [Category.id_comp, EllipticCurveGeom.exactOrderSchemeι_left] at h1
    rw [h1]
    exact h2.symm
  · rw [Category.assoc, hEM_pb.lift_snd, ← Category.assoc,
      EllipticCurveGeom.left_comp_structureMap]
    simp only [Category.assoc, EllipticCurveGeom.left_comp_structureMap, Category.comp_id]
    exact Category.id_comp _

/-- Core finiteness engine: if `B` is a finite `R[X]`-algebra carrying an elliptic Weierstrass
curve `W` with `W.j = jB X` whose `j`-invariant surjects onto any algebraically closed char-`0`
`R`-algebra `K`, then `Y1CoordRing R L` is finite over `R[j]`. -/
private theorem ringHomFinite_y1JAlgHom_of_finiteCover {R B : Type} [CommRing R]
    [IsNoetherianRing R] [CommRing B] [Algebra R B] (fR : R →+* ℚ) (hfR : Function.Injective fR)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (jB : R[X] →ₐ[R] B) (hjB_fin : jB.toRingHom.Finite)
    (W : WeierstrassCurve B) [W.IsElliptic] (hWj : W.j = jB X)
    (hcover : ∀ (K : Type) [Field K] [Algebra R K] [IsAlgClosed K] [CharZero K]
      (j₀ : K), ∃ ψB : B →ₐ[R] K, ψB (jB X) = j₀) :
    (y1JAlgHom R L).toRingHom.Finite := by
  have : IsDomain (Y1CoordRing R L) := isDomain_y1CoordRing_of_injective_rat fR hfR L h4 hLR
  -- Step 1: Build the finite exact-order-`L` scheme `M` over `Spec B`.
  let EB : EllipticCurveGeom (Spec (.of B)) := WeierstrassCurve.toEllipticCurveGeom W
  let M : Over (Spec (.of B)) := EB.exactOrderScheme L
  have : IsFinite M.hom := EllipticCurveGeom.isFinite_exactOrderScheme_hom EB L
  have : IsAffine M.left := isAffine_of_isAffineHom M.hom
  let S : Type := Γ(M.left, ⊤)
  let bToS : B →+* S := M.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom
  have hBS_fin : bToS.Finite := by
    have hspec : IsFinite (Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ M.hom.appTop)) := by
      have heq : M.left.isoSpec.inv ≫ M.hom =
          Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ M.hom.appTop) := by
        rw [← cancel_mono (Spec (.of B)).isoSpec.hom, Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality M.hom
        change M.left.isoSpec.inv ≫ M.hom ≫ (Spec (.of B)).toSpecΓ = _
        rw [hnat, ← Category.assoc]
        have hinv : M.left.isoSpec.inv ≫ M.left.toSpecΓ = 𝟙 _ := M.left.isoSpec.inv_hom_id
        rw [hinv, Category.id_comp, Scheme.isoSpec_Spec_hom, ← Spec.map_comp,
          Iso.hom_inv_id_assoc]
      have h1 : IsFinite (M.left.isoSpec.inv ≫ M.hom) := inferInstance
      simpa [heq] using h1
    exact (IsFinite.SpecMap_iff _).mp hspec
  let rToB : R →+* B := algebraMap R B
  -- Step 2: Classify the tautological exact-order-`L` point on `EM = EB_M` into `Y₁(L)_R`.
  let EM : EllipticCurveGeom M.left := EB.baseChange M.hom
  have hEM_zero : EM.zero ≫ (EB.baseChangeIso M.hom).hom ≫ pullback.fst _ _ = M.hom ≫ EB.zero := by
    rw [← Category.assoc, EB.zero_baseChangeIso_hom, pullbackSection_fst]
  let PM_pair :=
    (EllipticCurveGeom.exactOrderPointsEquivOfIsPullback (E := EB) (E' := EM) L
      (EB.isPullback_baseChange M.hom) hEM_zero).symm (𝟙 M)
  have hLM : ∀ s : M.left, (L : M.left.residueField s) ≠ 0 := by
    intro s
    have hstr : M.left ⟶ Spec (.of R) := M.hom ≫ Spec.map (CommRingCat.ofHom rToB)
    let ev : R →+* M.left.residueField s :=
      ((Scheme.ΓSpecIso (.of (M.left.residueField s))).hom.hom.comp
        (M.left.fromSpecResidueField s ≫ hstr).appTop.hom).comp
          (Scheme.ΓSpecIso (.of R)).inv.hom
    have h2 : IsUnit ((L : ℕ) : M.left.residueField s) := by
      simpa only [map_natCast] using hLR.map ev
    exact h2.ne_zero
  have hPM_naive : EM.IsOfNaiveExactOrder PM_pair.1 L :=
    (EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hLM).mp PM_pair.2
  let Xobj : EllObj (Spec (.of R)) :=
    ⟨M.left, M.hom ≫ Spec.map (CommRingCat.ofHom rToB), EM⟩
  obtain ⟨k, hkP, -⟩ := EllObj.existsUnique_hom_yOne (B := Spec (.of R)) (X := Xobj) h4 hPM_naive
  let φ : Y1CoordRing R L →+* S := k.base.appTop.hom
  -- Show `φ` intertwines `y1JAlgHom R L` with `bToS ∘ jB`.
  have hφ_R : ∀ r : R, φ (algebraMap R (Y1CoordRing R L) r) = bToS (rToB r) := by
    intro r
    have hcomp : k.base ≫ (EllObj.yOne (Spec (.of R)) L).structureMap =
        M.hom ≫ Spec.map (CommRingCat.ofHom rToB) := k.base_structureMap
    have happ := congrArg (fun g ↦ g.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) hcomp
    have hnat : ((Spec.map (CommRingCat.ofHom rToB)).appTop.hom)
        ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
        (Scheme.ΓSpecIso (.of B)).inv.hom (rToB r) :=
      congrArg (fun g : CommRingCat.of R ⟶ _ ↦ g.hom r)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom rToB)).symm
    change (k.base.appTop.hom) (((EllObj.yOne (Spec (.of R)) L).structureMap.appTop.hom)
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
      (M.hom.appTop.hom) ((Scheme.ΓSpecIso (.of B)).inv.hom (rToB r))
    rw [← hnat]
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using happ
  have hφ_j : φ (y1JInvariant R L) = bToS (jB X) := by
    have hj_pb : k.base.appTop.hom (EllObj.yOne (Spec (.of R)) L).curve.j = EM.j :=
      EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total
    have hj_EM : EM.j = M.hom.appTop.hom EB.j := EllipticCurveGeom.j_baseChange EB M.hom
    have hj_EB : EB.j = (Scheme.ΓSpecIso (.of B)).inv.hom W.j :=
      WeierstrassCurve.j_toEllipticCurveGeom W
    rw [y1JInvariant_eq_j]
    change k.base.appTop.hom (EllObj.yOne (Spec (.of R)) L).curve.j =
      M.hom.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom (jB X))
    rw [hj_pb, hj_EM, hj_EB, hWj]
  have hφ_comp : φ.comp (y1JAlgHom R L).toRingHom = bToS.comp jB.toRingHom := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        y1JAlgHom, Polynomial.aeval_C, hφ_R r, rToB]
      rw [← Polynomial.algebraMap_eq, jB.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        y1JAlgHom, Polynomial.aeval_X, hφ_j]
  -- Step 3: Prove `φ` is injective via a single geometric generic point `K`.
  have hφ_inj : Function.Injective φ := by
    let F := FractionRing (Y1CoordRing R L)
    let K := AlgebraicClosure F
    let ι : Y1CoordRing R L →+* K :=
      (algebraMap F K).comp (algebraMap (Y1CoordRing R L) F)
    have hι_inj : Function.Injective ι :=
      (algebraMap F K).injective.comp (IsFractionRing.injective (Y1CoordRing R L) F)
    let _ : Algebra R K := (ι.comp (algebraMap R (Y1CoordRing R L))).toAlgebra
    have : CharZero (Y1CoordRing R L) := by
      refine charZero_of_injective_algebraMap (R := ℤ) fun a b h ↦ ?_
      have h1 := congrArg (y1CoordRingMap fR L h4) h
      have h2 := congrArg (y1CoordRingMap (algebraMap ℚ ℂ) L h4) h1
      have h3 := congrArg (y1ComplexPoint L h4 ⟨Complex.I, by simp⟩) h2
      simp only [eq_intCast, map_intCast] at h3
      exact Int.cast_injective h3
    have : CharZero F := charZero_of_injective_algebraMap (R := ℤ) fun a b h ↦ by
      have h1 : algebraMap (Y1CoordRing R L) F (a : Y1CoordRing R L) =
          algebraMap (Y1CoordRing R L) F (b : Y1CoordRing R L) := by
        simpa only [eq_intCast, map_intCast] using h
      exact Int.cast_injective (IsFractionRing.injective (Y1CoordRing R L) F h1)
    have : CharZero K := charZero_of_injective_algebraMap (R := ℤ) fun a b h ↦ by
      have h1 : algebraMap F K (a : F) = algebraMap F K (b : F) := by
        simpa only [eq_intCast, map_intCast] using h
      exact Int.cast_injective ((algebraMap F K).injective h1)
    obtain ⟨ψB, hψB_j⟩ := hcover K (ι (y1JInvariant R L))
    let WK : WeierstrassCurve K := W.map ψB.toRingHom
    have : WK.IsElliptic := inferInstance
    let yOneObj : EllObj (Spec (.of R)) := EllObj.yOne (Spec (.of R)) L
    have : IsAffine yOneObj.base := isAffine_yOne_of_isUnit R L hLR
    let ιSpec : Spec (.of K) ⟶ yOneObj.base :=
      Spec.map (CommRingCat.ofHom ι) ≫ yOneObj.base.isoSpec.inv
    let KObj : EllObj (Spec (.of R)) :=
      ⟨Spec (.of K), ιSpec ≫ yOneObj.structureMap, yOneObj.curve.baseChange ιSpec⟩
    let yOne_bc : KObj ⟶ yOneObj := yOneObj.baseChangeFunctorHom (Over.mk ιSpec)
    let Pι : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (yOneObj.curve.baseChange ιSpec).structureMap :=
      EllipticCurveGeom.pointsPullback (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
        (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
        (EllObj.universalTatePoint (Spec (.of R)))
    have hPι_naive : (yOneObj.curve.baseChange ιSpec).IsOfNaiveExactOrder Pι L := by
      have hα := (ModuliProblem.naiveLevelEquiv KObj
        ((ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv yOne_bc)).2
      have hval := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 yOne_bc
      exact (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp hα) |>
        fun h ↦ by rwa [hval] at h
    -- Identify `yOneObj.curve.baseChange ιSpec` with `toEllipticCurveGeom EK`.
    let utMap : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* Y1CoordRing R L :=
      (((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd).appTop.hom).comp
        (Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv.hom
    let uMap : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* K := ι.comp utMap
    let EK : WeierstrassCurve K := WeierstrassCurve.UniversalTate.curveULift.{0}.map uMap
    have : EK.IsElliptic := inferInstance
    have hιSpec_ut : ιSpec ≫ (EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd =
        Spec.map (CommRingCat.ofHom uMap) := by
      have hspec : yOneObj.base.isoSpec.inv ≫
          ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd) =
          Spec.map (CommRingCat.ofHom utMap) := by
        rw [← cancel_mono (Spec (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).isoSpec.hom,
          Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality
          ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd)
        change yOneObj.base.isoSpec.inv ≫
            ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd) ≫
            (Spec _).toSpecΓ = _
        rw [hnat, ← Category.assoc]
        change (yOneObj.base.isoSpec.inv ≫ yOneObj.base.isoSpec.hom) ≫ _ = _
        rw [yOneObj.base.isoSpec.inv_hom_id, Category.id_comp,
          Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
        congr 1
        change ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd).appTop =
          (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫
            ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd).appTop
        rw [Iso.hom_inv_id_assoc]
      rw [show ιSpec = Spec.map (CommRingCat.ofHom ι) ≫ yOneObj.base.isoSpec.inv from rfl,
        Category.assoc, hspec, ← Spec.map_comp]
      rfl
    have hyOne_bc_base : yOne_bc.base = ιSpec :=
      EllObj.baseChangeFunctorHom_base (Over.mk ιSpec)
    have hbase_ut : (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd =
        Spec.map (CommRingCat.ofHom uMap) := by
      rw [EllObj.comp_base, hyOne_bc_base, Category.assoc]
      exact hιSpec_ut
    have hpb_Eι_UT : IsPullback
        ((yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).total ≫
          EllObj.prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0})
        (yOneObj.curve.baseChange ιSpec).structureMap UniversalTate.curveGeom.{0}.structureMap
        (Spec.map (CommRingCat.ofHom uMap)) := by
      have h1 := (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
      have h2 := EllObj.isPullback_prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0}
      have h3 := h1.paste_horiz h2
      rwa [hbase_ut] at h3
    have h0_Eι_UT : (yOneObj.curve.baseChange ιSpec).zero ≫
          ((yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).total ≫
          EllObj.prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0}) =
        Spec.map (CommRingCat.ofHom uMap) ≫ UniversalTate.curveGeom.{0}.zero := by
      rw [← Category.assoc, (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).zero_total,
        Category.assoc, EllObj.zero_prodCurveProj, ← Category.assoc, hbase_ut]
    have hpb_EK_UT : IsPullback
        ((WeierstrassCurve.toEllipticCurveGeomIso EK).hom ≫
          WeierstrassCurve.UniversalTate.curveULift.{0}.projModelBaseChange uMap ≫
          (WeierstrassCurve.toEllipticCurveGeomIso
            WeierstrassCurve.UniversalTate.curveULift.{0}).inv)
        (WeierstrassCurve.toEllipticCurveGeom EK).structureMap
        UniversalTate.curveGeom.{0}.structureMap
        (Spec.map (CommRingCat.ofHom uMap)) :=
      isPullback_toEllipticCurveGeom_map WeierstrassCurve.UniversalTate.curveULift.{0} uMap
    have h0_EK_UT : (WeierstrassCurve.toEllipticCurveGeom EK).zero ≫
        ((WeierstrassCurve.toEllipticCurveGeomIso EK).hom ≫
          WeierstrassCurve.UniversalTate.curveULift.{0}.projModelBaseChange uMap ≫
          (WeierstrassCurve.toEllipticCurveGeomIso
            WeierstrassCurve.UniversalTate.curveULift.{0}).inv) =
        Spec.map (CommRingCat.ofHom uMap) ≫ UniversalTate.curveGeom.{0}.zero :=
      zero_toEllipticCurveGeom_map WeierstrassCurve.UniversalTate.curveULift.{0} uMap
    let isoEιEK : (yOneObj.curve.baseChange ιSpec).carrier ≅
        (WeierstrassCurve.toEllipticCurveGeom EK).carrier :=
      hpb_Eι_UT.isoIsPullback _ _ hpb_EK_UT
    have hisoEιEK_str : isoEιEK.hom ≫ (WeierstrassCurve.toEllipticCurveGeom EK).structureMap =
        (yOneObj.curve.baseChange ιSpec).structureMap :=
      hpb_Eι_UT.isoIsPullback_hom_snd _ _ hpb_EK_UT
    have hisoEιEK_zero : (yOneObj.curve.baseChange ιSpec).zero ≫ isoEιEK.hom =
        (WeierstrassCurve.toEllipticCurveGeom EK).zero := by
      refine hpb_EK_UT.hom_ext ?_ ?_
      · rw [Category.assoc]
        have hfst : isoEιEK.hom ≫
            ((WeierstrassCurve.toEllipticCurveGeomIso EK).hom ≫
              WeierstrassCurve.UniversalTate.curveULift.{0}.projModelBaseChange uMap ≫
              (WeierstrassCurve.toEllipticCurveGeomIso
                WeierstrassCurve.UniversalTate.curveULift.{0}).inv) =
            (yOne_bc ≫ EllObj.yOneι (Spec (.of R)) L).total ≫
              EllObj.prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0} :=
          hpb_Eι_UT.isoIsPullback_hom_fst _ _ hpb_EK_UT
        rw [hfst, h0_Eι_UT, h0_EK_UT]
      · rw [Category.assoc, hisoEιEK_str, (yOneObj.curve.baseChange ιSpec).zero_comp,
          (WeierstrassCurve.toEllipticCurveGeom EK).zero_comp]
    -- Compare `j`-invariants of `EK` and `WK` and obtain `C • EK = WK`.
    have hEK_j : EK.j = ι (y1JInvariant R L) := by
      have h1 : EK.j = uMap WeierstrassCurve.UniversalTate.curveULift.{0}.j :=
        WeierstrassCurve.map_j (W := WeierstrassCurve.UniversalTate.curveULift.{0}) uMap
      have hpb_yOne_UT := (EllObj.yOneι (Spec (.of R)) L).isPullback.paste_horiz
        (EllObj.isPullback_prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0})
      have h0_yOne_UT : yOneObj.curve.zero ≫
          ((EllObj.yOneι (Spec (.of R)) L).total ≫
            EllObj.prodCurveProj (Spec (.of R)) UniversalTate.curveGeom.{0}) =
          ((EllObj.yOneι (Spec (.of R)) L).base ≫ Limits.prod.snd) ≫
            UniversalTate.curveGeom.{0}.zero := by
        rw [← Category.assoc, (EllObj.yOneι (Spec (.of R)) L).zero_total, Category.assoc,
          EllObj.zero_prodCurveProj, Category.assoc]
      have hj_ut := EllipticCurveGeom.appTop_j_of_isPullback hpb_yOne_UT h0_yOne_UT
      rw [WeierstrassCurve.j_toEllipticCurveGeom] at hj_ut
      have hut : utMap WeierstrassCurve.UniversalTate.curveULift.{0}.j = y1JInvariant R L := by
        simpa [utMap, y1JInvariant_eq_j] using hj_ut
      rw [h1]
      change ι (utMap WeierstrassCurve.UniversalTate.curveULift.{0}.j) = _
      rw [hut]
    have hWK_j : WK.j = EK.j := by
      rw [hEK_j, ← hψB_j, ← hWj]
      exact WeierstrassCurve.map_j (W := W) ψB.toRingHom
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E := EK) (E' := WK) hWK_j.symm
    let isoWKEK : (WeierstrassCurve.toEllipticCurveGeom WK).carrier ≅
        (WeierstrassCurve.toEllipticCurveGeom EK).carrier :=
      variableChangeEllipticIso C hC
    have hisoWKEK_str : isoWKEK.hom ≫ (WeierstrassCurve.toEllipticCurveGeom EK).structureMap =
        (WeierstrassCurve.toEllipticCurveGeom WK).structureMap :=
      variableChangeEllipticIso_hom_str C hC
    have hisoWKEK_zero : (WeierstrassCurve.toEllipticCurveGeom WK).zero ≫ isoWKEK.hom =
        (WeierstrassCurve.toEllipticCurveGeom EK).zero :=
      variableChangeEllipticIso_zero C hC
    let isoWKEι : (WeierstrassCurve.toEllipticCurveGeom WK).carrier ≅
        (yOneObj.curve.baseChange ιSpec).carrier :=
      isoWKEK ≪≫ isoEιEK.symm
    have hisoWKEι_str : isoWKEι.hom ≫ (yOneObj.curve.baseChange ιSpec).structureMap =
        (WeierstrassCurve.toEllipticCurveGeom WK).structureMap := by
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hisoEιEK_str, Iso.inv_hom_id_assoc,
        hisoWKEK_str]
    have hisoWKEι_zero : (WeierstrassCurve.toEllipticCurveGeom WK).zero ≫ isoWKEι.hom =
        (yOneObj.curve.baseChange ιSpec).zero := by
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hisoWKEK_zero, ← hisoEιEK_zero,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hpb_WKEι : IsPullback isoWKEι.hom (WeierstrassCurve.toEllipticCurveGeom WK).structureMap
        (yOneObj.curve.baseChange ιSpec).structureMap (𝟙 (Spec (.of K))) :=
      IsPullback.of_horiz_isIso ⟨by simp [hisoWKEι_str]⟩
    -- Pull `Pι` to `toEllipticCurveGeom WK`.
    let Q_WK : 𝟙_ (Over (Spec (.of K))) ⟶
        Over.mk (WeierstrassCurve.toEllipticCurveGeom WK).structureMap :=
      EllipticCurveGeom.pointsPullback hpb_WKEι (by simpa using hisoWKEι_zero) Pι
    have hQ_WK_naive : (WeierstrassCurve.toEllipticCurveGeom WK).IsOfNaiveExactOrder Q_WK L :=
      hPι_naive.pointsPullback hpb_WKEι (by simpa using hisoWKEι_zero)
    have hQ_WK : (WeierstrassCurve.toEllipticCurveGeom WK).IsOfExactOrder Q_WK L :=
      hQ_WK_naive.isOfExactOrder fun s ↦ by
        have hKunit : IsUnit (L : K) :=
          isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
        let ev : K →+* (Spec (.of K)).residueField s :=
          ((Scheme.ΓSpecIso (.of ((Spec (.of K)).residueField s))).hom.hom.comp
            ((Spec (.of K)).fromSpecResidueField s).appTop.hom).comp
              (Scheme.ΓSpecIso (.of K)).inv.hom
        have hS : IsUnit ((L : ℕ) : (Spec (.of K)).residueField s) := by
          simpa only [map_natCast] using hKunit.map ev
        exact hS.ne_zero
    -- Classify `(WK, Q_WK)` into `M = EB.exactOrderScheme L`.
    have hpb_WK_EB : IsPullback
        ((WeierstrassCurve.toEllipticCurveGeomIso WK).hom ≫
          W.projModelBaseChange ψB.toRingHom ≫
          (WeierstrassCurve.toEllipticCurveGeomIso W).inv)
        (WeierstrassCurve.toEllipticCurveGeom WK).structureMap EB.structureMap
        (Spec.map (CommRingCat.ofHom ψB.toRingHom)) :=
      isPullback_toEllipticCurveGeom_map W ψB.toRingHom
    have h0_WK_EB : (WeierstrassCurve.toEllipticCurveGeom WK).zero ≫
        ((WeierstrassCurve.toEllipticCurveGeomIso WK).hom ≫
          W.projModelBaseChange ψB.toRingHom ≫
          (WeierstrassCurve.toEllipticCurveGeomIso W).inv) =
        Spec.map (CommRingCat.ofHom ψB.toRingHom) ≫ EB.zero :=
      zero_toEllipticCurveGeom_map W ψB.toRingHom
    let mOver : Over.mk (Spec.map (CommRingCat.ofHom ψB.toRingHom)) ⟶ M :=
      EllipticCurveGeom.exactOrderPointsEquivOfIsPullback L hpb_WK_EB h0_WK_EB ⟨Q_WK, hQ_WK⟩
    -- Lift `hpb_WK_EB` to a pullback square `toEllipticCurveGeom WK ⟶ EM` over `mOver.left`.
    have hEM_pb := EB.isPullback_baseChange M.hom
    let g_M : (WeierstrassCurve.toEllipticCurveGeom WK).carrier ⟶ EM.carrier :=
      hEM_pb.lift
        ((WeierstrassCurve.toEllipticCurveGeomIso WK).hom ≫ W.projModelBaseChange ψB.toRingHom ≫
          (WeierstrassCurve.toEllipticCurveGeomIso W).inv)
        ((WeierstrassCurve.toEllipticCurveGeom WK).structureMap ≫ mOver.left)
        (by
          conv_rhs => rw [Category.assoc, Over.w mOver]
          exact hpb_WK_EB.w)
    have hpb_WK_EM : IsPullback g_M (WeierstrassCurve.toEllipticCurveGeom WK).structureMap
        EM.structureMap mOver.left :=
      IsPullback.of_right (by simpa [g_M, Over.w mOver] using hpb_WK_EB)
        (hEM_pb.lift_snd _ _ _) hEM_pb
    have h0_WK_EM :
        (WeierstrassCurve.toEllipticCurveGeom WK).zero ≫ g_M = mOver.left ≫ EM.zero := by
      refine hEM_pb.hom_ext ?_ ?_
      · rw [Category.assoc, hEM_pb.lift_fst, h0_WK_EB, Category.assoc, hEM_zero,
          ← Category.assoc, Over.w mOver]
        rfl
      · rw [Category.assoc, hEM_pb.lift_snd, ← Category.assoc,
          (WeierstrassCurve.toEllipticCurveGeom WK).zero_comp, Category.id_comp,
          Category.assoc, EM.zero_comp, Category.comp_id]
    have hQ_pull : EllipticCurveGeom.pointsPullback hpb_WK_EM h0_WK_EM PM_pair.1 = Q_WK :=
      pointsPullback_exactOrderScheme_universal
        (T := Over.mk (Spec.map (CommRingCat.ofHom ψB.toRingHom)))
        EB (WeierstrassCurve.toEllipticCurveGeom WK) L hpb_WK_EB h0_WK_EB ⟨Q_WK, hQ_WK⟩ hEM_zero
    -- Assemble the `EllObj (Spec R)` arrows and apply `existsUnique_hom_yOne`.
    have hιSpec_str : ιSpec ≫ yOneObj.structureMap =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
      have h1 : yOneObj.base.isoSpec.inv ≫ yOneObj.structureMap =
          Spec.map (CommRingCat.ofHom (algebraMap R (Y1CoordRing R L))) := by
        rw [← cancel_mono (Spec (.of R)).isoSpec.hom, Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality yOneObj.structureMap
        change yOneObj.base.isoSpec.inv ≫ yOneObj.structureMap ≫ (Spec (.of R)).toSpecΓ = _
        rw [hnat, ← Category.assoc]
        change (yOneObj.base.isoSpec.inv ≫ yOneObj.base.isoSpec.hom) ≫ _ = _
        rw [yOneObj.base.isoSpec.inv_hom_id, Category.id_comp,
          Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
        congr 1
        change yOneObj.structureMap.appTop = (Scheme.ΓSpecIso (.of R)).hom ≫
          (Scheme.ΓSpecIso (.of R)).inv ≫ yOneObj.structureMap.appTop
        rw [Iso.hom_inv_id_assoc]
      rw [show ιSpec = Spec.map (CommRingCat.ofHom ι) ≫ yOneObj.base.isoSpec.inv from rfl,
        Category.assoc, h1, ← Spec.map_comp]; rfl
    have hmOver_str : mOver.left ≫ Xobj.structureMap = KObj.structureMap := by
      change mOver.left ≫ M.hom ≫ Spec.map (CommRingCat.ofHom rToB) = ιSpec ≫ yOneObj.structureMap
      rw [hιSpec_str, ← Category.assoc, Over.w mOver]
      change Spec.map (CommRingCat.ofHom ψB.toRingHom) ≫ Spec.map (CommRingCat.ofHom rToB) = _
      rw [← Spec.map_comp]; congr 1; ext r; exact ψB.commutes r
    let WKObj : EllObj (Spec (.of R)) :=
      ⟨Spec (.of K), KObj.structureMap, WeierstrassCurve.toEllipticCurveGeom WK⟩
    let eEll : KObj ⟶ WKObj :=
      { base := 𝟙 _, base_structureMap := Category.id_comp _, total := isoWKEι.inv
        isPullback := IsPullback.of_horiz_isIso ⟨by
          rw [Category.comp_id, ← hisoWKEι_str, Iso.inv_hom_id_assoc]⟩
        zero_total := by
          rw [Category.id_comp, ← hisoWKEι_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
    let mEll : WKObj ⟶ Xobj :=
      { base := mOver.left, base_structureMap := hmOver_str, total := g_M
        isPullback := hpb_WK_EM, zero_total := h0_WK_EM }
    have huniq := (EllObj.existsUnique_hom_yOne (B := Spec (.of R)) (X := KObj) h4 hPι_naive).unique
      (y₁ := eEll ≫ mEll ≫ k) (y₂ := yOne_bc)
      (by
        have hcomp1 : EllipticCurveGeom.pointsPullback
            ((eEll ≫ mEll ≫ k) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
            ((eEll ≫ mEll ≫ k) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
            (EllObj.universalTatePoint (Spec (.of R))) =
          EllipticCurveGeom.pointsPullback eEll.isPullback eEll.zero_total
            (EllipticCurveGeom.pointsPullback mEll.isPullback mEll.zero_total
              (EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
                (k ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
                (EllObj.universalTatePoint (Spec (.of R))))) := by
          symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
          have h1 := EllipticCurveGeom.pointsPullback_left_comp eEll.isPullback eEll.zero_total
            (EllipticCurveGeom.pointsPullback mEll.isPullback mEll.zero_total
              (EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
                (k ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
                (EllObj.universalTatePoint (Spec (.of R)))))
          have h2 := EllipticCurveGeom.pointsPullback_left_comp mEll.isPullback mEll.zero_total
            (EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
              (k ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
              (EllObj.universalTatePoint (Spec (.of R))))
          have h3 := EllipticCurveGeom.pointsPullback_left_comp
            (k ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
            (k ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
            (EllObj.universalTatePoint (Spec (.of R)))
          simp only [EllObj.comp_total, EllObj.comp_base, Category.assoc] at h3 ⊢
          rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (g := mEll.total), h2,
            Category.assoc, h3]
        rw [hcomp1, hkP, show EllipticCurveGeom.pointsPullback mEll.isPullback mEll.zero_total
            PM_pair.1 = Q_WK from hQ_pull]
        symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
        have hQ := EllipticCurveGeom.pointsPullback_left_comp hpb_WKEι
          (by simpa using hisoWKEι_zero) Pι
        change Pι.left ≫ isoWKEι.inv = 𝟙 _ ≫ Q_WK.left
        rw [Category.id_comp, Iso.comp_inv_eq]
        exact (Category.id_comp Pι.left).symm.trans hQ.symm)
      rfl
    have hbase_eq : mOver.left ≫ k.base = ιSpec := by
      simpa [eEll, mEll, hyOne_bc_base, EllObj.comp_base, Category.id_comp] using
        congrArg EllObj.Hom.base huniq
    let ψM : S →+* K := (Scheme.ΓSpecIso (.of K)).hom.hom.comp mOver.left.appTop.hom
    have hcomp_eq : ψM.comp φ = ι := by
      ext x
      have happ := congrArg (fun g ↦ (Scheme.ΓSpecIso (.of K)).hom.hom (g.appTop.hom x)) hbase_eq
      have hlhs : (Scheme.ΓSpecIso (.of K)).hom.hom ((mOver.left ≫ k.base).appTop.hom x) =
          ψM (φ x) := by rw [Scheme.Hom.comp_appTop]; rfl
      rw [RingHom.comp_apply, ← hlhs, happ]
      have hinv : yOneObj.base.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(yOneObj.base, ⊤)).inv := by
        have h1 : yOneObj.base.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(yOneObj.base, ⊤)).hom :=
          Scheme.toSpecΓ_appTop _
        have h2 : yOneObj.base.isoSpec.inv.appTop ≫ yOneObj.base.isoSpec.hom.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
        rw [h1] at h2
        rw [← Category.comp_id yOneObj.base.isoSpec.inv.appTop,
          ← (Scheme.ΓSpecIso Γ(yOneObj.base, ⊤)).hom_inv_id, ← Category.assoc, h2, Category.id_comp]
      change (Scheme.ΓSpecIso (.of K)).hom.hom
        ((Spec.map (CommRingCat.ofHom ι)).appTop.hom (yOneObj.base.isoSpec.inv.appTop.hom x)) = ι x
      rw [hinv]
      have hnat' : (Spec.map (CommRingCat.ofHom ι)).appTop.hom
          ((Scheme.ΓSpecIso Γ(yOneObj.base, ⊤)).inv.hom x) =
          (Scheme.ΓSpecIso (.of K)).inv.hom (ι x) :=
        (congrArg (fun g : CommRingCat.of (Y1CoordRing R L) ⟶ _ ↦ g.hom x)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ι))).symm
      rw [hnat']
      exact congrArg (fun g : CommRingCat.of K ⟶ _ ↦ g.hom (ι x))
        (Scheme.ΓSpecIso (.of K)).inv_hom_id
    intro x y hxy
    exact hι_inj (by simpa [← RingHom.comp_apply, hcomp_eq] using congrArg ψM hxy)
  -- Step 4: Since `R[X]` is Noetherian and `S` is finite over `R[X]`, `Y1CoordRing R L` is finite.
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  have hRS_fin : (bToS.comp jB.toRingHom).Finite := hBS_fin.comp hjB_fin
  rw [← hφ_comp] at hRS_fin
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
  let _ : Algebra R[X] S := (φ.comp (y1JAlgHom R L).toRingHom).toAlgebra
  have : Module.Finite R[X] S := hRS_fin
  let φLin : Y1CoordRing R L →ₗ[R[X]] S :=
    { toFun := φ, map_add' := map_add φ, map_smul' := fun p x ↦ map_mul φ (y1JAlgHom R L p) x }
  have : Module.Finite R[X] (LinearMap.range φLin) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φLin))
  exact Module.Finite.equiv (LinearEquiv.ofInjective φLin hφ_inj).symm

/-- Linear rescaling automorphism `X ↦ c * X` of `R[X]` for a unit `c : R`. -/
private noncomputable def polyScaleEquiv {R : Type} [CommRing R] (c : R) (hc : IsUnit c) :
    R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (C c * X)) (Polynomial.aeval (C (↑hc.unit⁻¹ : R) * X))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, ← mul_assoc]
      rw [Polynomial.algebraMap_eq, ← C_mul, hc.val_inv_mul, map_one, one_mul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, ← mul_assoc]
      rw [Polynomial.algebraMap_eq, ← C_mul, hc.mul_val_inv, map_one, one_mul])

/-- Finiteness of `Y₁(L)` over `R[j]` whenever `R ↪ ℚ` is Noetherian and `2` and `L ≥ 4` are
invertible in `R`, proved via the degree-`6` Legendre cover `LegendreRing R`. -/
theorem ringHomFinite_y1JAlgHom_of_isUnit_two {R : Type} [CommRing R] [IsNoetherianRing R]
    (fR : R →+* ℚ) (hfR : Function.Injective fR) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (h2R : IsUnit (2 : R)) :
    (y1JAlgHom R L).toRingHom.Finite := by
  let _ : Invertible (2 : R) := h2R.invertible
  have h256 : IsUnit (256 : R) := by
    rw [show (256 : R) = 2 ^ 8 by norm_num]
    exact h2R.pow 8
  let scale := polyScaleEquiv (256 : R) h256
  let jB : R[X] →ₐ[R] LegendreRing R :=
    ((Algebra.ofId R[X] (LegendreRing R)).restrictScalars R).comp scale.toAlgHom
  have hjB_fin : jB.toRingHom.Finite := by
    have h1 : (algebraMap R[X] (LegendreRing R)).Finite :=
      RingHom.finite_algebraMap.mpr inferInstance
    exact h1.comp (ringHomFinite_of_surjective scale.toRingHom scale.surjective)
  have hjB_eq : jB X = 256 * algebraMap R[X] (LegendreRing R) X := by
    change algebraMap R[X] (LegendreRing R) (Polynomial.aeval (C (256 : R) * X) X) = _
    rw [aeval_X, map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X],
      map_ofNat]
  have hjB_X : (freyCurve (1 : LegendreRing R) (-LegendreRing.lambda R)).j = jB X := by
    rw [LegendreRing.freyCurve_one_neg_lambda_j, hjB_eq]
  refine ringHomFinite_y1JAlgHom_of_finiteCover fR hfR L h4 hLR jB hjB_fin
    (freyCurve (1 : LegendreRing R) (-LegendreRing.lambda R)) hjB_X ?_
  intro K _ _ _ _ j₀
  let P : K[X] := (X ^ 2 - X + 1) ^ 3 - C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2)
  have hP_monic : P.Monic := by
    unfold P
    have h1 : ((X ^ 2 - X + 1 : K[X]) ^ 3).Monic := by
      refine Monic.pow ?_ 3
      rw [sub_add_eq_add_sub]
      have hX2 : (X ^ 2 + 1 : K[X]).Monic := (monic_X_pow 2).add_of_left (by compute_degree!)
      exact hX2.sub_of_left (by
        have hdeg2 : (X ^ 2 + 1 : K[X]).natDegree = 2 := by compute_degree!
        rw [degree_eq_natDegree hX2.ne_zero, hdeg2, degree_X]
        decide)
    have hdeg1 : ((X ^ 2 - X + 1 : K[X]) ^ 3).natDegree = 6 := by compute_degree!
    have hdeg2 : (C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2 : K[X])).degree <
        ((X ^ 2 - X + 1 : K[X]) ^ 3).degree := by
      have hle : (C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2 : K[X])).degree ≤ 4 := by
        calc (C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2 : K[X])).degree
            ≤ (C (j₀ / 256)).degree + (X ^ 2 * (X - 1) ^ 2 : K[X]).degree := degree_mul_le _ _
          _ ≤ 0 + 4 := add_le_add degree_C_le (by compute_degree!)
          _ = 4 := zero_add 4
      have heq6 : ((X ^ 2 - X + 1 : K[X]) ^ 3).degree = 6 := by
        rw [degree_eq_natDegree h1.ne_zero, hdeg1]; rfl
      rw [heq6]
      exact lt_of_le_of_lt hle (by decide)
    exact h1.sub_of_left hdeg2
  have hP_deg : P.degree ≠ 0 := by
    have hdeg : P.natDegree = 6 := by
      have h1 : ((X ^ 2 - X + 1 : K[X]) ^ 3).natDegree = 6 := by compute_degree!
      have h2 : (C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2 : K[X])).natDegree ≤ 4 := by
        calc (C (j₀ / 256) * (X ^ 2 * (X - 1) ^ 2 : K[X])).natDegree
            ≤ (C (j₀ / 256)).natDegree + (X ^ 2 * (X - 1) ^ 2 : K[X]).natDegree := natDegree_mul_le
          _ ≤ 0 + 4 := Nat.add_le_add (natDegree_C _).le (by compute_degree!)
          _ = 4 := Nat.zero_add 4
      unfold P
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
    rw [degree_eq_natDegree hP_monic.ne_zero, hdeg]
    decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root P hP_deg
  have hl_eq : (l ^ 2 - l + 1) ^ 3 = j₀ / 256 * (l * (l - 1)) ^ 2 := by
    have h0 : P.eval l = 0 := hl
    simp only [P, eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_C] at h0
    linear_combination h0
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl_eq
  have hl1 : l - 1 ≠ 0 := by
    intro h
    have heq : l = 1 := sub_eq_zero.mp h
    subst heq
    simp at hl_eq
  let ψB : LegendreRing R →ₐ[R] K :=
    LegendreRing.lift l (isUnit_iff_ne_zero.mpr hl0) (isUnit_iff_ne_zero.mpr hl1)
  refine ⟨ψB, ?_⟩
  have hX : ψB (algebraMap R[X] (LegendreRing R) X) = j₀ / 256 := by
    have hmul := LegendreRing.map_algebraMap_X_mul ψB
    dsimp only [ψB] at hmul ⊢
    rw [LegendreRing.lift_lambda] at hmul
    have hne : (l * (l - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hl0 hl1)
    apply mul_right_cancel₀ hne
    exact hmul.trans hl_eq
  rw [hjB_eq, map_mul, map_ofNat, hX]
  field_simp

/-- Finiteness of `Y₁(L)` over `R[j]` whenever `R ↪ ℚ` is Noetherian and `3` and `L ≥ 4` are
invertible in `R`, proved via the degree-`12` level-three cover `LevelThreeRing R`. -/
theorem ringHomFinite_y1JAlgHom_of_isUnit_three {R : Type} [CommRing R] [IsNoetherianRing R]
    (fR : R →+* ℚ) (hfR : Function.Injective fR) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (h3R : IsUnit (3 : R)) :
    (y1JAlgHom R L).toRingHom.Finite := by
  have h27 : IsUnit (27 : R) := by
    rw [show (27 : R) = 3 ^ 3 by norm_num]
    exact h3R.pow 3
  let scale := polyScaleEquiv (27 : R) h27
  let jB : R[X] →ₐ[R] LevelThreeRing R :=
    ((Algebra.ofId R[X] (LevelThreeRing R)).restrictScalars R).comp scale.toAlgHom
  have hjB_fin : jB.toRingHom.Finite := by
    have h1 : (algebraMap R[X] (LevelThreeRing R)).Finite :=
      RingHom.finite_algebraMap.mpr inferInstance
    exact h1.comp (ringHomFinite_of_surjective scale.toRingHom scale.surjective)
  let W : WeierstrassCurve (LevelThreeRing R) :=
    WeierstrassCurve.levelThreeNormalForm (LevelThreeRing.mu R)
  have : W.IsElliptic :=
    (WeierstrassCurve.isElliptic_levelThreeNormalForm_iff (LevelThreeRing.mu R)).mpr
      ⟨by simpa only [map_ofNat] using h3R.map (algebraMap R (LevelThreeRing R)),
        LevelThreeRing.isUnit_mu_pow_three_sub_one R h3R⟩
  have hjB_eq : jB X = 27 * algebraMap R[X] (LevelThreeRing R) X := by
    change algebraMap R[X] (LevelThreeRing R) (Polynomial.aeval (C (27 : R) * X) X) = _
    rw [aeval_X, map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X],
      map_ofNat]
  have hjB_X : W.j = jB X := by
    rw [hjB_eq, WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ']
    simp only [W, WeierstrassCurve.levelThreeNormalForm_c₄, WeierstrassCurve.levelThreeNormalForm_Δ]
    linear_combination 729 * LevelThreeRing.mu_pow_three_mul_mu_pow_three_add_eight_pow_three R
  refine ringHomFinite_y1JAlgHom_of_finiteCover fR hfR L h4 hLR jB hjB_fin W hjB_X ?_
  intro K _ _ _ _ j₀
  let P : K[X] := X ^ 3 * (X ^ 3 + 8) ^ 3 - C (j₀ / 27) * (X ^ 3 - 1) ^ 3
  have hP_monic : P.Monic := by
    unfold P
    have h1 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : K[X]).Monic :=
      (monic_X_pow 3).mul (Monic.pow ((monic_X_pow 3).add_of_left (by compute_degree!)) 3)
    have hdeg1 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : K[X]).natDegree = 12 := by compute_degree!
    have hdeg2 : (C (j₀ / 27) * (X ^ 3 - 1) ^ 3 : K[X]).degree <
        (X ^ 3 * (X ^ 3 + 8) ^ 3 : K[X]).degree := by
      have hle : (C (j₀ / 27) * (X ^ 3 - 1) ^ 3 : K[X]).degree ≤ 9 := by
        calc (C (j₀ / 27) * (X ^ 3 - 1) ^ 3 : K[X]).degree
            ≤ (C (j₀ / 27)).degree + ((X ^ 3 - 1 : K[X]) ^ 3).degree := degree_mul_le _ _
          _ ≤ 0 + 9 := add_le_add degree_C_le (by compute_degree!)
          _ = 9 := zero_add 9
      have heq12 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : K[X]).degree = 12 := by
        rw [degree_eq_natDegree h1.ne_zero, hdeg1]; rfl
      rw [heq12]
      exact lt_of_le_of_lt hle (by decide)
    exact h1.sub_of_left hdeg2
  have hP_deg : P.degree ≠ 0 := by
    have hdeg : P.natDegree = 12 := by
      have h1 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : K[X]).natDegree = 12 := by compute_degree!
      have h2 : (C (j₀ / 27) * (X ^ 3 - 1) ^ 3 : K[X]).natDegree ≤ 9 := by
        calc (C (j₀ / 27) * (X ^ 3 - 1) ^ 3 : K[X]).natDegree
            ≤ (C (j₀ / 27)).natDegree + ((X ^ 3 - 1 : K[X]) ^ 3).natDegree := natDegree_mul_le
          _ ≤ 0 + 9 := Nat.add_le_add (natDegree_C _).le (by compute_degree!)
          _ = 9 := Nat.zero_add 9
      unfold P
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
    rw [degree_eq_natDegree hP_monic.ne_zero, hdeg]
    decide
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hP_deg
  have hμ_eq : μ ^ 3 * (μ ^ 3 + 8) ^ 3 = j₀ / 27 * (μ ^ 3 - 1) ^ 3 := by
    have h0 : P.eval μ = 0 := hμ
    simp only [P, eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_C,
      eval_ofNat] at h0
    linear_combination h0
  have hμ1 : μ ^ 3 - 1 ≠ 0 := by
    intro h
    have hμ3 : μ ^ 3 = 1 := sub_eq_zero.mp h
    rw [hμ3] at hμ_eq
    norm_num at hμ_eq
  let ψB : LevelThreeRing R →ₐ[R] K :=
    LevelThreeRing.lift μ (isUnit_iff_ne_zero.mpr hμ1)
  refine ⟨ψB, ?_⟩
  have hX : ψB (algebraMap R[X] (LevelThreeRing R) X) = j₀ / 27 := by
    have hmul := LevelThreeRing.map_algebraMap_X_mul ψB.toRingHom
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hmul
    dsimp only [ψB] at hmul ⊢
    rw [LevelThreeRing.lift_mu] at hmul
    have hne : (μ ^ 3 - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hμ1
    apply mul_right_cancel₀ hne
    exact hmul.trans hμ_eq
  rw [hjB_eq, map_mul, map_ofNat, hX]
  field_simp

/-- `Y1CoordRing ℚ L` (`4 ≤ L`) is a finite module over `ℚ[j]`. -/
theorem ringHomFinite_y1JAlgHom_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1JAlgHom ℚ L).toRingHom.Finite :=
  ringHomFinite_y1JAlgHom_of_isUnit_two (RingHom.id ℚ) Function.injective_id L h4
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))
    (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- For any field `K` embedding into `ℂ`, `Y1CoordRing K L` (`4 ≤ L`) is finite over `K[j]`. -/
theorem ringHomFinite_y1JAlgHom_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : (y1JAlgHom K L).toRingHom.Finite := by
  have : CharZero K := charZero_of_injective_algebraMap (R := ℤ) fun a b h ↦ by
    have h1 := congrArg φ h
    simp only [eq_intCast, map_intCast] at h1
    exact Int.cast_injective h1
  let _ : Algebra ℚ K := (algebraMap ℚ K).toAlgebra
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hfinℚ : (y1JAlgHom ℚ L).toRingHom.Finite := ringHomFinite_y1JAlgHom_rat L h4
  let e : K ⊗[ℚ] Y1CoordRing ℚ L ≃ₐ[K] Y1CoordRing K L :=
    y1CoordRingBaseChangeEquiv ℚ K L h4 hLℚ
  let _ : Algebra ℚ[X] (Y1CoordRing ℚ L) := (y1JAlgHom ℚ L).toRingHom.toAlgebra
  have : Module.Finite ℚ[X] (Y1CoordRing ℚ L) := hfinℚ
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℚ[X]) (M := Y1CoordRing ℚ L)
  let _ : Algebra K[X] (Y1CoordRing K L) := (y1JAlgHom K L).toRingHom.toAlgebra
  refine Module.Finite.of_fg_top (Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨n, fun i ↦ y1CoordRingMap (algebraMap ℚ K) L h4 (s i), ?_⟩)
  rw [eq_top_iff]
  intro y _
  obtain ⟨t, rfl⟩ := e.surjective y
  induction t using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add]
    exact Submodule.add_mem _ (hx₁ trivial) (hx₂ trivial)
  | tmul c a =>
    have ha : a ∈ Submodule.span ℚ[X] (Set.range s) := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun a _ ↦ e (c ⊗ₜ[ℚ] a) ∈
        Submodule.span K[X] (Set.range fun i ↦ y1CoordRingMap (algebraMap ℚ K) L h4 (s i)))
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      have h1 : e (c ⊗ₜ[ℚ] s i) =
          (C c : K[X]) • y1CoordRingMap (algebraMap ℚ K) L h4 (s i) := by
        rw [y1CoordRingBaseChangeEquiv_tmul ℚ K L h4 hLℚ c (s i)]
        change algebraMap K (Y1CoordRing K L) c * _ = y1JAlgHom K L (C c) * _
        simp [y1JAlgHom]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ hx₁ hx₂
    · intro p x _ hx
      have hsm : e (c ⊗ₜ[ℚ] (p • x)) = (p.map (algebraMap ℚ K)) • e (c ⊗ₜ[ℚ] x) := by
        have hmul : c ⊗ₜ[ℚ] (y1JAlgHom ℚ L p * x) =
            (1 ⊗ₜ[ℚ] y1JAlgHom ℚ L p) * (c ⊗ₜ[ℚ] x) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        change e (c ⊗ₜ[ℚ] (y1JAlgHom ℚ L p * x)) = y1JAlgHom K L (p.map (algebraMap ℚ K)) * _
        rw [hmul, map_mul, y1CoordRingBaseChangeEquiv_tmul ℚ K L h4 hLℚ 1, map_one, one_mul]
        have hcomp := DFunLike.congr_fun
          (y1CoordRingMap_comp_y1JAlgHom (algebraMap ℚ K) L h4) p
        simpa [y1JAlgHom] using congrArg (· * e (c ⊗ₜ[ℚ] x)) hcomp
      rw [hsm]
      exact Submodule.smul_mem _ _ hx

/-- For any field `K` embedding into `ℂ`, `Y1FunctionField K L` (`4 ≤ L`) is an algebraic
function field of one variable over `K` (`TauCeti.IsFunctionField K (Y1FunctionField K L)`). -/
theorem isFunctionField_y1FunctionField_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    TauCeti.IsFunctionField K (Y1FunctionField K L) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  let jF : Y1FunctionField K L :=
    algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L)
  have hj_trans : Transcendental K jF := by
    intro ⟨P, hP_ne, hP_eval⟩
    apply transcendental_y1JInvariant_of_ringHom_complex φ L h4
    refine ⟨P, hP_ne, IsFractionRing.injective (Y1CoordRing K L) (Y1FunctionField K L) ?_⟩
    rw [map_zero]
    have h1 : algebraMap (Y1CoordRing K L) (Y1FunctionField K L)
        (Polynomial.aeval (y1JInvariant K L) P) = Polynomial.aeval jF P := by
      simpa [jF] using (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom K (Y1CoordRing K L) (Y1FunctionField K L))
        (y1JInvariant K L) P).symm
    exact h1.trans hP_eval
  let jToF : K[X] →+* K⟮jF⟯ :=
    (Polynomial.aeval (⟨jF, IntermediateField.mem_adjoin_simple_self K jF⟩ : K⟮jF⟯)).toRingHom
  have hjToF_comp : (algebraMap K⟮jF⟯ (Y1FunctionField K L)).comp jToF =
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp (y1JAlgHom K L).toRingHom := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp [jToF, y1JAlgHom,
        IsScalarTower.algebraMap_apply K (Y1CoordRing K L) (Y1FunctionField K L)]
    · simp [jToF, y1JAlgHom, jF]
  obtain ⟨n, s, hs_span, hs_int⟩ :
      ∃ (n : ℕ) (s : Fin n → Y1CoordRing K L),
        (∀ a : Y1CoordRing K L, ∃ c : Fin n → K[X], a = ∑ i, y1JAlgHom K L (c i) * s i) ∧
        ∀ i : Fin n, IsIntegral K⟮jF⟯
          (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (s i)) := by
    let _ : Algebra K[X] (Y1CoordRing K L) := (y1JAlgHom K L).toRingHom.toAlgebra
    have : Module.Finite K[X] (Y1CoordRing K L) :=
      ringHomFinite_y1JAlgHom_of_ringHom_complex φ L h4
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K[X]) (M := Y1CoordRing K L)
    refine ⟨n, s, fun a ↦ ?_, fun i ↦ ?_⟩
    · have ha : a ∈ Submodule.span K[X] (Set.range s) := by rw [hs]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at ha
      obtain ⟨c, hc⟩ := ha
      exact ⟨c, hc.symm⟩
    · obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) (s i)
      refine ⟨P.map jToF, hP_monic.map jToF, ?_⟩
      rw [Polynomial.eval₂_map, hjToF_comp, ← Polynomial.hom_eval₂]
      change algebraMap (Y1CoordRing K L) (Y1FunctionField K L)
        (Polynomial.eval₂ (algebraMap K[X] (Y1CoordRing K L)) (s i) P) = 0
      rw [hP_eval, map_zero]
  let S : Set (Y1FunctionField K L) :=
    Set.range fun i : Fin n ↦ algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (s i)
  let E : IntermediateField K⟮jF⟯ (Y1FunctionField K L) := IntermediateField.adjoin K⟮jF⟯ S
  have : Finite S := Set.finite_range _
  have : FiniteDimensional K⟮jF⟯ E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hs_int i)
  have hE_ring : ∀ a : Y1CoordRing K L,
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) a ∈ E := by
    intro a
    obtain ⟨c, rfl⟩ := hs_span a
    rw [map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul]
    have hc_mem : algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L (c i)) ∈ E := by
      have h : algebraMap K⟮jF⟯ (Y1FunctionField K L) (jToF (c i)) =
          algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L (c i)) :=
        RingHom.congr_fun hjToF_comp (c i)
      rw [← h]
      exact E.algebraMap_mem (jToF (c i))
    exact mul_mem hc_mem (IntermediateField.subset_adjoin K⟮jF⟯ S ⟨i, rfl⟩)
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K L) z
    exact div_mem (hE_ring a) (hE_ring b)
  have : FiniteDimensional K⟮jF⟯ (Y1FunctionField K L) :=
    Module.Finite.equiv ((IntermediateField.equivOfEq hE_top).trans
      IntermediateField.topEquiv).toLinearEquiv
  exact TauCeti.IsFunctionField.of_finiteDimensional_adjoin hj_trans

/-- `Y1FunctionField ℚ L` (`4 ≤ L`) is an algebraic function field of one variable over `ℚ`. -/
theorem isFunctionField_y1FunctionField_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    TauCeti.IsFunctionField ℚ (Y1FunctionField ℚ L) :=
  isFunctionField_y1FunctionField_of_ringHom_complex (algebraMap ℚ ℂ) L h4

/-- Helper: `Localization.Away (d : R)[X]` is the localization of `R[X]` away from `(d : R[X])`
whenever `R →+* Localization.Away (d : R)` is injective. -/
private theorem isLocalization_away_poly_nat {R : Type} [CommRing R] (d : ℕ)
    (hinj : Function.Injective (algebraMap R (Localization.Away (d : R)))) :
    let _ : Algebra R[X] (Localization.Away (d : R))[X] :=
      (Polynomial.mapRingHom (algebraMap R (Localization.Away (d : R)))).toAlgebra
    IsLocalization.Away (d : R[X]) (Localization.Away (d : R))[X] := by
  let Rd := Localization.Away (d : R)
  let _ : Algebra R[X] Rd[X] := (Polynomial.mapRingHom (algebraMap R Rd)).toAlgebra
  have hdRd : IsUnit (d : Rd) := by
    simpa only [map_natCast] using (IsLocalization.Away.algebraMap_isUnit (S := Rd) (d : R))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit ((Polynomial.mapRingHom (algebraMap R Rd)) ((d : R[X]) ^ n))
    rw [map_pow, map_natCast]
    exact (hdRd.map (Polynomial.C : Rd →+* Rd[X])).pow n
  · intro p
    have hclear : ∀ s : Finset ℕ, ∃ N : ℕ, ∀ i ∈ s,
        ∃ a : R, algebraMap R Rd a = p.coeff i * (d : Rd) ^ N := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | insert j s _ ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨⟨a_j, ⟨val, n_j, hnj⟩⟩, ha_j⟩ :=
          IsLocalization.surj (Submonoid.powers (d : R)) (p.coeff j)
        have ha_j' : p.coeff j * (d : Rd) ^ n_j = algebraMap R Rd a_j := by
          dsimp only at ha_j
          rw [← hnj, map_pow, map_natCast] at ha_j
          exact ha_j
        refine ⟨N₁ + n_j, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · refine ⟨a_j * (d : R) ^ N₁, ?_⟩
          rw [map_mul, map_pow, map_natCast, ← ha_j', pow_add]
          ring
        · obtain ⟨a_i, ha_i⟩ := hN₁ i his
          refine ⟨a_i * (d : R) ^ n_j, ?_⟩
          rw [map_mul, map_pow, map_natCast, ha_i, pow_add]
          ring
    obtain ⟨N, hN⟩ := hclear p.support
    choose a ha using fun i : ℕ ↦
      if h : i ∈ p.support then hN i h
      else ⟨0, by simp [Polynomial.notMem_support_iff.mp h]⟩
    let q : R[X] := ∑ i ∈ p.support, Polynomial.monomial i (a i)
    refine ⟨(q, ⟨(d : R[X]) ^ N, N, rfl⟩), ?_⟩
    ext i
    change (p * (Polynomial.mapRingHom (algebraMap R Rd)) ((d : R[X]) ^ N)).coeff i =
      (q.map (algebraMap R Rd)).coeff i
    rw [map_pow, map_natCast, ← map_natCast Polynomial.C d, ← map_pow Polynomial.C,
      Polynomial.coeff_mul_C, Polynomial.coeff_map]
    have hq_coeff : q.coeff i = ∑ j ∈ p.support, (Polynomial.monomial j (a j)).coeff i :=
      map_sum (Polynomial.lcoeff R i) _ _
    rw [hq_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with hi
    · simpa [hi] using (ha i).symm
    · rw [Polynomial.notMem_support_iff.mp hi, zero_mul, map_zero]
  · intro p₁ p₂ hp
    have heq : p₁ = p₂ := Polynomial.map_injective (algebraMap R Rd) hinj hp
    exact ⟨⟨1, 0, pow_zero _⟩, by rw [heq]⟩

/-- Helper: `Y1CoordRing (Localization.Away (d : R)) L` is the localization of `Y1CoordRing R L`
away from `y1JAlgHom R L (d : R[X])`. -/
private theorem isLocalization_away_y1CoordRing_nat {R : Type} [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (d : ℕ)
    (hinj : Function.Injective (algebraMap R (Localization.Away (d : R)))) :
    let _ : Algebra (Y1CoordRing R L) (Y1CoordRing (Localization.Away (d : R)) L) :=
      (y1CoordRingMap (algebraMap R (Localization.Away (d : R))) L h4).toAlgebra
    IsLocalization.Away (y1JAlgHom R L (d : R[X]))
      (Y1CoordRing (Localization.Away (d : R)) L) := by
  let Rd := Localization.Away (d : R)
  let _ : Algebra (Y1CoordRing R L) (Y1CoordRing Rd L) :=
    (y1CoordRingMap (algebraMap R Rd) L h4).toAlgebra
  have hdRd : IsUnit (d : Rd) := by
    simpa only [map_natCast] using (IsLocalization.Away.algebraMap_isUnit (S := Rd) (d : R))
  have h_eq : y1JAlgHom R L (d : R[X]) = algebraMap R (Y1CoordRing R L) (d : R) := by
    simp [y1JAlgHom]
  rw [h_eq]
  let e := y1CoordRingBaseChangeEquiv R Rd L h4 hLR
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (y1CoordRingMap (algebraMap R Rd) L h4
      ((algebraMap R (Y1CoordRing R L) (d : R)) ^ n))
    rw [map_pow, y1CoordRingMap_algebraMap, map_natCast]
    exact (hdRd.map (algebraMap Rd (Y1CoordRing Rd L))).pow n
  · intro y
    obtain ⟨t, rfl⟩ := e.surjective y
    have hclear : ∀ t : Rd ⊗[R] Y1CoordRing R L,
        ∃ (a : Y1CoordRing R L) (N : ℕ),
          e t * y1CoordRingMap (algebraMap R Rd) L h4
            ((algebraMap R (Y1CoordRing R L) (d : R)) ^ N) =
            y1CoordRingMap (algebraMap R Rd) L h4 a := by
      intro t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ ih₁ ih₂ =>
        obtain ⟨a₁, N₁, h₁⟩ := ih₁
        obtain ⟨a₂, N₂, h₂⟩ := ih₂
        refine ⟨a₁ * (algebraMap R (Y1CoordRing R L) (d : R)) ^ N₂ +
            a₂ * (algebraMap R (Y1CoordRing R L) (d : R)) ^ N₁, N₁ + N₂, ?_⟩
        rw [map_add, add_mul, pow_add, map_mul, ← mul_assoc, h₁,
          mul_comm (y1CoordRingMap _ _ _ ((algebraMap R _ (d : R)) ^ N₁)),
          ← mul_assoc, h₂, map_add, map_mul, map_mul]
      | tmul c x =>
        obtain ⟨⟨r₀, ⟨_, n₀, hn₀⟩⟩, hr₀⟩ :=
          IsLocalization.surj (Submonoid.powers (d : R)) c
        refine ⟨algebraMap R (Y1CoordRing R L) r₀ * x, n₀, ?_⟩
        rw [y1CoordRingBaseChangeEquiv_tmul, map_pow, y1CoordRingMap_algebraMap,
          map_mul, y1CoordRingMap_algebraMap, ← map_pow (algebraMap Rd (Y1CoordRing Rd L)),
          mul_right_comm, ← map_mul (algebraMap Rd (Y1CoordRing Rd L))]
        congr 2
        simpa [← hn₀, map_pow] using hr₀
    obtain ⟨a, N, ha⟩ := hclear t
    exact ⟨(a, ⟨(algebraMap R (Y1CoordRing R L) (d : R)) ^ N, N, rfl⟩), ha⟩
  · intro x₁ x₂ hx
    have heq : x₁ = x₂ :=
      injective_y1CoordRingMap_of_flat_injective (algebraMap R Rd) hinj L h4 hLR hx
    exact ⟨⟨1, 0, pow_zero _⟩, by rw [heq]⟩

private theorem ringHomFinite_awayMap_of_isLocalization {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] (f : A →+* B) (r : A)
    (g₁ : A →+* A') (g₂ : B →+* B') (f' : A' →+* B')
    (h1 : let _ : Algebra A A' := g₁.toAlgebra; IsLocalization.Away r A')
    (h2 : let _ : Algebra B B' := g₂.toAlgebra; IsLocalization.Away (f r) B')
    (hcomm : g₂.comp f = f'.comp g₁) (hf' : f'.Finite) : (Localization.awayMap f r).Finite := by
  let e₁ : Localization.Away r ≃+* A' :=
    let _ : Algebra A A' := g₁.toAlgebra
    (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) A').toRingEquiv
  let e₂ : Localization.Away (f r) ≃+* B' :=
    let _ : Algebra B B' := g₂.toAlgebra
    (IsLocalization.algEquiv (Submonoid.powers (f r)) (Localization.Away (f r)) B').toRingEquiv
  have he₁ (a : A) : e₁ (algebraMap A (Localization.Away r) a) = g₁ a :=
    let _ : Algebra A A' := g₁.toAlgebra
    (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) A').commutes a
  have he₂ (b : B) : e₂ (algebraMap B (Localization.Away (f r)) b) = g₂ b :=
    let _ : Algebra B B' := g₂.toAlgebra
    (IsLocalization.algEquiv (Submonoid.powers (f r)) (Localization.Away (f r)) B').commutes b
  have hsq : e₂.toRingHom.comp (Localization.awayMap f r) = f'.comp e₁.toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map,
      IsLocalization.map_eq]
    change e₂ (algebraMap B (Localization.Away (f r)) (f a)) =
      f' (e₁ (algebraMap A (Localization.Away r) a))
    rw [he₂, he₁]
    exact RingHom.congr_fun hcomm a
  have hcomp_fin : (f'.comp e₁.toRingHom).Finite :=
    hf'.comp (ringHomFinite_of_surjective e₁.toRingHom e₁.surjective)
  have hfin2 : (e₂.symm.toRingHom.comp (e₂.toRingHom.comp (Localization.awayMap f r))).Finite := by
    rw [hsq]
    exact (ringHomFinite_of_surjective e₂.symm.toRingHom e₂.symm.surjective).comp hcomp_fin
  have hid : e₂.symm.toRingHom.comp (e₂.toRingHom.comp (Localization.awayMap f r)) =
      Localization.awayMap f r := RingHom.ext fun x ↦ e₂.symm_apply_apply _
  rwa [hid] at hfin2

private theorem localizationAway_lift_injective {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) (r : R) (hr : IsUnit (g r)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away r) r hr) := by
  let f := IsLocalization.Away.lift (S := Localization.Away r) r hr
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) y
  have hspec (c : R) (u : Submonoid.powers r) :
      f (IsLocalization.mk' (Localization.Away r) c u) * g u = g c := by
    have h := congrArg f (IsLocalization.mk'_spec (Localization.Away r) c u)
    rwa [map_mul, IsLocalization.Away.lift_eq r hr u, IsLocalization.Away.lift_eq r hr c] at h
  have heq : g (a * (t : R)) = g (b * (s : R)) := by
    simp only [map_mul]; rw [← hspec a s, ← hspec b t, mul_right_comm, hxy, mul_right_comm]
  exact IsLocalization.mk'_eq_of_eq (hg (by rw [mul_comm (t : R), heq, mul_comm]))

private theorem algebraMap_localizationAway_injective {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) (r : R) (hr : IsUnit (g r)) :
    Function.Injective (algebraMap R (Localization.Away r)) := by
  refine Function.Injective.of_comp
    (f := IsLocalization.Away.lift (S := Localization.Away r) r hr) ?_
  have hc : (IsLocalization.Away.lift (S := Localization.Away r) r hr) ∘
      algebraMap R (Localization.Away r) = g :=
    funext fun a ↦ IsLocalization.Away.lift_eq r hr a
  rwa [hc]

/-- Zariski descent of finiteness from `{D(2), D(3)}`: `Y1CoordRing (Localization.Away (L : ℤ)) L`
(`4 ≤ L`) is a finite module over `ℤ[1/L][j]`. -/
theorem ringHomFinite_y1JAlgHom_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1JAlgHom (Localization.Away (L : ℤ)) L).toRingHom.Finite := by
  let R := Localization.Away (L : ℤ)
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using (IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ))
  have hspan : Ideal.span ({(2 : R[X]), (3 : R[X])} : Set R[X]) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hsub := Ideal.sub_mem (Ideal.span ({(2 : R[X]), (3 : R[X])} : Set R[X]))
      (Ideal.subset_span (by simp : (3 : R[X]) ∈ _)) (Ideal.subset_span (by simp : (2 : R[X]) ∈ _))
    norm_num at hsub; exact hsub
  refine RingHom.finite_ofLocalizationSpan (R := R[X]) (S := Y1CoordRing R L)
    (y1JAlgHom R L).toRingHom {(2 : R[X]), (3 : R[X])} hspan ?_
  rintro ⟨r, hr⟩
  have hcase : ∀ (d : ℕ) (hd : r = (d : R[X])) (hd_ne : d ≠ 0)
      (hfin_d : ∀ (Rd : Type) [CommRing Rd] [IsNoetherianRing Rd]
        (fRd : Rd →+* ℚ) (_ : Function.Injective fRd),
        IsUnit (L : Rd) → IsUnit (d : Rd) → (y1JAlgHom Rd L).toRingHom.Finite),
      (Localization.awayMap (y1JAlgHom R L).toRingHom r).Finite := by
    intro d hd hd_ne hfin_d; subst hd
    let Rd := Localization.Away (d : R)
    have : NeZero d := ⟨hd_ne⟩
    have : IsNoetherianRing R :=
      IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) R inferInstance
    have : IsNoetherianRing Rd :=
      IsLocalization.isNoetherianRing (Submonoid.powers (d : R)) Rd inferInstance
    have hdℚ : IsUnit (localizationAwayIntToRat L (d : R)) := by
      rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd_ne)
    let fRd : Rd →+* ℚ := IsLocalization.Away.lift (d : R) hdℚ
    have hfRd : Function.Injective fRd :=
      localizationAway_lift_injective (localizationAwayIntToRat L)
        (localizationAwayIntToRat_injective L) (d : R) hdℚ
    have hRRd_inj : Function.Injective (algebraMap R Rd) :=
      algebraMap_localizationAway_injective (localizationAwayIntToRat L)
        (localizationAwayIntToRat_injective L) (d : R) hdℚ
    have hLRd : IsUnit (L : Rd) := by simpa only [map_natCast] using hLR.map (algebraMap R Rd)
    have hdRd : IsUnit (d : Rd) := by
      simpa only [map_natCast] using (IsLocalization.Away.algebraMap_isUnit (S := Rd) (d : R))
    refine ringHomFinite_awayMap_of_isLocalization (y1JAlgHom R L).toRingHom (d : R[X])
      (Polynomial.mapRingHom (algebraMap R Rd)) (y1CoordRingMap (algebraMap R Rd) L h4)
      (y1JAlgHom Rd L).toRingHom (isLocalization_away_poly_nat d hRRd_inj)
      (isLocalization_away_y1CoordRing_nat L h4 hLR d hRRd_inj)
      (y1CoordRingMap_comp_y1JAlgHom (algebraMap R Rd) L h4) (hfin_d Rd fRd hfRd hLRd hdRd)
  rcases hr with rfl | rfl
  · exact hcase 2 rfl (by norm_num) fun Rd _ _ fRd hfRd hLRd h2Rd ↦
      ringHomFinite_y1JAlgHom_of_isUnit_two fRd hfRd L h4 hLRd h2Rd
  · exact hcase 3 rfl (by norm_num) fun Rd _ _ fRd hfRd hLRd h3Rd ↦
      ringHomFinite_y1JAlgHom_of_isUnit_three fRd hfRd L h4 hLRd h3Rd

end FinitenessOverJLine

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
