module

public import PaperLib.AlgebraicGeometry.FiniteEtale.TorusNormalDomain

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero

/-!
# One-Dimensional Tame Classification on `𝔾ₘ¹` via Hurwitz and Riemann–Roch

Over an algebraically closed field `K`, every nonempty curve-tested tame finite étale covering of
the one-dimensional torus `𝔾ₘ¹ = Spec K[T, T⁻¹]` is dominated by a tame Kummer power covering
`T ↦ T^d` (`IsTameIndex (ringChar K) d`).

The proof is completely unconditional under standard Lean axioms:
1. Identify `LaurentPolynomial K` with the overlap holomorphy ring `𝒪_{X, X⁻¹} ⊆ RatFunc K` of
   the two-chart projective line `ℙ¹_K` (`laurentEquivOverlapHolomorphyRing`).
2. For a finite separable extension `F / RatFunc K` whose normalization
   `B₀ = integralClosure K[T, T⁻¹] F` is a tame finite étale covering of `Spec K[T, T⁻¹]`:
   - `F / RatFunc K` is unramified at every place `P ≠ 0, ∞` (by étaleness of `B₀ / K[T, T⁻¹]`);
   - `F / RatFunc K` is tamely ramified at `0` and `∞` (by curve-testing `IsTameFiniteEtaleCover`
     against the two-chart projective line `ℙ¹_K`);
   - by `TauCeti.hurwitz_genus_formula_ratFunc` and the fundamental identity
     `TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable`,
     `2g - 2 = -2d + (d - r₀) + (d - r_∞) = -(r₀ + r_∞)`, forcing `g = 0`, `r₀ = r_∞ = 1`,
     `e(Q₀ ∣ 0) = e(Q_∞ ∣ ∞) = d`, and `IsTameIndex (ringChar K) d`;
   - by Riemann's theorem and degree-zero principality, `Q₀ - Q_∞ = div(t)` for some `t ∈ Fˣ`,
     so `t^d / X ∈ Kˣ`; extracting a `d`-th root in `K` yields `u ∈ B₀ˣ` with `u^d = X`,
     `F = K(u)`, and `B₀ = K[u, u⁻¹] ≃ₐ[K] K[T, T⁻¹]`.

## Main results

* `AlgebraicGeometry.FiniteEtale.laurentEquivOverlapHolomorphyRing`,
  `AlgebraicGeometry.FiniteEtale.laurentToRatFunc`,
  `AlgebraicGeometry.FiniteEtale.isFractionRing_laurentToRatFunc`: identification of `K[T, T⁻¹]`
  with the overlap holomorphy ring of `ℙ¹_K` and fraction field `RatFunc K`.
* `AlgebraicGeometry.FiniteEtale.exists_laurentPow_hom_of_isTameFiniteEtaleCover_domain`:
  1-dimensional tame classification for connected normal finite étale domains over `K[T, T⁻¹]`.
* `AlgebraicGeometry.FiniteEtale.exists_laurentPow_lift_of_isTameFiniteEtaleCover`:
  1-dimensional tame classification for arbitrary surjective tame finite étale covers of
  `Spec (LaurentPolynomial K)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open TauCeti.AlgebraicGeometry
open scoped LaurentPolynomial

universe u

namespace AlgebraicGeometry.FiniteEtale

section OneDimClassification

/-- The overlap set of places of `RatFunc K` where both `X` and `X⁻¹` are integral (i.e. all places
other than `0` and `∞`). -/
abbrev overlapPlaces (K : Type u) [Field K] : Set (TauCeti.Place K (RatFunc K)) :=
  {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers} ∩
    {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K)⁻¹ ∈ P.integers}

/-- Equivalence between `LaurentPolynomial K` and the overlap holomorphy ring
`𝒪_{X, X⁻¹} ⊆ RatFunc K` of the two-chart projective line `ℙ¹_K`. -/
noncomputable def laurentEquivOverlapHolomorphyRing (K : Type u) [Field K] :
    LaurentPolynomial K ≃ₐ[K] TauCeti.holomorphyRing (overlapPlaces K) := by
  let S := {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers}
  let T := overlapPlaces K
  let ePoly : Polynomial K ≃ₐ[K] TauCeti.holomorphyRing S :=
    twoChartModel.polynomialChartEquivRatFunc K
  let xS : TauCeti.holomorphyRing S := ePoly Polynomial.X
  have hxS_val : (xS : RatFunc K) = RatFunc.X := by
    change (ePoly Polynomial.X : RatFunc K) = RatFunc.X
    rw [twoChartModel.coe_polynomialChartEquivRatFunc_apply, RatFunc.algebraMap_X]
  let incl : TauCeti.holomorphyRing S →ₐ[K] TauCeti.holomorphyRing T :=
    twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
  let : Algebra (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T) := incl.toRingHom.toAlgebra
  have : IsScalarTower (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T) (RatFunc K) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have hlocT : IsLocalization.Away xS (TauCeti.holomorphyRing T) := by
    have hT_eq : T = S ∩ {P : TauCeti.Place K (RatFunc K) | (xS : RatFunc K)⁻¹ ∈ P.integers} := by
      simp [T, overlapPlaces, S, hxS_val]
    exact TauCeti.isLocalization_away_holomorphyRing_inter (TauCeti.IsFunctionField.ratFunc K)
      xS (hxS_val ▸ RatFunc.X_ne_zero) hT_eq
  let : Algebra (Polynomial K) (TauCeti.holomorphyRing T) :=
    ((algebraMap (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T)).comp
      ePoly.toRingEquiv.toRingHom).toAlgebra
  have hlocPoly : IsLocalization (Submonoid.powers (Polynomial.X : Polynomial K))
      (TauCeti.holomorphyRing T) := by
    have hmap : (Submonoid.powers xS).map ePoly.symm.toRingEquiv =
        Submonoid.powers (Polynomial.X : Polynomial K) := by
      ext p
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff, xS]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp⟩
      · rintro ⟨n, rfl⟩
        exact ⟨ePoly Polynomial.X ^ n, ⟨n, rfl⟩, by simp⟩
    have hbase := IsLocalization.isLocalization_of_base_ringEquiv
      (Submonoid.powers xS) (TauCeti.holomorphyRing T) ePoly.symm.toRingEquiv
    rw [hmap] at hbase
    exact hbase
  let eRing : LaurentPolynomial K ≃+* TauCeti.holomorphyRing T :=
    (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial K))
      (LaurentPolynomial K) (TauCeti.holomorphyRing T)).toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ ?_
  have hc : algebraMap K (LaurentPolynomial K) c =
      algebraMap (Polynomial K) (LaurentPolynomial K) (Polynomial.C c) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]; rfl
  rw [hc]
  have hcomm := (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial K))
    (LaurentPolynomial K) (TauCeti.holomorphyRing T)).commutes (Polynomial.C c)
  change eRing (algebraMap (Polynomial K) (LaurentPolynomial K) (Polynomial.C c)) = _
  rw [show eRing (algebraMap (Polynomial K) (LaurentPolynomial K) (Polynomial.C c)) =
    algebraMap (Polynomial K) (TauCeti.holomorphyRing T) (Polynomial.C c) from hcomm]
  apply Subtype.ext
  change (incl (ePoly (Polynomial.C c)) : RatFunc K) = algebraMap K (RatFunc K) c
  have hval : (incl (ePoly (Polynomial.C c)) : RatFunc K) = (ePoly (Polynomial.C c) : RatFunc K) :=
    rfl
  rw [hval, twoChartModel.coe_polynomialChartEquivRatFunc_apply, RatFunc.algebraMap_C]
  rfl

@[simp]
theorem coe_laurentEquivOverlapHolomorphyRing_toLaurent (K : Type u) [Field K] (p : Polynomial K) :
    ((laurentEquivOverlapHolomorphyRing K p.toLaurent :
      TauCeti.holomorphyRing (overlapPlaces K)) : RatFunc K) =
      algebraMap (Polynomial K) (RatFunc K) p := by
  let S := {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers}
  let T := overlapPlaces K
  let ePoly : Polynomial K ≃ₐ[K] TauCeti.holomorphyRing S :=
    twoChartModel.polynomialChartEquivRatFunc K
  let xS : TauCeti.holomorphyRing S := ePoly Polynomial.X
  have hxS_val : (xS : RatFunc K) = RatFunc.X := by
    change (ePoly Polynomial.X : RatFunc K) = RatFunc.X
    rw [twoChartModel.coe_polynomialChartEquivRatFunc_apply, RatFunc.algebraMap_X]
  let incl : TauCeti.holomorphyRing S →ₐ[K] TauCeti.holomorphyRing T :=
    twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
  let : Algebra (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T) := incl.toRingHom.toAlgebra
  have : IsScalarTower (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T) (RatFunc K) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have hlocT : IsLocalization.Away xS (TauCeti.holomorphyRing T) := by
    have hT_eq : T = S ∩ {P : TauCeti.Place K (RatFunc K) | (xS : RatFunc K)⁻¹ ∈ P.integers} := by
      simp [T, overlapPlaces, S, hxS_val]
    exact TauCeti.isLocalization_away_holomorphyRing_inter (TauCeti.IsFunctionField.ratFunc K)
      xS (hxS_val ▸ RatFunc.X_ne_zero) hT_eq
  let : Algebra (Polynomial K) (TauCeti.holomorphyRing T) :=
    ((algebraMap (TauCeti.holomorphyRing S) (TauCeti.holomorphyRing T)).comp
      ePoly.toRingEquiv.toRingHom).toAlgebra
  have hlocPoly : IsLocalization (Submonoid.powers (Polynomial.X : Polynomial K))
      (TauCeti.holomorphyRing T) := by
    have hmap : (Submonoid.powers xS).map ePoly.symm.toRingEquiv =
        Submonoid.powers (Polynomial.X : Polynomial K) := by
      ext q
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff, xS]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp⟩
      · rintro ⟨n, rfl⟩; exact ⟨ePoly Polynomial.X ^ n, ⟨n, rfl⟩, by simp⟩
    have hbase := IsLocalization.isLocalization_of_base_ringEquiv
      (Submonoid.powers xS) (TauCeti.holomorphyRing T) ePoly.symm.toRingEquiv
    rw [hmap] at hbase; exact hbase
  have hmap : laurentEquivOverlapHolomorphyRing K
      (algebraMap (Polynomial K) (LaurentPolynomial K) p) = incl (ePoly p) := by
    change (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial K))
      (LaurentPolynomial K) (TauCeti.holomorphyRing T))
        (algebraMap (Polynomial K) (LaurentPolynomial K) p) = _
    exact (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial K))
      (LaurentPolynomial K) (TauCeti.holomorphyRing T)).commutes p
  rw [LaurentPolynomial.algebraMap_eq_toLaurent] at hmap
  rw [hmap]
  exact twoChartModel.coe_polynomialChartEquivRatFunc_apply K p

@[simp]
theorem coe_laurentEquivOverlapHolomorphyRing_T_one (K : Type u) [Field K] :
    ((laurentEquivOverlapHolomorphyRing K (LaurentPolynomial.T 1) :
      TauCeti.holomorphyRing (overlapPlaces K)) : RatFunc K) = RatFunc.X := by
  have h := coe_laurentEquivOverlapHolomorphyRing_toLaurent K Polynomial.X
  simpa only [Polynomial.toLaurent_X, RatFunc.algebraMap_X] using h

/-- Canonical `K`-algebra embedding `LaurentPolynomial K →ₐ[K] RatFunc K` identifying `RatFunc K`
as the fraction field of `LaurentPolynomial K`. -/
noncomputable def laurentToRatFunc (K : Type u) [Field K] : LaurentPolynomial K →ₐ[K] RatFunc K :=
  (Subalgebra.val _).comp (laurentEquivOverlapHolomorphyRing K).toAlgHom

theorem laurentToRatFunc_T_one (K : Type u) [Field K] :
    laurentToRatFunc K (LaurentPolynomial.T 1) = RatFunc.X :=
  coe_laurentEquivOverlapHolomorphyRing_T_one K

theorem laurentToRatFunc_toLaurent (K : Type u) [Field K] (p : Polynomial K) :
    laurentToRatFunc K p.toLaurent = algebraMap (Polynomial K) (RatFunc K) p :=
  coe_laurentEquivOverlapHolomorphyRing_toLaurent K p

theorem isFractionRing_laurentToRatFunc (K : Type u) [Field K] :
    let _ : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
    IsFractionRing (LaurentPolynomial K) (RatFunc K) := by
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsScalarTower (Polynomial K) (LaurentPolynomial K) (RatFunc K) :=
    .of_algebraMap_eq fun p ↦ by
      change algebraMap (Polynomial K) (RatFunc K) p = laurentToRatFunc K p.toLaurent
      exact (laurentToRatFunc_toLaurent K p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial K)) (LaurentPolynomial K) (RatFunc K)

/-- Helper: every place of `F` not lying over `0` or `∞` has zero different exponent when
`B₀ = integralClosure K[T, T⁻¹] F` is étale over `K[T, T⁻¹]`. -/
private theorem differentExponent_eq_zero_of_etale_laurent (K : Type u) [Field K]
    (F : Type u) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Algebra (LaurentPolynomial K) F]
    (halg : ∀ r : LaurentPolynomial K,
      algebraMap (LaurentPolynomial K) F r = algebraMap (RatFunc K) F (laurentToRatFunc K r))
    [Algebra.Etale (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)]
    (Q : TauCeti.Place K F)
    (hQ0 : Q.restrict K (RatFunc K) ≠ TauCeti.Place.adicOfIrreducible (irreducible_X (R := K)))
    (hQinf : Q.restrict K (RatFunc K) ≠ TauCeti.Place.infty K) :
    TauCeti.Place.differentExponent K (RatFunc K) Q = 0 := by
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial K) (RatFunc K) := isFractionRing_laurentToRatFunc K
  have : IsScalarTower (LaurentPolynomial K) (RatFunc K) F := .of_algebraMap_eq halg
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial
  have : IsDedekindDomain (LaurentPolynomial K) :=
    IsLocalization.isDedekindDomain (A := Polynomial K)
      (M := Submonoid.powers (Polynomial.X : Polynomial K))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := K))))
      (LaurentPolynomial K)
  let B₀ := integralClosure (LaurentPolynomial K) F
  have : IsFractionRing B₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc K) F
  have : IsDedekindDomain B₀ := integralClosure.isDedekindDomain (LaurentPolynomial K) (RatFunc K) F
  let P := Q.restrict K (RatFunc K)
  have hPord : P.ord (RatFunc.X : RatFunc K) = 0 :=
    TauCeti.Place.ord_X_eq_zero_of_ne hQ0 hQinf
  have hX_mem : (RatFunc.X : RatFunc K) ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hXinv_mem : (RatFunc.X : RatFunc K)⁻¹ ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by rw [TauCeti.Place.ord_inv, hPord]; omega)
  have hL_mem : ∀ r : LaurentPolynomial K, laurentToRatFunc K r ∈ P.integers := fun r ↦
    TauCeti.mem_holomorphyRing_iff.mp (laurentEquivOverlapHolomorphyRing K r).2 P
      ⟨hX_mem, hXinv_mem⟩
  have hsub : ∀ r : LaurentPolynomial K, algebraMap (LaurentPolynomial K) F r ∈ Q.integers :=
    fun r ↦ by
      rw [halg r, Q.mem_integers_iff_ord_nonneg,
        TauCeti.Place.ord_algebraMap_restrict K (RatFunc K)]
      have hnonneg : 0 ≤ P.ord (laurentToRatFunc K r) :=
        P.mem_integers_iff_ord_nonneg.mp (hL_mem r)
      exact mul_nonneg (Nat.cast_nonneg _) hnonneg
  have hB₀_mem : ∀ b : B₀, algebraMap B₀ F b ∈ Q.integers := fun b ↦ by
    have hint : _root_.IsIntegral (LaurentPolynomial K) (b : F) := b.2
    let : Algebra (LaurentPolynomial K) Q.integers :=
      ((algebraMap (LaurentPolynomial K) F).codRestrict Q.integers.toSubring hsub).toAlgebra
    have : IsScalarTower (LaurentPolynomial K) Q.integers F := .of_algebraMap_eq fun _ ↦ rfl
    have hintQ : _root_.IsIntegral Q.integers (b : F) := hint.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed Q.integers)
      hintQ
    change (b : F) ∈ Q.integers
    rw [← hy]; exact y.2
  let q := Q.center hB₀_mem
  let : Algebra (LaurentPolynomial K) Q.integers :=
    ((algebraMap (LaurentPolynomial K) F).codRestrict Q.integers.toSubring hsub).toAlgebra
  let : Algebra B₀ Q.integers :=
    ((algebraMap B₀ F).codRestrict Q.integers.toSubring hB₀_mem).toAlgebra
  have : IsScalarTower (LaurentPolynomial K) B₀ Q.integers :=
    .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  let eQ : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F q ≃ₐ[B₀] Q.integers :=
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.subringCongr
        (congrArg ValuationSubring.toSubring (Q.valuationSubringAtPrime_eq_integers hB₀_mem)))
      fun _ ↦ Subtype.ext rfl
  have hlocQ : IsLocalization q.asIdeal.primeCompl Q.integers :=
    IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl eQ
  have hfu_B₀Q : Algebra.FormallyUnramified B₀ Q.integers :=
    Algebra.FormallyUnramified.of_isLocalization q.asIdeal.primeCompl
  have hfu_LQ : Algebra.FormallyUnramified (LaurentPolynomial K) Q.integers :=
    Algebra.FormallyUnramified.comp (LaurentPolynomial K) B₀ Q.integers
  let : Algebra (LaurentPolynomial K) P.integers :=
    ((laurentToRatFunc K).toRingHom.codRestrict P.integers.toSubring hL_mem).toAlgebra
  have : IsScalarTower (LaurentPolynomial K) P.integers Q.integers :=
    .of_algebraMap_eq fun r ↦ Subtype.ext (halg r)
  have hfu_PQ : Algebra.FormallyUnramified P.integers Q.integers :=
    Algebra.FormallyUnramified.of_restrictScalars (LaurentPolynomial K) P.integers Q.integers
  exact (TauCeti.Place.differentExponent_eq_zero_iff_formallyUnramified K (RatFunc K) Q).mpr hfu_PQ

/-- Helper: on the two-chart projective line `ℙ¹_K`, the codimension-one points corresponding to
`0` and `∞` lie outside the open overlap chart `Spec 𝒪_{X, X⁻¹} ↪ ℙ¹_K`. -/
private theorem zero_and_infty_notMem_overlapOpens (K : Type u) [Field K]
    (P : TauCeti.Place K (RatFunc K))
    (hP : P = TauCeti.Place.adicOfIrreducible (irreducible_X (R := K)) ∨
      P = TauCeti.Place.infty K) :
    let Cbar := twoChartModel (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
    let ιFin :=
      twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
    let ιRestr : Spec (.of (TauCeti.holomorphyRing (overlapPlaces K))) ⟶
        Spec (.of (TauCeti.holomorphyRing
          {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers})) :=
      Spec.map (CommRingCat.ofHom
        (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)).toRingHom)
    let ξP : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar :=
      (twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc K)
        (hx := RatFunc.X_ne_zero (K := K)) RatFunc.transcendental_X).symm P
    (ξP : Cbar) ∉ Set.range (ιRestr ≫ ιFin) := by
  intro Cbar ιFin ιRestr ξP
  have hξ_place : twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc K)
      (hx := RatFunc.X_ne_zero (K := K)) RatFunc.transcendental_X ξP = P :=
    Equiv.apply_symm_apply _ _
  rintro ⟨q, hq⟩
  rcases hP with rfl | rfl
  · let A_fin := TauCeti.holomorphyRing
      {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers}
    let A_ov := TauCeti.holomorphyRing (overlapPlaces K)
    let xFin : A_fin := ⟨RatFunc.X, TauCeti.mem_holomorphyRing_iff.mpr fun _ h ↦ h⟩
    let xInv : A_ov := ⟨(RatFunc.X : RatFunc K)⁻¹,
      TauCeti.mem_holomorphyRing_iff.mpr fun _ h ↦ h.2⟩
    let q' : PrimeSpectrum A_fin := ιRestr q
    have : q'.asIdeal.IsPrime := q'.isPrime
    have hxFin_notMem : xFin ∉ q'.asIdeal := by
      intro hmem
      have hmem_ov : twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K) xFin ∈
          q.asIdeal := hmem
      have h1 : (1 : A_ov) ∈ q.asIdeal := by
        have hmul : twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K) xFin *
            xInv = 1 := Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)
        rw [← hmul]
        exact q.asIdeal.mul_mem_right xInv hmem_ov
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have : IsDiscreteValuationRing (Cbar.presheaf.stalk (ξP : Cbar)) := inferInstance
    let Vfin : Cbar.Opens := ιFin ''ᵁ ⊤
    have hq'_img : ιFin q' = (ξP : Cbar) := hq
    have hmemVfin : (ξP : Cbar) ∈ Vfin := ⟨q', trivial, hq'_img⟩
    let sX : Γ(Cbar, Vfin) := (twoChartModel.finiteChartSectionsEquiv
      (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))).symm xFin
    have hgX_unit : IsUnit (Cbar.presheaf.germ Vfin (ξP : Cbar) hmemVfin sX) := by
      have : IsIso (ιFin.stalkMap q') := inferInstance
      have hmem_img : ιFin q' ∈ Vfin := ⟨q', trivial, rfl⟩
      have hunit_img : IsUnit (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX) := by
        have hiso : IsUnit ((ιFin.stalkMap q').hom
            (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX)) →
            IsUnit (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX) := fun hu ↦ by
          have hinv := hu.map (inv (ιFin.stalkMap q')).hom
          have hcancel : (inv (ιFin.stalkMap q')).hom
              ((ιFin.stalkMap q').hom
                (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX)) =
              Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX :=
            ConcreteCategory.congr_hom (IsIso.hom_inv_id (ιFin.stalkMap q')) _
          rwa [hcancel] at hinv
        apply hiso
        have hnat := ConcreteCategory.congr_hom (ιFin.germ_stalkMap Vfin q' hmem_img) sX
        change (ιFin.stalkMap q') (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX) = _ at hnat
        rw [show (ιFin.stalkMap q').hom (Cbar.presheaf.germ Vfin (ιFin q') hmem_img sX) =
            (Spec (.of A_fin)).presheaf.germ (ιFin ⁻¹ᵁ Vfin) q' hmem_img
              (ιFin.app Vfin sX) from hnat]
        have htop_eq : (Spec (.of A_fin)).presheaf.germ (ιFin ⁻¹ᵁ Vfin) q' hmem_img
            (ιFin.app Vfin sX) =
            (Spec (.of A_fin)).presheaf.germ ⊤ q' trivial
              ((Scheme.ΓSpecIso (.of A_fin)).inv xFin) := by
          have hle : (⊤ : (Spec (.of A_fin)).Opens) ≤ ιFin ⁻¹ᵁ Vfin :=
            (Scheme.Hom.preimage_image_eq ιFin ⊤).ge
          have hres := ConcreteCategory.congr_hom
            ((Spec (.of A_fin)).presheaf.germ_res (homOfLE hle) q' trivial)
              (ιFin.app Vfin sX)
          rw [← hres]
          have happ_eq : (ιFin.appLE Vfin ⊤ hle) sX = (Scheme.ΓSpecIso (.of A_fin)).inv xFin := by
            rw [← Scheme.Hom.appIso_hom']
            have hdef := twoChartModel.finiteChartSectionsEquiv_apply
              (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K)) sX
            have hsym : twoChartModel.finiteChartSectionsEquiv
                (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K)) sX = xFin :=
              RingEquiv.apply_symm_apply _ _
            rw [hsym] at hdef
            exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _).symm.trans
              (congrArg (Scheme.ΓSpecIso _).inv hdef.symm)
          exact congrArg ((Spec (.of A_fin)).presheaf.germ ⊤ q' trivial) happ_eq
        rw [htop_eq]
        have hst_inv : (Spec.stalkIso (CommRingCat.of A_fin) q').inv
            (algebraMap A_fin (Localization.AtPrime q'.asIdeal) xFin) =
            (Spec (CommRingCat.of A_fin)).presheaf.germ ⊤ q' trivial
              ((Scheme.ΓSpecIso (CommRingCat.of A_fin)).inv xFin) := by
          have hcomp := Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A_fin) q'
          exact congrArg (fun f : CommRingCat.of A_fin ⟶
            (Spec (CommRingCat.of A_fin)).presheaf.stalk q' ↦ f xFin) hcomp
        rw [← hst_inv]
        exact (IsLocalization.map_units (Localization.AtPrime q'.asIdeal)
          (⟨xFin, hxFin_notMem⟩ : q'.asIdeal.primeCompl)).map
            (Spec.stalkIso (CommRingCat.of A_fin) q').inv.hom
      have htrans : ∀ (z : Cbar) (hz : z ∈ Vfin), ιFin q' = z →
          IsUnit (Cbar.presheaf.germ Vfin z hz sX) := by
        intro z hz hzeq
        subst hzeq
        exact hunit_img
      exact htrans (ξP : Cbar) hmemVfin hq'_img
    obtain ⟨gInv, hgInv⟩ := hgX_unit.exists_right_inv
    have hgerm : twoChartModel.functionFieldEquiv RatFunc.transcendental_X
        (algebraMap (Cbar.presheaf.stalk (ξP : Cbar)) Cbar.functionField gInv) =
        (RatFunc.X : RatFunc K)⁻¹ := by
      have h1 : Cbar.germToFunctionField Vfin sX *
          algebraMap (Cbar.presheaf.stalk (ξP : Cbar)) Cbar.functionField gInv = 1 := by
        rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := Cbar) (U := Vfin) hmemVfin sX,
          ← map_mul, hgInv, map_one]
      have hX_FF : twoChartModel.functionFieldEquiv RatFunc.transcendental_X
          (Cbar.germToFunctionField Vfin sX) = (RatFunc.X : RatFunc K) := by
        rw [twoChartModel.functionFieldEquiv_germToFunctionField]
        simp [sX, xFin]
      have h2 := congrArg (twoChartModel.functionFieldEquiv RatFunc.transcendental_X) h1
      rw [map_mul, map_one, hX_FF] at h2
      exact eq_inv_of_mul_eq_one_right h2
    have hmem_int : (RatFunc.X : RatFunc K)⁻¹ ∈
        (TauCeti.Place.adicOfIrreducible (irreducible_X (R := K))).integers := by
      rw [← hξ_place, twoChartModel.mem_integers_equivPlace_iff RatFunc.transcendental_X ξP]
      exact ⟨gInv, hgerm⟩
    have hord := (TauCeti.Place.adicOfIrreducible
      (irreducible_X (R := K))).mem_integers_iff_ord_nonneg.mp hmem_int
    rw [TauCeti.Place.ord_inv, TauCeti.Place.ord_adicOfIrreducible_X_self] at hord
    omega
  · have hmem_fin : (ξP : Cbar) ∈ Set.range ιFin := ⟨ιRestr q, hq⟩
    rw [twoChartModel.mem_range_ιFinite_iff RatFunc.transcendental_X ξP, hξ_place] at hmem_fin
    exact (TauCeti.Place.X_notMem_integers_iff_eq_infty.mpr rfl) hmem_fin

/-- Helper: curve-testing `IsTameFiniteEtaleCover` on `ℙ¹_K` shows that every place of `F` lying
over `0` or `∞` is tame. -/
private theorem isTame_of_restrict_eq_zero_or_infty (K : Type u) [Field K]
    (F : Type u) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Algebra (LaurentPolynomial K) F]
    (halg : ∀ r : LaurentPolynomial K,
      algebraMap (LaurentPolynomial K) F r = algebraMap (RatFunc K) F (laurentToRatFunc K r))
    (htame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)))))
    (P : TauCeti.Place K (RatFunc K))
    (hP : P = TauCeti.Place.adicOfIrreducible (irreducible_X (R := K)) ∨ P = TauCeti.Place.infty K)
    (Q : TauCeti.Place K F) (hQP : Q.restrict K (RatFunc K) = P) :
    TauCeti.Place.IsTame K (RatFunc K) Q := by
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial K) (RatFunc K) := isFractionRing_laurentToRatFunc K
  have : IsScalarTower (LaurentPolynomial K) (RatFunc K) F := .of_algebraMap_eq halg
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial
  let B₀ := integralClosure (LaurentPolynomial K) F
  have : IsFractionRing B₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc K) F
  let Cbar : Scheme.{u} :=
    twoChartModel (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
  let ιFin :=
    twoChartModel.ιFinite (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
  let ιInf :=
    twoChartModel.ιInfinity (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
  let ιRestr : Spec (.of (TauCeti.holomorphyRing (overlapPlaces K))) ⟶
      Spec (.of (TauCeti.holomorphyRing
        {P : TauCeti.Place K (RatFunc K) | (RatFunc.X : RatFunc K) ∈ P.integers})) :=
    Spec.map (CommRingCat.ofHom
      (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)).toRingHom)
  have : IsOpenImmersion ιRestr :=
    twoChartModel.isOpenImmersion_specMap_finiteChartRestriction
      (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K))
  let ιOv := ιRestr ≫ ιFin
  have : IsOpenImmersion ιOv := inferInstance
  let U : Cbar.Opens := ιOv.opensRange
  let eOv : Spec (.of (LaurentPolynomial K)) ≅
      Spec (.of (TauCeti.holomorphyRing (overlapPlaces K))) :=
    (Scheme.Spec.mapIso
      (laurentEquivOverlapHolomorphyRing K).toRingEquiv.toCommRingCatIso.op).symm
  let eU : Spec (.of (LaurentPolynomial K)) ≅ U.toScheme := eOv ≪≫ ιOv.isoOpensRange
  have hbd : HasEquicharRegularBoundary U :=
    hasEquicharRegularBoundary_of_over_field (k := K) U fun ξ _ ↦
      twoChartModel.isRegularLocalRing_stalk (ξ : Cbar)
  let f₀ := Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K) B₀))
  have hcodim : (f₀ ≫ eU.hom).IsTamelyRamifiedInCodimOne := by
    have h1 := ((isTameFiniteEtaleCover_iff f₀).mp htame).2.2 Cbar U eU.inv hbd
    let pbIso : Spec (.of B₀) ≅ Limits.pullback f₀ eU.inv :=
      { hom := Limits.pullback.lift (𝟙 _) (f₀ ≫ eU.hom) (by simp)
        inv := Limits.pullback.fst f₀ eU.inv
        hom_inv_id := Limits.pullback.lift_fst _ _ _
        inv_hom_id := Limits.pullback.hom_ext
          (by simp)
          (by
            simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
            rw [← Category.assoc, Limits.pullback.condition, Category.assoc, eU.inv_hom_id,
              Category.comp_id]) }
    have hsnd : pbIso.hom ≫ Limits.pullback.snd f₀ eU.inv = f₀ ≫ eU.hom :=
      Limits.pullback.lift_snd _ _ _
    rw [← hsnd]
    exact (isTamelyRamifiedInCodimOne_comp_iso_iff pbIso _).mpr h1
  let y₀ : Spec (.of B₀) := ⟨⊥, Ideal.isPrime_bot⟩
  have hcomp_eq : (f₀ ≫ eU.hom) ≫ U.ι = f₀ ≫ eOv.hom ≫ ιOv := by
    simp only [eU, Iso.trans_hom, Category.assoc]; rw [Scheme.Hom.isoOpensRange_hom_ι]
  have hgen_img : ((f₀ ≫ eU.hom) ≫ U.ι) y₀ = genericPoint Cbar := by
    rw [hcomp_eq]
    change ιOv (eOv.hom (f₀ y₀)) = genericPoint Cbar
    have hf0_y0 : f₀ y₀ = ⟨⊥, Ideal.isPrime_bot⟩ := by
      apply PrimeSpectrum.ext; ext r
      change algebraMap (LaurentPolynomial K) B₀ r ∈ (⊥ : Ideal B₀) ↔
        r ∈ (⊥ : Ideal (LaurentPolynomial K))
      simp only [Ideal.mem_bot]
      have hinj : Function.Injective (algebraMap (LaurentPolynomial K) B₀) := fun a b hab ↦
        IsFractionRing.injective (LaurentPolynomial K) (RatFunc K)
          ((algebraMap (RatFunc K) F).injective (by
            have := congrArg Subtype.val hab
            simpa [IsScalarTower.algebraMap_apply (LaurentPolynomial K) (RatFunc K) F] using this))
      exact map_eq_zero_iff _ hinj
    rw [hf0_y0]
    have hbot : eOv.hom ⟨⊥, Ideal.isPrime_bot⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
      apply PrimeSpectrum.ext; ext z
      change (laurentEquivOverlapHolomorphyRing K).symm z ∈ (⊥ : Ideal _) ↔ z ∈ (⊥ : Ideal _)
      simp
    rw [hbot]
    have hgen_img' : IsGenericPoint (ιOv ⟨⊥, Ideal.isPrime_bot⟩) (Set.univ : Set Cbar) := by
      rw [IsGenericPoint, Set.eq_univ_iff_forall]; intro x
      have hdense : Dense (Set.range ιOv) :=
        ιOv.isOpenEmbedding.isOpen_range.dense ⟨ιOv ⟨⊥, Ideal.isPrime_bot⟩, ⟨_, rfl⟩⟩
      have hsub : Set.range ιOv ⊆ closure {ιOv ⟨⊥, Ideal.isPrime_bot⟩} := by
        rintro _ ⟨q, rfl⟩
        let q₀ : Spec (.of (TauCeti.holomorphyRing (overlapPlaces K))) := ⟨⊥, Ideal.isPrime_bot⟩
        have hq : q ∈ closure ({q₀} : Set _) :=
          specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes q₀ q).mp bot_le)
        simpa only [Set.image_singleton] using
          image_closure_subset_closure_image ιOv.continuous ⟨q, hq, rfl⟩
      exact closure_minimal hsub isClosed_closure (hdense x)
    exact hgen_img'.eq (genericPoint_spec Cbar)
  let ξP : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar :=
    (twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc K)
      (hx := RatFunc.X_ne_zero (K := K)) RatFunc.transcendental_X).symm P
  have hξ_place : twoChartModel.equivPlace (hF := TauCeti.IsFunctionField.ratFunc K)
      (hx := RatFunc.X_ne_zero (K := K)) RatFunc.transcendental_X ξP = P :=
    Equiv.apply_symm_apply _ _
  have hξ_notMem : (ξP : Cbar) ∉ U := zero_and_infty_notMem_overlapOpens K P hP
  -- Extract `TauCeti.Algebra.IsTamelyRamifiedWRT P.integers F` from `hcodim` at `ξP` and `y₀`.
  have hspec : ((f₀ ≫ eU.hom) ≫ U.ι) y₀ ⤳ (ξP : Cbar) := by
    rw [hgen_img]; exact genericPoint_specializes (ξP : Cbar)
  rw [Scheme.Hom.isTamelyRamifiedInCodimOne_def] at hcodim
  have htame_stalk := hcodim ξP hξ_notMem y₀ hspec
  have : IsDiscreteValuationRing (Cbar.presheaf.stalk (ξP : Cbar)) := inferInstance
  let eFF : Cbar.functionField ≃ₐ[K] RatFunc K :=
    twoChartModel.functionFieldEquiv RatFunc.transcendental_X
  have heStalk_mem : ∀ a : Cbar.presheaf.stalk (ξP : Cbar),
      eFF (algebraMap (Cbar.presheaf.stalk (ξP : Cbar)) Cbar.functionField a) ∈ P.integers :=
    fun a ↦ by
      rw [← hξ_place, twoChartModel.mem_integers_equivPlace_iff RatFunc.transcendental_X ξP]
      exact ⟨a, rfl⟩
  let eStalkHom : Cbar.presheaf.stalk (ξP : Cbar) →+* P.integers :=
    (eFF.toRingHom.comp
      (algebraMap (Cbar.presheaf.stalk (ξP : Cbar)) Cbar.functionField)).codRestrict
      P.integers.toSubring heStalk_mem
  have heStalk_bij : Function.Bijective eStalkHom := by
    refine ⟨fun a b hab ↦ IsFractionRing.injective (Cbar.presheaf.stalk (ξP : Cbar))
        Cbar.functionField (eFF.injective (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨z, hz⟩
    rw [← hξ_place, twoChartModel.mem_integers_equivPlace_iff RatFunc.transcendental_X ξP] at hz
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, Subtype.ext ha⟩
  let eStalk : Cbar.presheaf.stalk (ξP : Cbar) ≃+* P.integers :=
    RingEquiv.ofBijective eStalkHom heStalk_bij
  let φ_res : Cbar.presheaf.stalk (ξP : Cbar) →+* (Spec (.of B₀)).residueField y₀ :=
    (Cbar.presheaf.stalkSpecializes hspec ≫ Cbar.residue _ ≫
      ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀).hom
  let φ_FF : Cbar.functionField →+* (Spec (.of B₀)).residueField y₀ :=
    (Cbar.residue (genericPoint Cbar) ≫ (Cbar.residueFieldCongr hgen_img.symm).hom ≫
      ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀).hom
  have hφ_res_eq : ∀ a : Cbar.presheaf.stalk (ξP : Cbar),
      φ_res a = φ_FF (algebraMap (Cbar.presheaf.stalk (ξP : Cbar)) Cbar.functionField a) := by
    intro a
    have hsp_aux : ∀ {x₁ x₂ : Cbar} (hx : x₁ = x₂) (h1 : x₁ ⤳ (ξP : Cbar))
        (h2 : x₂ ⤳ (ξP : Cbar)),
        Cbar.presheaf.stalkSpecializes h2 ≫ Cbar.residue x₂ =
          Cbar.presheaf.stalkSpecializes h1 ≫ Cbar.residue x₁ ≫
            (Cbar.residueFieldCongr hx).hom := by rintro x _ rfl h1 h2; simp
    have hsp := hsp_aux hgen_img.symm (genericPoint_specializes (ξP : Cbar)) hspec
    have hhom : Cbar.presheaf.stalkSpecializes hspec ≫ Cbar.residue _ ≫
        ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀ =
        Cbar.presheaf.stalkSpecializes (genericPoint_specializes (ξP : Cbar)) ≫
          Cbar.residue (genericPoint Cbar) ≫ (Cbar.residueFieldCongr hgen_img.symm).hom ≫
          ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀ := by
      rw [← Category.assoc, hsp, Category.assoc, Category.assoc]
    exact ConcreteCategory.congr_hom hhom a
  let eResBot := Scheme.Spec.residueFieldIso (.of B₀) y₀
  let ψB : B₀ →+* (Spec (.of B₀)).residueField y₀ :=
    ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (Spec (.of B₀)).Γevaluation y₀).hom
  have hψB_alg : ∀ b : B₀, eResBot.hom (ψB b) = algebraMap B₀ y₀.asIdeal.ResidueField b :=
    fun b ↦ by
      have h := ConcreteCategory.congr_hom
        (Scheme.Spec.algebraMap_residueFieldIso_inv (.of B₀) y₀) b
      have h1 := congrArg eResBot.hom h
      simpa only [ψB, eResBot, Scheme.Γevaluation, Scheme.evaluation, ConcreteCategory.comp_apply,
        CommRingCat.hom_ofHom, RingHom.coe_coe, Iso.inv_hom_id_apply, Category.assoc] using h1.symm
  have hψB_inj : Function.Injective ψB := by
    have hbot_inj : Function.Injective (algebraMap B₀ y₀.asIdeal.ResidueField) := by
      rw [injective_iff_map_eq_zero]
      intro b hb
      have hker := Ideal.ker_algebraMap_residueField y₀.asIdeal
      have hmem : b ∈ RingHom.ker (algebraMap B₀ y₀.asIdeal.ResidueField) := hb
      rw [hker] at hmem
      exact Ideal.mem_bot.mp hmem
    intro a b hab
    apply hbot_inj
    rw [← hψB_alg a, ← hψB_alg b]
    exact congrArg eResBot.hom hab
  let j_F : F →+* (Spec (.of B₀)).residueField y₀ := IsFractionRing.lift hψB_inj
  have hj_F_B₀ : ∀ b : B₀, j_F (algebraMap B₀ F b) = ψB b :=
    IsFractionRing.lift_algebraMap hψB_inj
  let j_K : RatFunc K →+* (Spec (.of B₀)).residueField y₀ := φ_FF.comp eFF.symm.toRingHom
  have hj_K_poly : ∀ r : Polynomial K,
      j_K (algebraMap (Polynomial K) (RatFunc K) r) =
        ψB (algebraMap (LaurentPolynomial K) B₀ r.toLaurent) := by
    intro r
    let V : Cbar.Opens := ιFin ''ᵁ ⊤
    have hmemV : ((f₀ ≫ eU.hom) ≫ U.ι) y₀ ∈ V := by
      rw [hcomp_eq]; exact ⟨ιRestr (eOv.hom (f₀ y₀)), trivial, rfl⟩
    let ePoly : Polynomial K ≃+* Γ(Cbar, V) :=
      (twoChartModel.polynomialChartEquivRatFunc K).toRingEquiv.trans
        (twoChartModel.finiteChartSectionsEquiv (TauCeti.IsFunctionField.ratFunc K)
          (RatFunc.X_ne_zero (K := K))).symm
    have h_eFF : eFF (Cbar.germToFunctionField V (ePoly r)) =
        algebraMap (Polynomial K) (RatFunc K) r := by
      rw [twoChartModel.functionFieldEquiv_germToFunctionField]
      simp only [ePoly, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
        AlgEquiv.coe_toRingEquiv]
      exact twoChartModel.coe_polynomialChartEquivRatFunc_apply (k := K) r
    have h_lhs : j_K (algebraMap (Polynomial K) (RatFunc K) r) =
        φ_FF (Cbar.germToFunctionField V (ePoly r)) := by
      change φ_FF (eFF.symm (algebraMap (Polynomial K) (RatFunc K) r)) = _
      rw [← h_eFF, eFF.symm_apply_apply]
    rw [h_lhs]
    have h_eval : φ_FF (Cbar.germToFunctionField V (ePoly r)) =
        (Cbar.evaluation V (((f₀ ≫ eU.hom) ≫ U.ι) y₀) hmemV ≫
          ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀) (ePoly r) := by
      have hgerm_aux : ∀ {x₁ x₂ : Cbar} (hx : x₁ = x₂) (h1 : x₁ ∈ V) (h2 : x₂ ∈ V),
          Cbar.evaluation V x₁ h1 ≫ (Cbar.residueFieldCongr hx).hom =
            Cbar.evaluation V x₂ h2 := by
        rintro x _ rfl h1 h2; simp
      have hmemG : genericPoint Cbar ∈ V := hgen_img ▸ hmemV
      have hgerm : (Cbar.germToFunctionField V ≫ Cbar.residue (genericPoint Cbar)) ≫
          (Cbar.residueFieldCongr hgen_img.symm).hom =
          Cbar.evaluation V (((f₀ ≫ eU.hom) ≫ U.ι) y₀) hmemV := by
        have h1 : Cbar.germToFunctionField V ≫ Cbar.residue (genericPoint Cbar) =
            Cbar.evaluation V (genericPoint Cbar) hmemG :=
          Cbar.germ_residue (U := V) _ hmemG
        rw [h1]; exact hgerm_aux hgen_img.symm hmemG hmemV
      have hhom : Cbar.germToFunctionField V ≫ Cbar.residue (genericPoint Cbar) ≫
          (Cbar.residueFieldCongr hgen_img.symm).hom ≫
            ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀ =
          Cbar.evaluation V (((f₀ ≫ eU.hom) ≫ U.ι) y₀) hmemV ≫
            ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀ := by
        rw [← Category.assoc, ← Category.assoc, hgerm]
      exact ConcreteCategory.congr_hom hhom (ePoly r)
    rw [h_eval]
    have hleV : ⊤ ≤ ((f₀ ≫ eU.hom) ≫ U.ι) ⁻¹ᵁ V := by
      rw [hcomp_eq]; intro z _; exact ⟨ιRestr (eOv.hom (f₀ z)), trivial, rfl⟩
    have h_nat : Cbar.evaluation V (((f₀ ≫ eU.hom) ≫ U.ι) y₀) hmemV ≫
        ((f₀ ≫ eU.hom) ≫ U.ι).residueFieldMap y₀ =
        ((f₀ ≫ eU.hom) ≫ U.ι).appLE V ⊤ hleV ≫ (Spec (.of B₀)).Γevaluation y₀ := by
      let φ := (f₀ ≫ eU.hom) ≫ U.ι
      have h1 := Scheme.evaluation_naturality φ y₀ hmemV
      have h2 : (Spec (.of B₀)).presheaf.map (homOfLE hleV).op ≫ (Spec (.of B₀)).Γevaluation y₀ =
          (Spec (.of B₀)).evaluation (φ ⁻¹ᵁ V) y₀ hmemV := by
        simp only [Scheme.Γevaluation, Scheme.evaluation, ← Category.assoc]
        exact congrArg (· ≫ (Spec (.of B₀)).residue y₀)
          ((Spec (.of B₀)).presheaf.germ_res (homOfLE hleV) y₀
            (show y₀ ∈ (⊤ : (Spec (.of B₀)).Opens) from trivial))
      change Cbar.evaluation V (φ y₀) hmemV ≫ φ.residueFieldMap y₀ =
        (φ.app V ≫ (Spec (.of B₀)).presheaf.map (homOfLE hleV).op) ≫
          (Spec (.of B₀)).Γevaluation y₀
      rw [h1, Category.assoc, h2]
    rw [h_nat]
    have happ : (((f₀ ≫ eU.hom) ≫ U.ι).appLE V ⊤ hleV) (ePoly r) =
        (Scheme.ΓSpecIso (.of B₀)).inv (algebraMap (LaurentPolynomial K) B₀ r.toLaurent) := by
      have hleV' : ⊤ ≤ (f₀ ≫ eOv.hom ≫ ιRestr ≫ ιFin) ⁻¹ᵁ V :=
        fun z _ ↦ ⟨ιRestr (eOv.hom (f₀ z)), trivial, rfl⟩
      have hleFin : ⊤ ≤ ιFin ⁻¹ᵁ V := (Scheme.Hom.preimage_image_eq ιFin ⊤).ge
      have hleTop : ⊤ ≤ (f₀ ≫ eOv.hom ≫ ιRestr) ⁻¹ᵁ (⊤ : (Spec (.of _)).Opens) :=
        fun _ _ ↦ trivial
      have hcomp_app : (f₀ ≫ eOv.hom ≫ ιRestr ≫ ιFin).appLE V ⊤ hleV' =
          ιFin.appLE V ⊤ hleFin ≫ (f₀ ≫ eOv.hom ≫ ιRestr).appLE ⊤ ⊤ hleTop :=
        (Scheme.Hom.appLE_comp_appLE (f₀ ≫ eOv.hom ≫ ιRestr) ιFin V ⊤ ⊤ hleFin hleTop).symm
      have hpre : ((f₀ ≫ eU.hom) ≫ U.ι).appLE V ⊤ hleV =
          (f₀ ≫ eOv.hom ≫ ιRestr ≫ ιFin).appLE V ⊤ hleV' := by
        congr 1
      have happTop_eq : (f₀ ≫ eOv.hom ≫ ιRestr).appLE ⊤ ⊤ hleTop =
          (f₀ ≫ eOv.hom ≫ ιRestr).appTop := by
        rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
        have hmap : (Spec (.of B₀)).presheaf.map (homOfLE hleTop).op = 𝟙 Γ(Spec (.of B₀), ⊤) :=
          (Spec (.of B₀)).presheaf.map_id (op (⊤ : (Spec (.of B₀)).Opens))
        exact (congrArg _ hmap).trans (Category.comp_id _)
      have h1 : ((f₀ ≫ eU.hom) ≫ U.ι).appLE V ⊤ hleV =
          (ιFin.appIso ⊤).hom ≫ ιRestr.appTop ≫ eOv.hom.appTop ≫ f₀.appTop := by
        rw [hpre, hcomp_app, happTop_eq, Scheme.Hom.appIso_hom',
          Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
      rw [h1]
      have h2 : (ιFin.appIso ⊤).hom (ePoly r) =
          (Scheme.ΓSpecIso _).inv (twoChartModel.polynomialChartEquivRatFunc K r) := by
        have hdef := twoChartModel.finiteChartSectionsEquiv_apply
          (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K)) (ePoly r)
        have hsym : twoChartModel.finiteChartSectionsEquiv
            (TauCeti.IsFunctionField.ratFunc K) (RatFunc.X_ne_zero (K := K)) (ePoly r) =
            twoChartModel.polynomialChartEquivRatFunc K r := RingEquiv.apply_symm_apply _ _
        rw [hsym] at hdef
        exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _).symm.trans
          (congrArg (Scheme.ΓSpecIso _).inv hdef.symm)
      change f₀.appTop (eOv.hom.appTop (ιRestr.appTop ((ιFin.appIso ⊤).hom (ePoly r)))) = _
      rw [h2]
      have hnat1 : (Scheme.ΓSpecIso _).inv ≫ ιRestr.appTop =
          CommRingCat.ofHom
            (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)).toRingHom ≫
            (Scheme.ΓSpecIso _).inv :=
        (Scheme.ΓSpecIso_inv_naturality _).symm
      have h3' : ιRestr.appTop
          ((Scheme.ΓSpecIso _).inv (twoChartModel.polynomialChartEquivRatFunc K r)) =
          (Scheme.ΓSpecIso _).inv
            (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
              (twoChartModel.polynomialChartEquivRatFunc K r)) :=
        ConcreteCategory.congr_hom hnat1 (twoChartModel.polynomialChartEquivRatFunc K r)
      rw [h3']
      have hnat2 : (Scheme.ΓSpecIso _).inv ≫ eOv.hom.appTop =
          CommRingCat.ofHom (laurentEquivOverlapHolomorphyRing K).symm.toRingHom ≫
            (Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv :=
        (Scheme.ΓSpecIso_inv_naturality _).symm
      have h4 : eOv.hom.appTop ((Scheme.ΓSpecIso _).inv
          (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
            (twoChartModel.polynomialChartEquivRatFunc K r))) =
          (Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv r.toLaurent := by
        have h4a := ConcreteCategory.congr_hom hnat2
          (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
            (twoChartModel.polynomialChartEquivRatFunc K r))
        have hcancel : (laurentEquivOverlapHolomorphyRing K).symm
            (twoChartModel.finiteChartRestriction (k := K) (RatFunc.X : RatFunc K)
              (twoChartModel.polynomialChartEquivRatFunc K r)) = r.toLaurent := by
          apply (laurentEquivOverlapHolomorphyRing K).injective
          rw [AlgEquiv.apply_symm_apply]
          apply Subtype.ext
          rw [coe_laurentEquivOverlapHolomorphyRing_toLaurent]
          exact twoChartModel.coe_polynomialChartEquivRatFunc_apply K r
        exact h4a.trans (congrArg (Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv hcancel)
      rw [h4]
      have hnat3 : (Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv ≫ f₀.appTop =
          CommRingCat.ofHom (algebraMap (LaurentPolynomial K) B₀) ≫
            (Scheme.ΓSpecIso (.of B₀)).inv :=
        (Scheme.ΓSpecIso_inv_naturality _).symm
      exact ConcreteCategory.congr_hom hnat3 r.toLaurent
    exact congrArg ((Spec (.of B₀)).Γevaluation y₀) happ
  have hjF_comp : j_F.comp (algebraMap (RatFunc K) F) = j_K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) (RingHom.ext fun r ↦ ?_)
    have hcomm : algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) r) =
        algebraMap B₀ F (algebraMap (LaurentPolynomial K) B₀ r.toLaurent) := by
      rw [← laurentToRatFunc_toLaurent K r, ← halg r.toLaurent]
      rfl
    change j_F (algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) r)) =
      j_K (algebraMap (Polynomial K) (RatFunc K) r)
    rw [hcomm, hj_F_B₀, hj_K_poly r]
  let : Algebra P.integers ((Spec (.of B₀)).residueField y₀) :=
    (j_K.comp P.integers.subtype).toAlgebra
  have htame_P : TauCeti.Algebra.IsTamelyRamifiedWRT P.integers
      ((Spec (.of B₀)).residueField y₀) := by
    let : Algebra (Cbar.presheaf.stalk (ξP : Cbar)) ((Spec (.of B₀)).residueField y₀) :=
      φ_res.toAlgebra
    refine isTamelyRamifiedWRT_of_ringEquiv eStalk
      (RingEquiv.refl ((Spec (.of B₀)).residueField y₀)) (fun a ↦ ?_) htame_stalk
    change φ_res a = φ_FF (eFF.symm (eFF (algebraMap _ Cbar.functionField a)))
    rw [eFF.symm_apply_apply, hφ_res_eq]
  let : Algebra F ((Spec (.of B₀)).residueField y₀) := j_F.toAlgebra
  have : IsScalarTower P.integers F ((Spec (.of B₀)).residueField y₀) :=
    .of_algebraMap_eq fun a ↦ by
      change j_K (a : RatFunc K) = j_F (algebraMap (RatFunc K) F (a : RatFunc K))
      exact (RingHom.congr_fun hjF_comp (a : RatFunc K)).symm
  have htame_PF : TauCeti.Algebra.IsTamelyRamifiedWRT P.integers F :=
    htame_P.tower_bot (RatFunc K)
  subst hQP
  let q := Q.centerIntegralClosure K (RatFunc K)
  have hmax : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
  have hlo : q.asIdeal.LiesOver (IsLocalRing.maximalIdeal (Q.restrict K (RatFunc K)).integers) :=
    inferInstance
  have hq_tame := (TauCeti.Algebra.isTamelyRamifiedWRT_def.mp htame_PF) q.asIdeal
  have hidx : q.asIdeal.ramificationIdx (Q.restrict K (RatFunc K)).integers =
      TauCeti.Place.ramificationIdx (RatFunc K) Q := by
    change (Q.centerIntegralClosure K (RatFunc K)).asIdeal.ramificationIdx _ = _
    rw [TauCeti.Place.centerIntegralClosure_def]
    exact (TauCeti.Place.ramificationIdx_eq_ramificationIdx_center
      (R := (Q.restrict K (RatFunc K)).integers) K (RatFunc K) Q
      (Q.algebraMap_mem_integers_of_mem_integralClosure K (RatFunc K))).symm
  rw [TauCeti.Place.isTame_iff]
  refine ⟨hq_tame.1, ?_⟩
  rw [← hidx]
  exact hq_tame.2.ne_zero

/-- Helper: given `u ∈ Fˣ` with `u^d = X` and `Q₀.ord u = 1` where `e(Q₀ ∣ 0) = d = [F : K(X)]`,
the `K`-algebra map `K[T, T⁻¹] → F` sending `T ↦ u` is injective and its image contains
`integralClosure K[T, T⁻¹] F`. -/
private theorem exists_laurentPow_hom_of_root_X (K : Type u) [Field K]
    (F : Type u) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra (LaurentPolynomial K) F]
    [IsScalarTower K (LaurentPolynomial K) F]
    (halg : ∀ r : LaurentPolynomial K,
      algebraMap (LaurentPolynomial K) F r = algebraMap (RatFunc K) F (laurentToRatFunc K r))
    (Q₀ : TauCeti.Place K F)
    (hQ₀_restr : Q₀.restrict K (RatFunc K) =
      TauCeti.Place.adicOfIrreducible (irreducible_X (R := K)))
    (heQ₀ : TauCeti.Place.ramificationIdx (RatFunc K) Q₀ = Module.finrank (RatFunc K) F)
    (u : F) (hu_pow : u ^ Module.finrank (RatFunc K) F = algebraMap (RatFunc K) F RatFunc.X)
    (hu_ord : Q₀.ord u = 1) :
    ∃ φ : integralClosure (LaurentPolynomial K) F →ₐ[K] LaurentPolynomial K,
      φ (algebraMap (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)
        (LaurentPolynomial.T 1)) = LaurentPolynomial.T (Module.finrank (RatFunc K) F : ℤ) := by
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial K) (RatFunc K) := isFractionRing_laurentToRatFunc K
  have : IsScalarTower (LaurentPolynomial K) (RatFunc K) F := .of_algebraMap_eq halg
  let d := Module.finrank (RatFunc K) F
  have hd_pos : 0 < d := Module.finrank_pos
  have hx_ne : algebraMap (RatFunc K) F RatFunc.X ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero
  have hu_ne : u ≠ 0 := fun h ↦ hx_ne (by rw [← hu_pow, h, zero_pow hd_pos.ne'])
  let P₀ : TauCeti.Place K (RatFunc K) := TauCeti.Place.adicOfIrreducible (irreducible_X (R := K))
  let ev : LaurentPolynomial K →ₐ[K] F := TauCeti.laurentEval (R := K) (Units.mk0 u hu_ne)
  have hev_T_one : ev (LaurentPolynomial.T 1) = u := TauCeti.laurentEval_T_one _
  have hev_T_d : ev (LaurentPolynomial.T (d : ℤ)) = algebraMap (RatFunc K) F RatFunc.X := by
    have hpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) ^ d =
        LaurentPolynomial.T (d : ℤ) := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [← hpow, map_pow, hev_T_one, hu_pow]
  have hev_inj : Function.Injective ev := by
    have hu_trans : Transcendental K u := by
      intro halg_u
      have hX_alg : IsAlgebraic K (algebraMap (RatFunc K) F RatFunc.X) := by
        rw [← hu_pow]; exact halg_u.pow d
      have hX_alg' : IsAlgebraic K (RatFunc.X : RatFunc K) := by
        obtain ⟨p, hp0, hp⟩ := hX_alg
        refine ⟨p, hp0, ?_⟩
        apply (algebraMap (RatFunc K) F).injective
        rw [map_zero]
        have hcomp := Polynomial.aeval_algHom_apply
          (IsScalarTower.toAlgHom K (RatFunc K) F) (RatFunc.X : RatFunc K) p
        exact hcomp.symm.trans hp
      exact RatFunc.transcendental_X hX_alg'
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨n, p, hfp⟩ := f.exists_T_pow
    have hmul : ev p.toLaurent = 0 := by
      rw [hfp, map_mul, hf, zero_mul]
    have hp0 : p = 0 := by
      have haev : Polynomial.aeval u p = 0 := by
        have hcomp : ev.comp (Polynomial.toLaurentAlg (R := K)) = Polynomial.aeval u := by
          apply Polynomial.algHom_ext
          simp only [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X,
            hev_T_one, Polynomial.aeval_X]
        simpa [AlgHom.comp_apply] using (congrFun (congrArg DFunLike.coe hcomp) p).symm.trans hmul
      exact (transcendental_iff_injective.mp hu_trans) (by rw [haev, map_zero])
    rw [hp0, map_zero] at hfp
    have hTn_ne : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K) ≠ 0 := by
      intro h0
      have h1 : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K) *
          LaurentPolynomial.T (-(n : ℤ)) = 1 := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (mul_eq_zero.mp hfp.symm).resolve_right hTn_ne
  have hF_eq_adjoin : IntermediateField.adjoin (RatFunc K) ({u} : Set F) = ⊤ := by
    have hle :
        Module.finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K) ({u} : Set F)) ≤ d :=
      Submodule.finrank_le (IntermediateField.adjoin (RatFunc K) ({u} : Set F)).toSubmodule
    have hli : LinearIndependent (RatFunc K) (fun i : Fin d ↦
        (⟨u ^ (i : ℕ), pow_mem
          (IntermediateField.subset_adjoin (RatFunc K) {u} (Set.mem_singleton u)) (i : ℕ)⟩ :
          IntermediateField.adjoin (RatFunc K) ({u} : Set F))) := by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      have hne_set : (Finset.univ.filter fun i : Fin d ↦ c i ≠ 0).Nonempty := by
        obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let val : Fin d → ℤ := fun i ↦ Q₀.ord (algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ))
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        Finset.exists_min_image (Finset.univ.filter fun i : Fin d ↦ c i ≠ 0) val hne_set
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hterm_ne : ∀ i : Fin d, c i ≠ 0 →
          algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ) ≠ 0 := fun i hi ↦
        mul_ne_zero ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr hi)
          (pow_ne_zero _ hu_ne)
      have hval_eq : ∀ i : Fin d, c i ≠ 0 →
          val i = (d : ℤ) * P₀.ord (c i) + (i : ℕ) := fun i hi ↦ by
        simp only [val]
        rw [Q₀.ord_mul
            ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr hi)
            (pow_ne_zero _ hu_ne),
          TauCeti.Place.ord_algebraMap_restrict K (RatFunc K), hQ₀_restr, heQ₀,
          Q₀.ord_pow, hu_ord, mul_one]
      have hstrict : ∀ i ∈ Finset.univ.filter fun i : Fin d ↦ c i ≠ 0,
          i ≠ i₀ → val i₀ < val i := by
        intro i hi hne_i
        have hle_i : val i₀ ≤ val i := hi₀_min i hi
        refine lt_of_le_of_ne hle_i fun heq ↦ hne_i ?_
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [hval_eq i₀ hci₀, hval_eq i hci] at heq
        have hmod : ((i₀ : ℕ) : ℤ) % (d : ℤ) = ((i : ℕ) : ℤ) % (d : ℤ) := by
          have := congrArg (· % (d : ℤ)) heq
          simpa [Int.mul_add_emod_self_left] using this
        have hlt₀ : (i₀ : ℕ) < d := i₀.isLt
        have hlt : (i : ℕ) < d := i.isLt
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt₀),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)] at hmod
        exact Fin.ext (by exact_mod_cast hmod.symm)
      have hsum_val : ∑ i : Fin d, algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ) = 0 := by
        have := congrArg Subtype.val hc
        simpa [Algebra.smul_def] using this
      have hsum_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ c i ≠ 0),
          algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ) = 0 := by
        rw [← hsum_val]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hci : c i = 0 := by simpa using hi
        simp [hci]
      let S' := (Finset.univ.filter fun i : Fin d ↦ c i ≠ 0).erase i₀
      have hsplit : algebraMap (RatFunc K) F (c i₀) * u ^ (i₀ : ℕ) =
          -(∑ i ∈ S', algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ)) := by
        have h1 := Finset.add_sum_erase (Finset.univ.filter fun i : Fin d ↦ c i ≠ 0)
          (fun i : Fin d ↦ algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ)) hi₀_mem
        rw [hsum_filt] at h1
        exact eq_neg_of_add_eq_zero_left h1
      have hlt_val : Q₀.valuation (∑ i ∈ S', algebraMap (RatFunc K) F (c i) * u ^ (i : ℕ)) <
          Q₀.valuation (algebraMap (RatFunc K) F (c i₀) * u ^ (i₀ : ℕ)) := by
        refine Q₀.valuation.map_sum_lt' (by
          rw [zero_lt_iff, _root_.map_ne_zero]; exact hterm_ne i₀ hci₀) fun i hi ↦ ?_
        have hi_filt : i ∈ Finset.univ.filter fun j : Fin d ↦ c j ≠ 0 := Finset.mem_of_mem_erase hi
        have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hi_filt).2
        rw [Q₀.valuation_eq_exp_neg_ord (hterm_ne i hci),
          Q₀.valuation_eq_exp_neg_ord (hterm_ne i₀ hci₀), WithZero.exp_lt_exp]
        exact neg_lt_neg (hstrict i hi_filt hi_ne)
      rw [hsplit, Valuation.map_neg] at hlt_val
      exact lt_irrefl _ hlt_val
    have hge :
        d ≤ Module.finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K) ({u} : Set F)) := by
      have hcard := hli.fintype_card_le_finrank
      simpa using hcard
    have heq_sub : (IntermediateField.adjoin (RatFunc K) ({u} : Set F)).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm hle hge)
    ext x
    change x ∈ (IntermediateField.adjoin (RatFunc K) ({u} : Set F)).toSubmodule ↔ _
    rw [heq_sub]; simp
  have hL_le_ev : ∀ r : LaurentPolynomial K, algebraMap (LaurentPolynomial K) F r ∈ ev.range := by
    intro r
    induction r using LaurentPolynomial.induction_on' with
    | add p q ihp ihq => rw [map_add]; exact add_mem ihp ihq
    | C_mul_T m a =>
      rw [map_mul]
      refine mul_mem ?_ ?_
      · refine ⟨LaurentPolynomial.C a, ?_⟩
        change ev (algebraMap K _ a) = algebraMap (LaurentPolynomial K) F (algebraMap K _ a)
        rw [ev.commutes, ← IsScalarTower.algebraMap_apply K (LaurentPolynomial K) F]
      · refine ⟨LaurentPolynomial.T (m * (d : ℤ)), ?_⟩
        have hT_zpow : ∀ z : ℤ,
            algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T z) =
              ev (LaurentPolynomial.T (z * (d : ℤ))) := by
          intro z
          have h1 : algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T 1) =
              ev (LaurentPolynomial.T (d : ℤ)) := by
            rw [halg, laurentToRatFunc_T_one, hev_T_d]
          refine Int.induction_on z ?_ ?_ ?_
          · simp
          · intro k ih
            rw [LaurentPolynomial.T_add, map_mul, ih, h1, ← map_mul, ← LaurentPolynomial.T_add]
            congr 2; ring
          · intro k ih
            have hmul : algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T (-(k : ℤ) - 1)) *
                algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T 1) =
                algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T (-(k : ℤ))) := by
              rw [← map_mul, ← LaurentPolynomial.T_add]; congr 2; ring
            have hmul2 : ev (LaurentPolynomial.T ((-(k : ℤ) - 1) * (d : ℤ))) *
                ev (LaurentPolynomial.T (d : ℤ)) =
                ev (LaurentPolynomial.T (-(k : ℤ) * (d : ℤ))) := by
              rw [← map_mul, ← LaurentPolynomial.T_add]; congr 2; ring
            rw [← ih, ← h1] at hmul2
            have hne : algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T 1) ≠ 0 := by
              rw [h1, hev_T_d]; exact hx_ne
            exact mul_right_cancel₀ hne (hmul.trans hmul2.symm)
        exact (hT_zpow m).symm
  have hfrac_ev : IsFractionRing ev.range F := by
    have : IsDomain ev.range := inferInstance
    let valHom : ev.range →+* F := ev.range.toSubring.subtype
    have hval_inj : Function.Injective valHom := Subtype.val_injective
    let emb : FractionRing ev.range →+* F := IsFractionRing.lift hval_inj
    have hemb_mem : ∀ y : F, y ∈ emb.fieldRange := by
      let S : Subfield F := emb.fieldRange
      have hev_le : ∀ x ∈ ev.range, x ∈ S := fun x hx ↦
        ⟨algebraMap ev.range (FractionRing ev.range) ⟨x, hx⟩,
          IsFractionRing.lift_algebraMap hval_inj ⟨x, hx⟩⟩
      have hRat_le : (algebraMap (RatFunc K) F).fieldRange ≤ S := by
        rintro _ ⟨q, rfl⟩
        obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial K) q
        rw [map_div₀, ← IsScalarTower.algebraMap_apply (LaurentPolynomial K) (RatFunc K) F,
          ← IsScalarTower.algebraMap_apply (LaurentPolynomial K) (RatFunc K) F]
        exact div_mem (hev_le _ (hL_le_ev r)) (hev_le _ (hL_le_ev s))
      have hu_memS : u ∈ S := hev_le u ⟨LaurentPolynomial.T 1, hev_T_one⟩
      have htop : (IntermediateField.adjoin (RatFunc K) ({u} : Set F)).toSubfield ≤ S := by
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr (Set.union_subset hRat_le ?_)
        simpa using hu_memS
      exact fun y ↦ htop (by rw [hF_eq_adjoin]; trivial)
    let eqv : FractionRing ev.range ≃+* F :=
      RingEquiv.ofBijective emb ⟨emb.injective, fun y ↦ hemb_mem y⟩
    have hcomm : ∀ x : ev.range, eqv (algebraMap ev.range (FractionRing ev.range) x) = (x : F) :=
      IsFractionRing.lift_algebraMap hval_inj
    let aeqv : FractionRing ev.range ≃ₐ[ev.range] F := AlgEquiv.ofRingEquiv (f := eqv) hcomm
    exact IsFractionRing.of_algEquiv aeqv
  have hic_ev : IsIntegrallyClosed ev.range := by
    have : IsIntegrallyClosed (LaurentPolynomial K) := isIntegrallyClosed_laurentPolynomial
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective ev hev_inj).toRingEquiv
  have hB₀_le : ∀ b : integralClosure (LaurentPolynomial K) F, (b : F) ∈ ev.range := by
    intro b
    have hintL : _root_.IsIntegral (LaurentPolynomial K) (b : F) := b.2
    let : Algebra (LaurentPolynomial K) ev.range :=
      ((algebraMap (LaurentPolynomial K) F).codRestrict ev.range.toSubring hL_le_ev).toAlgebra
    have : IsScalarTower (LaurentPolynomial K) ev.range F := .of_algebraMap_eq fun _ ↦ rfl
    have hint_ev : _root_.IsIntegral ev.range (b : F) := hintL.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp hic_ev hint_ev
    rw [← hy]; exact y.2
  let eEv : LaurentPolynomial K ≃ₐ[K] ev.range := AlgEquiv.ofInjective ev hev_inj
  let inclB₀ : integralClosure (LaurentPolynomial K) F →ₐ[K] ev.range :=
    ((Subalgebra.val (integralClosure (LaurentPolynomial K) F)).restrictScalars K).codRestrict
      ev.range hB₀_le
  let φ : integralClosure (LaurentPolynomial K) F →ₐ[K] LaurentPolynomial K :=
    eEv.symm.toAlgHom.comp inclB₀
  refine ⟨φ, ?_⟩
  apply hev_inj
  have h1 : ev (φ (algebraMap (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)
      (LaurentPolynomial.T 1))) = algebraMap (LaurentPolynomial K) F (LaurentPolynomial.T 1) := by
    change (eEv (eEv.symm
      (inclB₀ (algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.T 1)))) : F) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [h1, halg, laurentToRatFunc_T_one, hev_T_d]

/-- **One-dimensional tame classification (normal domain case)**: over an algebraically closed
field `K`, let `F / RatFunc K` be a finite separable field extension with a compatible
`LaurentPolynomial K`-algebra structure (`algebraMap = algebraMap ∘ laurentToRatFunc K`). If the
integral closure `B₀` of `LaurentPolynomial K` in `F` is a tame finite étale covering of
`Spec (LaurentPolynomial K)`, then `d := [F : RatFunc K]` is tame (`IsTameIndex (ringChar K) d`)
and there exists a `K`-algebra homomorphism `B₀ →ₐ[K] LaurentPolynomial K` sending
`T 1 ↦ (T 1)^d`. -/
theorem exists_laurentPow_hom_of_isTameFiniteEtaleCover_domain (K : Type u) [Field K]
    [IsAlgClosed K] (F : Type u) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Algebra (LaurentPolynomial K) F]
    [IsScalarTower K (LaurentPolynomial K) F]
    (halg : ∀ r : LaurentPolynomial K,
      algebraMap (LaurentPolynomial K) F r = algebraMap (RatFunc K) F (laurentToRatFunc K r))
    [Algebra.Etale (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)]
    (htame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F))))) :
    IsTameIndex (ringChar K) (Module.finrank (RatFunc K) F) ∧
      ∃ φ : integralClosure (LaurentPolynomial K) F →ₐ[K] LaurentPolynomial K,
        φ (algebraMap (LaurentPolynomial K) (integralClosure (LaurentPolynomial K) F)
          (LaurentPolynomial.T 1)) = LaurentPolynomial.T (Module.finrank (RatFunc K) F : ℤ) := by
  classical
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsScalarTower (LaurentPolynomial K) (RatFunc K) F := .of_algebraMap_eq halg
  have hF : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  have hex : IsIntegrallyClosedIn K F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  let P₀ : TauCeti.Place K (RatFunc K) := TauCeti.Place.adicOfIrreducible (irreducible_X (R := K))
  let Pinf : TauCeti.Place K (RatFunc K) := TauCeti.Place.infty K
  have hdiff_zero : ∀ Q : TauCeti.Place K F,
      Q.restrict K (RatFunc K) ≠ P₀ → Q.restrict K (RatFunc K) ≠ Pinf →
      TauCeti.Place.differentExponent K (RatFunc K) Q = 0 :=
    fun Q h0 hinf ↦ differentExponent_eq_zero_of_etale_laurent K F halg Q h0 hinf
  have hall_tame : ∀ Q : TauCeti.Place K F, TauCeti.Place.IsTame K (RatFunc K) Q := by
    intro Q
    by_cases h0 : Q.restrict K (RatFunc K) = P₀
    · exact isTame_of_restrict_eq_zero_or_infty K F halg htame P₀ (Or.inl rfl) Q h0
    · by_cases hinf : Q.restrict K (RatFunc K) = Pinf
      · exact isTame_of_restrict_eq_zero_or_infty K F halg htame Pinf (Or.inr rfl) Q hinf
      · have hd0 := hdiff_zero Q h0 hinf
        have he1 : TauCeti.Place.ramificationIdx (RatFunc K) Q = 1 := by
          have hle := TauCeti.Place.ramificationIdx_le_differentExponent_add_one K (RatFunc K) Q
          have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc K) Q
          omega
        exact (TauCeti.Divisor.coeff_different_add_one_eq_ramificationIdx_iff
          (TauCeti.IsFunctionField.ratFunc K) Q).mp (by
            rw [TauCeti.Divisor.coeff_different, hd0, he1]; rfl)
  let d := Module.finrank (RatFunc K) F
  have hd_pos : 0 < d := Module.finrank_pos
  have hdeg_eq_one : ∀ Q : TauCeti.Place K F, Q.degree = 1 := fun Q ↦
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hreldeg_eq_one : ∀ Q : TauCeti.Place K F,
      TauCeti.Place.relativeDegree K (RatFunc K) Q = 1 := fun Q ↦ by
    have h1 := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
      K (RatFunc K) Q
    rw [Module.finrank_self, one_mul, hdeg_eq_one Q,
      (Q.restrict K (RatFunc K)).degree_eq_one_of_isAlgClosed_of_isFunctionField
        (TauCeti.IsFunctionField.ratFunc K), mul_one] at h1
    exact h1.symm
  let s₀ : Finset (TauCeti.Place K F) :=
    (TauCeti.Place.finite_setOf_restrict_eq K (RatFunc K) P₀).toFinset
  let sinf : Finset (TauCeti.Place K F) :=
    (TauCeti.Place.finite_setOf_restrict_eq K (RatFunc K) Pinf).toFinset
  have hs₀_mem : ∀ Q : TauCeti.Place K F, Q ∈ s₀ ↔ Q.restrict K (RatFunc K) = P₀ := fun Q ↦ by
    simp [s₀]
  have hsinf_mem : ∀ Q : TauCeti.Place K F, Q ∈ sinf ↔ Q.restrict K (RatFunc K) = Pinf := fun Q ↦ by
    simp [sinf]
  have hP0_ne_Pinf : P₀ ≠ Pinf := by
    intro h
    have h1 := congrArg (fun P : TauCeti.Place K (RatFunc K) ↦ P.ord (RatFunc.X : RatFunc K)) h
    rw [TauCeti.Place.ord_adicOfIrreducible_X_self, TauCeti.Place.ord_infty,
      ← RatFunc.algebraMap_X, RatFunc.intDegree_polynomial, Polynomial.natDegree_X] at h1
    omega
  have hdisj : Disjoint s₀ sinf := by
    rw [Finset.disjoint_left]
    intro Q hQ0 hQinf
    exact hP0_ne_Pinf (((hs₀_mem Q).mp hQ0).symm.trans ((hsinf_mem Q).mp hQinf))
  have hsum₀ : ∑ Q ∈ s₀, TauCeti.Place.ramificationIdx (RatFunc K) Q = d := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      K (RatFunc K) P₀ hs₀_mem
    simpa only [hreldeg_eq_one, mul_one] using h
  have hsuminf : ∑ Q ∈ sinf, TauCeti.Place.ramificationIdx (RatFunc K) Q = d := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      K (RatFunc K) Pinf hsinf_mem
    simpa only [hreldeg_eq_one, mul_one] using h
  have hdiff_eq : TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K) =
      TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) :=
    ((TauCeti.Divisor.tameDifferent_eq_different_iff K F (TauCeti.IsFunctionField.ratFunc K)).mpr
      hall_tame).symm
  have hdeg_diff : TauCeti.Divisor.degree
      (TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K)) =
      (d : ℤ) - s₀.card + ((d : ℤ) - sinf.card) := by
    rw [hdiff_eq, TauCeti.Divisor.degree_eq_sum_support]
    have hsub : (TauCeti.Divisor.tameDifferent K F
        (TauCeti.IsFunctionField.ratFunc K)).support ⊆ s₀ ∪ sinf := by
      intro Q hQ
      rw [Finsupp.mem_support_iff] at hQ
      have hcoeff : (TauCeti.Divisor.tameDifferent K F
          (TauCeti.IsFunctionField.ratFunc K)) Q =
          (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) - 1 :=
        TauCeti.Divisor.coeff_tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) Q
      rw [hcoeff] at hQ
      by_contra hnot
      rw [Finset.mem_union, hs₀_mem, hsinf_mem, not_or] at hnot
      have hd0 := hdiff_zero Q hnot.1 hnot.2
      have hle := TauCeti.Place.ramificationIdx_le_differentExponent_add_one K (RatFunc K) Q
      have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc K) Q
      omega
    have hzero : ∀ Q ∈ s₀ ∪ sinf,
        Q ∉ (TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K)).support →
        (TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K)) Q *
          (Q.degree : ℤ) = 0 := by
      intro Q _ hQ
      rw [Finsupp.notMem_support_iff.mp hQ, zero_mul]
    rw [Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
    have hterm : ∀ Q : TauCeti.Place K F,
        (TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K)) Q * (Q.degree : ℤ) =
          (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) - 1 := fun Q ↦ by
      rw [hdeg_eq_one Q, Nat.cast_one, mul_one]
      exact TauCeti.Divisor.coeff_tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) Q
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcast₀ : ∑ Q ∈ s₀, (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) = (d : ℤ) := by
      exact_mod_cast hsum₀
    have hcastinf : ∑ Q ∈ sinf, (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) = (d : ℤ) := by
      exact_mod_cast hsuminf
    rw [hcast₀, hcastinf]
  have hhurwitz := TauCeti.hurwitz_genus_formula_ratFunc (k := K) (F := F) hex
  rw [hdeg_diff] at hhurwitz
  have hs₀_pos : 1 ≤ s₀.card := by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (TauCeti.IsFunctionField.ratFunc K) hF P₀
    exact Finset.card_pos.mpr ⟨Q, (hs₀_mem Q).mpr hQ⟩
  have hsinf_pos : 1 ≤ sinf.card := by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (TauCeti.IsFunctionField.ratFunc K) hF Pinf
    exact Finset.card_pos.mpr ⟨Q, (hsinf_mem Q).mpr hQ⟩
  have hgenus : TauCeti.genus K F = 0 := by omega
  have hs₀_card : s₀.card = 1 := by omega
  have hsinf_card : sinf.card = 1 := by omega
  obtain ⟨Q₀, hQ₀_eq⟩ := Finset.card_eq_one.mp hs₀_card
  obtain ⟨Qinf, hQinf_eq⟩ := Finset.card_eq_one.mp hsinf_card
  have hQ₀_restr : Q₀.restrict K (RatFunc K) = P₀ := (hs₀_mem Q₀).mp (by rw [hQ₀_eq]; simp)
  have hQinf_restr : Qinf.restrict K (RatFunc K) = Pinf :=
    (hsinf_mem Qinf).mp (by rw [hQinf_eq]; simp)
  have hQ₀_uniq : ∀ Q : TauCeti.Place K F, Q.restrict K (RatFunc K) = P₀ → Q = Q₀ := fun Q hQ ↦
    Finset.mem_singleton.mp (hQ₀_eq ▸ (hs₀_mem Q).mpr hQ)
  have hQinf_uniq : ∀ Q : TauCeti.Place K F, Q.restrict K (RatFunc K) = Pinf → Q = Qinf :=
    fun Q hQ ↦ Finset.mem_singleton.mp (hQinf_eq ▸ (hsinf_mem Q).mpr hQ)
  have heQ₀ : TauCeti.Place.ramificationIdx (RatFunc K) Q₀ = d := by
    rw [hQ₀_eq, Finset.sum_singleton] at hsum₀; exact hsum₀
  have heQinf : TauCeti.Place.ramificationIdx (RatFunc K) Qinf = d := by
    rw [hQinf_eq, Finset.sum_singleton] at hsuminf; exact hsuminf
  have htame_d : IsTameIndex (ringChar K) d := by
    have hnotdvd : ¬ ringChar K ∣ d := by
      have hiff := (TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K (RatFunc K) Q₀
        (TauCeti.IsFunctionField.ratFunc K) (ringChar K)).mp (hall_tame Q₀)
      rwa [heQ₀] at hiff
    rw [isTameIndex_iff]
    refine ⟨hd_pos, ?_⟩
    by_cases hp : ringChar K = 0
    · exact Or.inl hp
    · exact Or.inr hnotdvd
  -- Riemann's theorem + degree-zero principality yield `u ∈ Fˣ` with `u^d = X` and `Q₀.ord u = 1`.
  let D : TauCeti.Divisor K F := WeilDivisor.ofPoint Q₀ - WeilDivisor.ofPoint Qinf
  have hdegD : TauCeti.Divisor.degree D = 0 := by
    rw [map_sub]
    have hd1 : TauCeti.Divisor.degree (WeilDivisor.ofPoint Q₀) = 1 := by
      rw [TauCeti.Divisor.degree_eq_sum_support, WeilDivisor.support_ofPoint, Finset.sum_singleton]
      change (WeilDivisor.ofPoint Q₀).coeff Q₀ * (Q₀.degree : ℤ) = 1
      rw [WeilDivisor.coeff_ofPoint_self, hdeg_eq_one Q₀, Nat.cast_one, mul_one]
    have hd2 : TauCeti.Divisor.degree (WeilDivisor.ofPoint Qinf) = 1 := by
      rw [TauCeti.Divisor.degree_eq_sum_support, WeilDivisor.support_ofPoint, Finset.sum_singleton]
      change (WeilDivisor.ofPoint Qinf).coeff Qinf * (Qinf.degree : ℤ) = 1
      rw [WeilDivisor.coeff_ofPoint_self, hdeg_eq_one Qinf, Nat.cast_one, mul_one]
    rw [hd1, hd2, sub_self]
  have hdimD : 1 ≤ TauCeti.Divisor.dim D := by
    have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim hF D
    rw [hdegD, hgenus] at hrr
    omega
  obtain ⟨t, ht⟩ :=
    (TauCeti.Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hdegD).mp hdimD
  let xF : Fˣ := Units.mk0 (algebraMap (RatFunc K) F RatFunc.X)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero)
  have hQ_ne : Q₀ ≠ Qinf := fun h ↦ hP0_ne_Pinf (hQ₀_restr.symm.trans (h ▸ hQinf_restr))
  have hdiv_eq : TauCeti.Divisor.principal hF (t ^ d / xF) = 0 := by
    apply WeilDivisor.ext
    intro Q
    rw [TauCeti.Divisor.coeff_principal, WeilDivisor.coeff_zero]
    have ht_ord : Q.ord (t : F) =
        (WeilDivisor.ofPoint Q₀).coeff Q - (WeilDivisor.ofPoint Qinf).coeff Q := by
      have h1 := congrArg (fun W : TauCeti.Divisor K F ↦ W.coeff Q) ht
      rw [TauCeti.Divisor.coeff_principal] at h1
      exact h1
    have hx_ord : Q.ord (xF : F) =
        (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) *
          (Q.restrict K (RatFunc K)).ord (RatFunc.X : RatFunc K) :=
      TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Q RatFunc.X
    have hdiv_ord : Q.ord ((t ^ d / xF : Fˣ) : F) = (d : ℤ) * Q.ord (t : F) - Q.ord (xF : F) := by
      rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Q.ord_div (pow_ne_zero d t.ne_zero) xF.ne_zero, Q.ord_pow]
    rw [hdiv_ord, ht_ord, hx_ord]
    by_cases hQ0 : Q = Q₀
    · subst hQ0
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQ_ne, hQ₀_restr, heQ₀,
        TauCeti.Place.ord_adicOfIrreducible_X_self]
      ring
    · by_cases hQinf : Q = Qinf
      · subst hQinf
        rw [WeilDivisor.coeff_ofPoint_of_ne hQ0, WeilDivisor.coeff_ofPoint_self, hQinf_restr,
          heQinf, TauCeti.Place.ord_infty, ← RatFunc.algebraMap_X, RatFunc.intDegree_polynomial,
          Polynomial.natDegree_X]
        ring
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ0, WeilDivisor.coeff_ofPoint_of_ne hQinf,
          TauCeti.Place.ord_X_eq_zero_of_ne
            (fun h ↦ hQ0 (hQ₀_uniq Q h)) (fun h ↦ hQinf (hQinf_uniq Q h))]
        ring
  obtain ⟨c, hc⟩ := (TauCeti.Divisor.principal_eq_zero_iff hF hex (t ^ d / xF)).mp hdiv_eq
  have hc_ne : c ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hc
    exact (t ^ d / xF).ne_zero hc.symm
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hd_pos
  have ha_ne : a ≠ 0 := fun h ↦ hc_ne (by rw [← ha, h, zero_pow hd_pos.ne'])
  let u : F := (t : F) / algebraMap K F a
  have hu_pow : u ^ d = algebraMap (RatFunc K) F RatFunc.X := by
    have htd : (t : F) ^ d = algebraMap K F c * algebraMap (RatFunc K) F RatFunc.X := by
      have h1 : (t : F) ^ d / algebraMap (RatFunc K) F RatFunc.X = algebraMap K F c := by
        simpa [xF] using hc.symm
      exact (div_eq_iff xF.ne_zero).mp h1
    rw [div_pow, ← map_pow, ha, htd, mul_div_cancel_left₀ _
      ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hc_ne)]
  have hu_ord : Q₀.ord u = 1 := by
    have ha_map : algebraMap K F a ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr ha_ne
    rw [Q₀.ord_div t.ne_zero ha_map, Q₀.ord_algebraMap, sub_zero]
    have h1 := congrArg (fun W : TauCeti.Divisor K F ↦ W.coeff Q₀) ht
    rw [TauCeti.Divisor.coeff_principal] at h1
    change Q₀.ord (t : F) =
      (WeilDivisor.ofPoint Q₀).coeff Q₀ - (WeilDivisor.ofPoint Qinf).coeff Q₀ at h1
    rw [h1, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQ_ne, sub_zero]
  exact ⟨htame_d, exists_laurentPow_hom_of_root_X K F halg Q₀ hQ₀_restr heQ₀ u hu_pow hu_ord⟩

/-- **One-dimensional tame classification (arbitrary surjective cover)**: over an algebraically
closed field `K`, for any surjective tame finite étale covering `f : Y ⟶ Spec K[T, T⁻¹]`, there
exists a tame exponent `d` (`IsTameIndex (ringChar K) d`) and a morphism
`s : Spec K[T, T⁻¹] ⟶ Y` such that `s ≫ f = Spec.map (T ↦ T^d)`. -/
theorem exists_laurentPow_lift_of_isTameFiniteEtaleCover (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} {f : Y ⟶ Spec (.of (LaurentPolynomial K))}
    (hf : IsTameFiniteEtaleCover f) [Surjective f] :
    ∃ (d : ℕ) (_ : IsTameIndex (ringChar K) d) (s : Spec (.of (LaurentPolynomial K)) ⟶ Y),
      s ≫ f = Spec.map (CommRingCat.ofHom
        (TauCeti.laurentEval (R := K)
          (Units.mkOfMulEqOne (LaurentPolynomial.T (d : ℤ)) (LaurentPolynomial.T (-(d : ℤ)))
            (by
              rw [← LaurentPolynomial.T_add, add_neg_cancel,
                LaurentPolynomial.T_zero]))).toRingHom) := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial
  have : IsIntegrallyClosed (LaurentPolynomial K) := isIntegrallyClosed_laurentPolynomial
  obtain ⟨F, _, _, _, _, _, _, _, hB₀_et, ι, hι_eq, hB₀_tame, _⟩ :=
    exists_normal_domain_factor_of_isTameFiniteEtaleCover hf
  let : Algebra (LaurentPolynomial K) (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial K) (RatFunc K) := isFractionRing_laurentToRatFunc K
  let eFrac : RatFunc K ≃ₐ[LaurentPolynomial K] FractionRing (LaurentPolynomial K) :=
    IsLocalization.algEquiv (nonZeroDivisors (LaurentPolynomial K))
      (RatFunc K) (FractionRing (LaurentPolynomial K))
  let : Algebra (RatFunc K) (FractionRing (LaurentPolynomial K)) := eFrac.toRingHom.toAlgebra
  let : Algebra (RatFunc K) F :=
    ((algebraMap (FractionRing (LaurentPolynomial K)) F).comp eFrac.toRingHom).toAlgebra
  have : IsScalarTower (RatFunc K) (FractionRing (LaurentPolynomial K)) F :=
    .of_algebraMap_eq fun _ ↦ rfl
  have halg : ∀ r : LaurentPolynomial K,
      algebraMap (LaurentPolynomial K) F r = algebraMap (RatFunc K) F (laurentToRatFunc K r) :=
    fun r ↦ by
      change algebraMap (LaurentPolynomial K) F r =
        algebraMap (FractionRing (LaurentPolynomial K)) F (eFrac (algebraMap _ _ r))
      rw [eFrac.commutes, IsScalarTower.algebraMap_apply (LaurentPolynomial K)
        (FractionRing (LaurentPolynomial K)) F]
  let : Algebra K F :=
    ((algebraMap (LaurentPolynomial K) F).comp (algebraMap K (LaurentPolynomial K))).toAlgebra
  have : IsScalarTower K (LaurentPolynomial K) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun c ↦ by
    change algebraMap (LaurentPolynomial K) F (algebraMap K (LaurentPolynomial K) c) =
      algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c)
    rw [halg]
    congr 1
    exact (laurentToRatFunc K).commutes c
  have : FiniteDimensional (RatFunc K) (FractionRing (LaurentPolynomial K)) :=
    Module.Finite.of_surjective
      (AlgEquiv.ofRingEquiv (f := eFrac.toRingEquiv) (fun _ ↦ rfl)).toLinearMap eFrac.surjective
  have : FiniteDimensional (RatFunc K) F :=
    Module.Finite.trans (FractionRing (LaurentPolynomial K)) F
  have : Algebra.IsSeparable (RatFunc K) F :=
    Algebra.IsSeparable.of_equiv_equiv eFrac.symm.toRingEquiv (RingEquiv.refl F)
      (RingHom.ext fun x ↦ by
        change algebraMap (FractionRing (LaurentPolynomial K)) F (eFrac (eFrac.symm x)) =
          algebraMap (FractionRing (LaurentPolynomial K)) F x
        rw [eFrac.apply_symm_apply])
  obtain ⟨hd_tame, φ, hφ_T⟩ :=
    exists_laurentPow_hom_of_isTameFiniteEtaleCover_domain K F halg hB₀_tame
  let d := Module.finrank (RatFunc K) F
  let uTd : (LaurentPolynomial K)ˣ :=
    Units.mkOfMulEqOne (LaurentPolynomial.T (d : ℤ)) (LaurentPolynomial.T (-(d : ℤ)))
      (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  let powHom : LaurentPolynomial K →ₐ[K] LaurentPolynomial K := TauCeti.laurentEval (R := K) uTd
  have hφ_comp : φ.comp
      ((Algebra.ofId (LaurentPolynomial K)
        (integralClosure (LaurentPolynomial K) F)).restrictScalars K) = powHom := by
    apply TauCeti.laurentEvalEquiv.symm.injective
    apply Units.ext
    simp only [TauCeti.laurentEvalEquiv_symm_apply, AlgHom.comp_apply, powHom,
      TauCeti.laurentEval_T_one]
    exact hφ_T
  refine ⟨d, hd_tame, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ι, ?_⟩
  rw [Category.assoc, hι_eq, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact congrFun (congrArg DFunLike.coe hφ_comp) r

end OneDimClassification

end AlgebraicGeometry.FiniteEtale
