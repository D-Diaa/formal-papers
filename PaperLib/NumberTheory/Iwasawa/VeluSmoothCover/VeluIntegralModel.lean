/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.VeluSmoothCover.VeluRationalModel
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CanonicalSubgroupReduction

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Krull Normality, Vandermonde Integrality, and Valuation-Ring Velu Reduction

This module builds the commutative-algebraic and valuation-theoretic engine for extending generic
Velu $p$-isogeny rational presentations integrally over `WFin L p h4`:

1. **Krull height-one intersection on `WFin`**: `WFin L p h4` is a Noetherian integrally closed
   domain with fraction field `HeckeSplitField L p h4`, so integrality and invertibility reduce to
   dominating valuation subrings at height-one primes.
2. **Vandermonde, Gauss primitivity, paired lifting, and coordinate-ring power reduction**:
   polynomial integrality via Vandermonde matrices, valuation-ring Gauss primitivity, paired
   integral point lifting with unit `y`-differences (uniform across all characteristics including
   `2` and `3`), and bounded-degree reduction of `Y^n` in `W.toAffine.CoordinateRing`.
3. **Non-canonical / prime-to-`p` valuation-ring Velu integrality**: whenever a finite subgroup
   `C ≤ W[p]` maps bijectively under reduction onto `C_k ≤ W_k[p]`, the normalized Velu rational
   presentation `(F_C, N_x, N_{y,1}, N_{y,0})` has all coefficients in `v.valuationSubring` with
   unit constant term `IsUnit (F_C.eval 0)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Polynomial IsLocalRing WeierstrassCurve
open PaperLib TauCeti
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

open scoped Matrix BigOperators nonZeroDivisors WeierstrassCurve

namespace PaperLib.NumberTheory.Iwasawa.VeluSmoothCover

/-! ### Section 1: Normality, Noetherianity, and Krull Height-One Intersection on `WFin` -/

section KrullWFin

/-- `WFin L p h4` is a Noetherian ring whenever `p` is prime. -/
theorem isNoetherianRing_wFin (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) (hp : p.Prime) :
    IsNoetherianRing (WFin L p h4) := by
  have _ : IsDomain (AwayLevel L) := isDomain_awayLevel L
  have _ : IsPrincipalIdealRing (AwayLevel L) :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  have _ : IsNoetherianRing (AwayLevel L)[X] := inferInstance
  let instAlgJ : Algebra (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    (y1JAlgHom (AwayLevel L) L).toRingHom.toAlgebra
  let _ : Module (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) := instAlgJ.toModule
  have _ : Module.Finite (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
  have _ : IsNoetherian (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    isNoetherian_of_isNoetherianRing_of_finite (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L)
  have _ : IsNoetherianRing (Y1CoordRing (AwayLevel L) L) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower (AwayLevel L)[X] ‹_›)
  have _ : Module.Finite (Y1CoordRing (AwayLevel L) L) (WFin L p h4) :=
    moduleFinite_wFin L p h4 hp
  have _ : IsNoetherian (Y1CoordRing (AwayLevel L) L) (WFin L p h4) :=
    isNoetherian_of_isNoetherianRing_of_finite (Y1CoordRing (AwayLevel L) L) (WFin L p h4)
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (Y1CoordRing (AwayLevel L) L) ‹_›)

/-- `HeckeSplitField L p h4` is the fraction field of `WFin L p h4` via `wFinToField`. -/
theorem isFractionRing_wFin (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) (hp : p.Prime) :
    let _ : Algebra (WFin L p h4) (HeckeSplitField L p h4) := (wFinToField L p h4).toAlgebra
    IsFractionRing (WFin L p h4) (HeckeSplitField L p h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : IsDomain (AwayLevel L) := isDomain_awayLevel L
  let R := AwayLevel L
  let K₀ := Y1FunctionField ℚ L
  let K_W := HeckeSplitField L p h4
  let _ : Algebra (WFin L p h4) K_W := (wFinToField L p h4).toAlgebra
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing R ℚ := isFractionRing_awayLevel_rat L
  let _ : Algebra R[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (localizationAwayIntToRat L))).toAlgebra
  have _ : IsFractionRing R[X] (RatFunc ℚ) := isFractionRing_polynomial_ratFunc (A := R) (K := ℚ)
  let _ : Algebra (Y1CoordRing R L) K_W := (y1CoordAwayToSplitField L p h4).toAlgebra
  let instAlgJR : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
  let _ : Module R[X] (Y1CoordRing R L) := instAlgJR.toModule
  let instAlgRX : Algebra R[X] K_W :=
    ((y1CoordAwayToSplitField L p h4).comp (y1JAlgHom R L).toRingHom).toAlgebra
  have _ : IsScalarTower R[X] (Y1CoordRing R L) K_W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fJ : RatFunc ℚ →+* K₀ :=
    @AlgHom.toRingHom ℚ (RatFunc ℚ) K₀ _ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _
      (y1JRatFuncHom (algebraMap ℚ ℂ) L h4)
  let _ : Algebra (RatFunc ℚ) K₀ := fJ.toAlgebra
  let _ : Module (RatFunc ℚ) K₀ := Algebra.toModule
  let _ : Algebra (RatFunc ℚ) K_W := ((algebraMap K₀ K_W).comp fJ).toAlgebra
  let _ : Module (RatFunc ℚ) K_W := Algebra.toModule
  have _ : IsScalarTower (RatFunc ℚ) K₀ K_W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R[X] (RatFunc ℚ) K_W := by
    refine IsScalarTower.of_algebraMap_eq fun q ↦ ?_
    change y1CoordAwayToSplitField L p h4 (y1JAlgHom R L q) =
      algebraMap K₀ K_W (fJ (algebraMap ℚ[X] (RatFunc ℚ) (q.map (localizationAwayIntToRat L))))
    rw [y1CoordAwayToSplitField_apply]
    congr 1
    rw [y1CoordAwayToFunctionField_apply]
    have hfJ : fJ (algebraMap ℚ[X] (RatFunc ℚ) (q.map (localizationAwayIntToRat L))) =
        algebraMap (Y1CoordRing ℚ L) K₀ (y1JAlgHom ℚ L (q.map (localizationAwayIntToRat L))) :=
      y1JRatFuncHom_algebraMap (algebraMap ℚ ℂ) L h4 (q.map (localizationAwayIntToRat L))
    rw [hfJ]
    congr 1
    exact DFunLike.congr_fun (y1CoordRingMap_comp_y1JAlgHom (localizationAwayIntToRat L) L h4) q
  have _ : FiniteDimensional (RatFunc ℚ) K₀ := by
    change @Module.Finite (RatFunc ℚ) (Y1FunctionField ℚ L) _ _
      (y1JRatFuncHom (algebraMap ℚ ℂ) L h4).toAlgebra.toModule
    exact finiteDimensional_y1FunctionField_ratFunc (algebraMap ℚ ℂ) L h4
  have _ : FiniteDimensional K₀ K_W := finiteDimensional_heckeSplitField L p h4 hp
  have _ : FiniteDimensional (RatFunc ℚ) K_W := Module.Finite.trans K₀ K_W
  have _ : Algebra.IsAlgebraic (RatFunc ℚ) K_W := Algebra.IsAlgebraic.of_finite (RatFunc ℚ) K_W
  have _ : Module.Finite R[X] (Y1CoordRing R L) :=
    RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
  have _ : Algebra.IsIntegral R[X] (Y1CoordRing R L) := Algebra.IsIntegral.of_finite _ _
  let _ : CommRing ↥(integralClosure R[X] K_W) :=
    @Subalgebra.toCommRing R[X] K_W _ _ instAlgRX (integralClosure R[X] K_W)
  have hfin_int : IsFractionRing (integralClosure R[X] K_W) K_W :=
    IsIntegralClosure.isFractionRing_of_finite_extension R[X] (RatFunc ℚ) K_W
      (integralClosure R[X] K_W)
  have heq : ∀ z : K_W, z ∈ Set.range (wFinToField L p h4) ↔ z ∈ integralClosure R[X] K_W := by
    intro z
    refine (mem_range_wFinToField_iff L p h4 z).trans ?_
    exact ⟨fun hz ↦ isIntegral_trans (R := R[X]) (A := Y1CoordRing R L) (x := z) hz,
      fun hz ↦ hz.tower_top⟩
  refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
      (injective_wFinToField L p h4 (h0.trans (map_zero _).symm)),
    fun z ↦ ?_, fun hab ↦ ⟨1, by simp [injective_wFinToField L p h4 hab]⟩⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure R[X] K_W)) z
  obtain ⟨aw, haw⟩ := (heq a.1).mpr a.2
  obtain ⟨bw, hbw⟩ := (heq b.1.1).mpr b.1.2
  have hbw_nz : bw ∈ nonZeroDivisors (WFin L p h4) := mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hb0 : b.1 = 0 := Subtype.ext (by change b.1.1 = 0; rw [← hbw, h0, map_zero])
    exact nonZeroDivisors.ne_zero b.2 hb0
  refine ⟨(aw, ⟨bw, hbw_nz⟩), ?_⟩
  change z * wFinToField L p h4 bw = wFinToField L p h4 aw
  rw [haw, hbw]
  exact hab

/-- `WFin L p h4` is integrally closed in its fraction field. -/
theorem isIntegrallyClosed_wFin (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) (hp : p.Prime) :
    IsIntegrallyClosed (WFin L p h4) := by
  let _ : Algebra (WFin L p h4) (HeckeSplitField L p h4) := (wFinToField L p h4).toAlgebra
  have _ : IsFractionRing (WFin L p h4) (HeckeSplitField L p h4) := isFractionRing_wFin L p h4 hp
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L p h4) :=
    (y1CoordAwayToSplitField L p h4).toAlgebra
  have _ : IsScalarTower (Y1CoordRing (AwayLevel L) L) (WFin L p h4) (HeckeSplitField L p h4) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (wFinToField_algebraMap L p h4 x).symm
  have _ : Module.Finite (Y1CoordRing (AwayLevel L) L) (WFin L p h4) :=
    moduleFinite_wFin L p h4 hp
  have _ : Algebra.IsIntegral (Y1CoordRing (AwayLevel L) L) (WFin L p h4) :=
    Algebra.IsIntegral.of_finite _ _
  refine (isIntegrallyClosed_iff (HeckeSplitField L p h4)).mpr fun {z} hz ↦ ?_
  have hz' : IsIntegral (Y1CoordRing (AwayLevel L) L) z :=
    isIntegral_trans (R := Y1CoordRing (AwayLevel L) L) (A := WFin L p h4) (x := z) hz
  exact (mem_range_wFinToField_iff L p h4 z).mpr hz'

/-- **Krull's height-one intersection theorem** for any Noetherian integrally closed domain:
an element `z` of its fraction field lies in `R` once it lies in every height-one localization
`Localization.AtPrime P`. -/
theorem exists_algebraMap_eq_of_forall_height_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {z : K}
    (hloc : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      ∃ (y : Localization.AtPrime P),
        IsLocalization.lift (M := P.primeCompl)
          (g := algebraMap R K) (fun s ↦ IsUnit.mk0 _ fun h0 ↦ s.2 <| by
            have := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
            rw [this]; exact P.zero_mem) y = z) :
    ∃ r : R, algebraMap R K r = z := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  by_cases hab : a ∈ Ideal.span {b}
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hab
    exact ⟨r, by rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hr]⟩
  exfalso
  have hS : Module.SatisfiesSerreS 2 R R :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨inferInstance,
        isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
  obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (Ideal.Quotient.mk (Ideal.span {b}) a) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have _ : P.IsPrime := hPass.isPrime
  have hP1 : P.height = 1 := hS.height_eq_one_of_isAssociatedPrime_quotient_span_singleton hb hPass
  obtain ⟨y, hy⟩ := hloc P hP1
  let fP : Localization.AtPrime P →+* K := IsLocalization.lift (M := P.primeCompl)
    (g := algebraMap R K) (fun s ↦ IsUnit.mk0 _ fun h0 ↦ s.2 <| by
      have := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
      rw [this]; exact P.zero_mem)
  have hfP_mk' (c : R) (s : P.primeCompl) :
      fP (IsLocalization.mk' (Localization.AtPrime P) c s) * algebraMap R K s.1 =
        algebraMap R K c := by
    have hspec := congrArg fP (IsLocalization.mk'_spec (S := Localization.AtPrime P) c s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hspec
    exact hspec
  have hfP_inj : Function.Injective fP := fun u v huv ↦ by
    obtain ⟨⟨c₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl u
    obtain ⟨⟨c₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl v
    have hmul : algebraMap R K (s₂.1 * c₁) = algebraMap R K (s₁.1 * c₂) := by
      rw [map_mul, map_mul, mul_comm (algebraMap R K s₂.1), ← hfP_mk' c₁ s₁,
        mul_comm (algebraMap R K s₁.1), ← hfP_mk' c₂ s₂, huv]
      ring
    exact (IsLocalization.mk'_eq_iff_eq (M := P.primeCompl) (S := Localization.AtPrime P)).mpr
      (congrArg (algebraMap R (Localization.AtPrime P)) (IsFractionRing.injective R K hmul))
  have hyb : y * algebraMap R (Localization.AtPrime P) b =
      algebraMap R (Localization.AtPrime P) a := by
    apply hfP_inj
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, hy]
    exact IsLocalization.mk'_spec K a ⟨b, hb⟩
  have hmem : algebraMap R (Localization.AtPrime P) a ∈
      (Ideal.span {b}).map (algebraMap R (Localization.AtPrime P)) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨y, hyb⟩
  obtain ⟨s, hs, hsa⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P) _ _).1
      hmem
  exact hs (hle (TauCeti.Ideal.Quotient.mem_colon_singleton_mk.mpr hsa))

/-- Every height-one localization of a Noetherian normal domain is a DVR, hence valuation-closed
in any valuation subring dominating it inside an algebraically closed extension `K`. -/
theorem mem_atPrime_of_mem_dominating_valuationSubring {R K_F K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K_F] [Algebra R K_F] [IsFractionRing R K_F]
    [Field K] (ι : K_F →+* K) (P : Ideal R) [P.IsPrime] (hP : P.height = 1)
    (O : ValuationSubring K)
    (fLoc : Localization.AtPrime P →+* K)
    (hfLoc : ∀ r : R, fLoc (algebraMap R (Localization.AtPrime P) r) = ι (algebraMap R K_F r))
    (hO_mem : ∀ x, fLoc x ∈ O.toSubring)
    (hO_loc : IsLocalHom (fLoc.codRestrict O.toSubring hO_mem))
    {z : K_F} (hz : ι z ∈ O) :
    ∃ y : Localization.AtPrime P, fLoc y = ι z := by
  have hR1 : Ring.SatisfiesSerreR 1 R :=
    TauCeti.satisfiesSerreR_one_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨inferInstance,
        isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
  have _ : IsRegularLocalRing (Localization.AtPrime P) :=
    Ring.satisfiesSerreR_iff.1 hR1 P hP.le
  have _ : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr <| by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hP, WithBot.coe_one]
  let fP : Localization.AtPrime P →+* K_F :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap R K_F) fun s ↦
      IsUnit.mk0 _ fun h0 ↦ s.2 <| by
        have := IsFractionRing.injective R K_F (h0.trans (map_zero _).symm)
        rw [this]; exact P.zero_mem
  let _ : Algebra (Localization.AtPrime P) K_F := fP.toAlgebra
  have htow : IsScalarTower R (Localization.AtPrime P) K_F :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  have hfP_mk' (c : R) (s : P.primeCompl) :
      fP (IsLocalization.mk' (Localization.AtPrime P) c s) * algebraMap R K_F s.1 =
        algebraMap R K_F c := by
    have hspec := congrArg fP (IsLocalization.mk'_spec (S := Localization.AtPrime P) c s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hspec
    exact hspec
  have hfP_inj : Function.Injective fP := fun u v huv ↦ by
    obtain ⟨⟨c₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl u
    obtain ⟨⟨c₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl v
    have hmul : algebraMap R K_F (s₂.1 * c₁) = algebraMap R K_F (s₁.1 * c₂) := by
      rw [map_mul, map_mul, mul_comm (algebraMap R K_F s₂.1), ← hfP_mk' c₁ s₁,
        mul_comm (algebraMap R K_F s₁.1), ← hfP_mk' c₂ s₂, huv]
      ring
    exact (IsLocalization.mk'_eq_iff_eq (M := P.primeCompl) (S := Localization.AtPrime P)).mpr
      (congrArg (algebraMap R (Localization.AtPrime P)) (IsFractionRing.injective R K_F hmul))
  have _ : IsFractionRing (Localization.AtPrime P) K_F := by
    refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
        (hfP_inj (h0.trans (map_zero _).symm)),
      fun w ↦ ?_, fun hab ↦ ⟨1, by simp [hfP_inj hab]⟩⟩
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ w
    refine ⟨(algebraMap R _ a, ⟨algebraMap R _ b.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective R K_F <| by
          have h1 := congrArg fP h0
          rw [IsLocalization.lift_eq, map_zero] at h1
          exact h1.trans (map_zero (algebraMap R K_F)).symm)⟩), ?_⟩
    change w * fP (algebraMap R _ b.1) = fP (algebraMap R _ a)
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact hab
  have hfLoc_eq : ∀ y : Localization.AtPrime P, fLoc y = ι (fP y) := fun y ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    have hs_nz : ι (algebraMap R K_F s.1) ≠ 0 := fun h0 ↦ s.2 <| by
      have h1 : algebraMap R K_F s.1 = 0 := ι.injective (h0.trans (map_zero ι).symm)
      have h2 : s.1 = 0 := IsFractionRing.injective R K_F (h1.trans (map_zero _).symm)
      rw [h2]; exact P.zero_mem
    apply mul_right_cancel₀ hs_nz
    have hspec := congrArg fLoc (IsLocalization.mk'_spec (S := Localization.AtPrime P) a s)
    rw [map_mul, hfLoc s.1, hfLoc a] at hspec
    rw [hspec, ← map_mul, hfP_mk' a s]
  rcases ValuationRing.isInteger_or_isInteger (R := Localization.AtPrime P) (K := K_F) z with
      ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨y, (hfLoc_eq y).trans (congrArg ι hy)⟩
  · by_cases hu : IsUnit y
    · obtain ⟨u, rfl⟩ := hu
      refine ⟨(u⁻¹ : (Localization.AtPrime P)ˣ), ?_⟩
      have hnz : z ≠ 0 := fun h0 ↦ by
        rw [h0, inv_zero] at hy
        exact u.ne_zero (hfP_inj (hy.trans (map_zero _).symm))
      have h1 : fP (u⁻¹ : (Localization.AtPrime P)ˣ) = z := by
        apply mul_right_cancel₀ (inv_ne_zero hnz)
        have hy' : fP (u : Localization.AtPrime P) = z⁻¹ := hy
        conv_lhs => rw [← hy']
        rw [← map_mul, Units.inv_mul, map_one, mul_inv_cancel₀ hnz]
      exact (hfLoc_eq _).trans (congrArg ι h1)
    · by_cases hnz : z = 0
      · exact ⟨0, by rw [map_zero, hnz, map_zero]⟩
      · exfalso
        have hmul : (fLoc.codRestrict O.toSubring hO_mem) y * ⟨ι z, hz⟩ = 1 := by
          apply Subtype.ext
          change fLoc y * ι z = 1
          have hy' : fP y = z⁻¹ := hy
          rw [hfLoc_eq y, hy', ← map_mul, inv_mul_cancel₀ hnz, map_one]
        have huO : IsUnit ((fLoc.codRestrict O.toSubring hO_mem) y) :=
          isUnit_iff_exists_inv.mpr ⟨⟨ι z, hz⟩, hmul⟩
        exact hu (@IsLocalHom.map_nonunit _ _ _ _ _ _
          (fLoc.codRestrict O.toSubring hO_mem) hO_loc y huO)

/-- Specialization of Krull's height-one intersection theorem to `WFin L p h4`: an element `z` of
`HeckeSplitField L p h4` lies in `WFin L p h4` once its image in `AlgebraicClosure` lies in a
dominating valuation subring for every height-one prime `P` of `WFin L p h4`. -/
theorem exists_wFinToField_eq_of_forall_height_one (L p : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hp : p.Prime) {z : HeckeSplitField L p h4}
    (h : ∀ (P : Ideal (WFin L p h4)) [P.IsPrime], P.height = 1 →
      ∀ (O : ValuationSubring (AlgebraicClosure (HeckeSplitField L p h4)))
        (fLoc : Localization.AtPrime P →+* AlgebraicClosure (HeckeSplitField L p h4)),
        (∀ r, fLoc (algebraMap (WFin L p h4) (Localization.AtPrime P) r) =
          algebraMap (HeckeSplitField L p h4) (AlgebraicClosure (HeckeSplitField L p h4))
            (wFinToField L p h4 r)) →
        (hmem : ∀ x, fLoc x ∈ O.toSubring) →
        IsLocalHom (fLoc.codRestrict O.toSubring hmem) →
        algebraMap (HeckeSplitField L p h4) (AlgebraicClosure (HeckeSplitField L p h4)) z ∈ O) :
    ∃ r : WFin L p h4, wFinToField L p h4 r = z := by
  let K_W := HeckeSplitField L p h4
  let K := AlgebraicClosure K_W
  let ιK : K_W →+* K := algebraMap K_W K
  let _ : Algebra (WFin L p h4) K_W := (wFinToField L p h4).toAlgebra
  have _ : IsNoetherianRing (WFin L p h4) := isNoetherianRing_wFin L p h4 hp
  have _ : IsFractionRing (WFin L p h4) K_W := isFractionRing_wFin L p h4 hp
  have _ : IsIntegrallyClosed (WFin L p h4) := isIntegrallyClosed_wFin L p h4 hp
  refine exists_algebraMap_eq_of_forall_height_one (R := WFin L p h4) (K := K_W) fun P _ hP ↦ ?_
  have hnz : ∀ s : P.primeCompl, IsUnit (wFinToField L p h4 s.1) := fun s ↦
    IsUnit.mk0 _ fun h0 ↦ s.2 <| by
      have := injective_wFinToField L p h4 (h0.trans (map_zero _).symm)
      rw [this]; exact P.zero_mem
  let fP : Localization.AtPrime P →+* K_W :=
    IsLocalization.lift (M := P.primeCompl) (g := wFinToField L p h4) hnz
  let fLoc : Localization.AtPrime P →+* K := ιK.comp fP
  have hfLoc (r : WFin L p h4) :
      fLoc (algebraMap (WFin L p h4) (Localization.AtPrime P) r) =
        ιK (wFinToField L p h4 r) := by
    change ιK (fP (algebraMap (WFin L p h4) (Localization.AtPrime P) r)) = _
    rw [IsLocalization.lift_eq]
  obtain ⟨O, hO_mem, hO_loc⟩ := IsLocalRing.exists_factor_valuationRing fLoc
  have hzO : ιK z ∈ O := h P hP O fLoc hfLoc hO_mem hO_loc
  obtain ⟨y, hy⟩ := mem_atPrime_of_mem_dominating_valuationSubring ιK P hP O fLoc hfLoc
    hO_mem hO_loc hzO
  exact ⟨y, ιK.injective hy⟩

/-- Unit criterion on `WFin L p h4` via height-one primes: a nonzero element of `WFin` whose
image is a unit in every dominating valuation subring at every height-one prime is a unit. -/
theorem isUnit_wFin_of_forall_height_one (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) (hp : p.Prime)
    {r : WFin L p h4} (hr0 : r ≠ 0)
    (h : ∀ (P : Ideal (WFin L p h4)) [P.IsPrime], P.height = 1 →
      ∀ (O : ValuationSubring (AlgebraicClosure (HeckeSplitField L p h4)))
        (fLoc : Localization.AtPrime P →+* AlgebraicClosure (HeckeSplitField L p h4)),
        (∀ a, fLoc (algebraMap (WFin L p h4) (Localization.AtPrime P) a) =
          algebraMap (HeckeSplitField L p h4) (AlgebraicClosure (HeckeSplitField L p h4))
            (wFinToField L p h4 a)) →
        (hmem : ∀ x, fLoc x ∈ O.toSubring) →
        IsLocalHom (fLoc.codRestrict O.toSubring hmem) →
        (algebraMap (HeckeSplitField L p h4) (AlgebraicClosure (HeckeSplitField L p h4))
          (wFinToField L p h4 r))⁻¹ ∈ O) :
    IsUnit r := by
  have hz_nz : wFinToField L p h4 r ≠ 0 := fun h0 ↦
    hr0 (injective_wFinToField L p h4 (h0.trans (map_zero _).symm))
  obtain ⟨s, hs⟩ := exists_wFinToField_eq_of_forall_height_one L p h4 hp
    (z := (wFinToField L p h4 r)⁻¹) fun P _ hP O fLoc hfLoc hmem hloc ↦ by
      rw [map_inv₀]
      exact h P hP O fLoc hfLoc hmem hloc
  refine isUnit_iff_exists_inv.mpr ⟨s, ?_⟩
  apply injective_wFinToField L p h4
  rw [map_mul, hs, mul_inv_cancel₀ hz_nz, map_one]

end KrullWFin

/-! ### Section 2: Vandermonde Polynomial Integrality over Valuation Subrings -/

section VandermondeIntegrality

/-- Two polynomials over a field of degree strictly less than `n` that agree on `n` distinct
evaluation points are equal. -/
theorem poly_eq_of_eval_eq_on_fin {F : Type*} [Field F] {n : ℕ}
    (f : Fin n → F) (hf : Function.Injective f) {P Q : F[X]}
    (hP : P.natDegree < n) (hQ : Q.natDegree < n)
    (heval : ∀ i : Fin n, P.eval (f i) = Q.eval (f i)) : P = Q := by
  classical
  have hdiff_deg : (P - Q).natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hP hQ)
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_roots : (Finset.univ.image f).val ≤ (P - Q).roots := by
    rw [Finset.val_le_iff_val_subset]
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heval i, sub_self]
  have hcard_le := Multiset.card_le_card hsub_roots
  rw [Finset.card_val, Finset.card_image_of_injective _ hf, Finset.card_fin] at hcard_le
  exact absurd (hcard_le.trans (Polynomial.card_roots' _)) (not_le.mpr hdiff_deg)

/-- **Vandermonde polynomial integrality and reduction over a valuation subring**: if a polynomial
`P : K[X]` of degree strictly less than `n` takes values in `O = v.valuationSubring` at `n` points
`xs i : O` whose residues in `ResidueField O` are pairwise distinct, then every coefficient of `P`
lies in `O`, and the lifted polynomial evaluates at `xs i` to `P.eval (xs i)`. -/
theorem exists_poly_valuationSubring_of_vandermonde {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {n : ℕ}
    (xs : Fin n → v.valuationSubring)
    (hdist : Function.Injective (fun i ↦ residue v.valuationSubring (xs i)))
    (P : K[X]) (hdeg : P.natDegree < n)
    (hvals : ∀ i : Fin n, ∃ y : v.valuationSubring, (y : K) = P.eval (xs i : K)) :
    ∃ P_O : Polynomial v.valuationSubring,
      P_O.map (algebraMap v.valuationSubring K) = P ∧
      P_O.natDegree < n ∧
      ∀ i : Fin n, ((P_O.eval (xs i) : v.valuationSubring) : K) = P.eval (xs i : K) := by
  classical
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  choose ys hys using hvals
  let M_O : Matrix (Fin n) (Fin n) O := Matrix.vandermonde xs
  have hdet_k : (M_O.map π).det ≠ 0 := by
    have hvm : M_O.map π = Matrix.vandermonde (fun i ↦ π (xs i)) := by
      ext i j; simp [M_O, Matrix.vandermonde_apply, map_pow]
    rw [hvm, Matrix.det_vandermonde_ne_zero_iff]
    exact hdist
  have hdet_u : IsUnit M_O.det := notMem_maximalIdeal.mp fun hm ↦
    hdet_k (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (residue_eq_zero_iff _).mpr hm)
  let cO : Fin n → O := M_O⁻¹ *ᵥ ys
  let P_O : Polynomial O := ∑ j : Fin n, Polynomial.C (cO j) * Polynomial.X ^ (j : ℕ)
  have hP_eval (i : Fin n) : P_O.eval (xs i) = ys i := by
    have hmul : M_O *ᵥ cO = ys := by
      dsimp only [cO]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]
    have hi : ∑ j : Fin n, xs i ^ (j : ℕ) * cO j = ys i := by
      have h0 := congrFun hmul i
      rw [Matrix.mulVec, dotProduct] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [M_O]
      rw [Matrix.vandermonde_apply]
    have hev : P_O.eval (xs i) = ∑ j : Fin n, xs i ^ (j : ℕ) * cO j := by
      change Polynomial.evalRingHom (xs i) P_O = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact hev.trans hi
  have hP_O_deg : P_O.natDegree < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd hdeg (Nat.not_lt_zero _)
    · have hsum_deg : ∀ c : Fin n → O,
          (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).natDegree ≤ n - 1 := fun c ↦
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr fun h ↦ by omega]
      exact lt_of_le_of_lt (hsum_deg cO) (Nat.sub_lt hn Nat.zero_lt_one)
  have hP_map_eq : P_O.map ι = P := by
    refine poly_eq_of_eval_eq_on_fin (fun i : Fin n ↦ (xs i : K))
      (fun i j hij ↦ hdist (congrArg π (Subtype.ext hij)))
      (lt_of_le_of_lt Polynomial.natDegree_map_le hP_O_deg) hdeg fun i ↦ ?_
    change (P_O.map ι).eval (ι (xs i)) = P.eval (xs i : K)
    rw [Polynomial.eval_map_apply, hP_eval i]
    exact hys i
  refine ⟨P_O, hP_map_eq, hP_O_deg, fun i ↦ ?_⟩
  rw [hP_eval i, hys i]

/-- Helper lifting a polynomial over `K` whose coefficients all satisfy `v (B.coeff i) ≤ 1` to
`Polynomial v.valuationSubring`. -/
theorem exists_poly_valuationSubring_of_forall_le_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (B : K[X])
    (hB : ∀ i, v (B.coeff i) ≤ 1) :
    ∃ B_O : Polynomial v.valuationSubring,
      B_O.map (algebraMap v.valuationSubring K) = B := by
  classical
  let O := v.valuationSubring
  let B_O : Polynomial O := ∑ i ∈ B.support,
    Polynomial.C (⟨B.coeff i, (v.mem_valuationSubring_iff _).mpr (hB i)⟩ : O) * Polynomial.X ^ i
  refine ⟨B_O, ?_⟩
  ext n
  rw [Polynomial.coeff_map]
  change (algebraMap O K) (B_O.coeff n) = B.coeff n
  dsimp only [B_O]
  rw [← Polynomial.lcoeff_apply, map_sum, map_sum]
  by_cases hn : n ∈ B.support
  · rw [Finset.sum_eq_single n (fun i _ hin ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hin.symm), map_zero])
      (fun h ↦ absurd hn h)]
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rfl
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have hin : n ≠ i := fun h ↦ hn (h ▸ hi)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hin), map_zero]]
    exact (Polynomial.notMem_support_iff.mp hn).symm

/-- **Valuation-ring Gauss primitivity lemma**: if `A ∈ O[X]` has nonzero residue modulo `𝔪_O`,
and `A * B ∈ O[X]` for some `B ∈ K[X]`, then `B ∈ O[X]`. -/
theorem poly_mem_valuationSubring_of_mul_primitive {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {A C : Polynomial v.valuationSubring} (hA : A.map (residue v.valuationSubring) ≠ 0)
    {B : K[X]} (hmul : A.map (algebraMap v.valuationSubring K) * B =
      C.map (algebraMap v.valuationSubring K)) :
    ∃ B_O : Polynomial v.valuationSubring,
      B_O.map (algebraMap v.valuationSubring K) = B := by
  classical
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  by_cases hle : ∀ i, v (B.coeff i) ≤ 1
  · exact exists_poly_valuationSubring_of_forall_le_one v B hle
  · exfalso
    push Not at hle
    obtain ⟨j₀, hj₀⟩ := hle
    have hB_ne : B ≠ 0 := by
      rintro rfl
      rw [Polynomial.coeff_zero, map_zero] at hj₀
      exact not_lt_of_ge zero_le hj₀
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image B.support (fun i ↦ v (B.coeff i))
        (Polynomial.support_nonempty.mpr hB_ne)
    let m : K := B.coeff i₀
    have hj₀_mem : j₀ ∈ B.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
      rw [h0, map_zero] at hj₀
      exact not_lt_of_ge zero_le hj₀
    have hm_gt : 1 < v m := lt_of_lt_of_le hj₀ (hi₀_max j₀ hj₀_mem)
    have hm_ne : m ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
    have hminv_lt : v m⁻¹ < 1 := by
      rw [map_inv₀]
      have hpos : 0 < v m := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hm_ne)
      exact (inv_lt_one₀ hpos).mpr hm_gt
    have hB'_le : ∀ i, v ((Polynomial.C m⁻¹ * B).coeff i) ≤ 1 := fun i ↦ by
      rw [Polynomial.coeff_C_mul, map_mul, map_inv₀]
      by_cases hi : i ∈ B.support
      · have hpos : 0 < v m := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hm_ne)
        have h1 : (v m)⁻¹ * v (B.coeff i) ≤ (v m)⁻¹ * v m :=
          mul_le_mul' le_rfl (hi₀_max i hi)
        rwa [inv_mul_cancel₀ hpos.ne'] at h1
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero, mul_zero]; exact zero_le
    obtain ⟨B'_O, hB'_O⟩ := exists_poly_valuationSubring_of_forall_le_one v
      (Polynomial.C m⁻¹ * B) hB'_le
    have hB'_π : B'_O.map π ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : (ResidueField O)[X] ↦ q.coeff i₀) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      have hB'i : B'_O.coeff i₀ = 1 := Subtype.ext <| by
        change ι (B'_O.coeff i₀) = 1
        rw [← Polynomial.coeff_map, hB'_O, Polynomial.coeff_C_mul, inv_mul_cancel₀ hm_ne]
      rw [hB'i, map_one] at hc
      exact one_ne_zero hc
    let minvO : O := ⟨m⁻¹, (v.mem_valuationSubring_iff _).mpr hminv_lt.le⟩
    have hprod_O : A * B'_O = Polynomial.C minvO * C := by
      apply Polynomial.map_injective ι Subtype.val_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hB'_O]
      calc A.map ι * (Polynomial.C m⁻¹ * B)
          = Polynomial.C m⁻¹ * (A.map ι * B) := by ring
        _ = Polynomial.C (ι minvO) * C.map ι := by rw [hmul]; rfl
    have hminv_π : π minvO = 0 :=
      (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hminv_lt)
    have hprod_π : A.map π * B'_O.map π = 0 := by
      rw [← Polynomial.map_mul, hprod_O, Polynomial.map_mul, Polynomial.map_C, hminv_π,
        map_zero, zero_mul]
    exact mul_ne_zero hA hB'_π hprod_π

/-- **Paired integral point lifting with unit `y`-differences**: on a good-reduction elliptic curve
`W_O` over `v.valuationSubring` (`K` and `ResidueField O` algebraically closed), outside any finite
set `badX` of residue `x`-coordinates, there exist `n` integral `x`-coordinates with pairwise
distinct residues outside `badX` together with paired roots `y₁ i, y₂ i ∈ O` of the Weierstrass
equation such that `y₂ i = negY (xs i) (y₁ i)` and `IsUnit (y₁ i - y₂ i)` (uniformly in every
residue characteristic, including `2` and `3`). -/
theorem exists_paired_lifts_of_valuationSubring {K Γ₀ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (badX : Finset (ResidueField v.valuationSubring)) (n : ℕ) :
    ∃ (xs y₁ y₂ : Fin n → v.valuationSubring),
      Function.Injective (fun i ↦ residue v.valuationSubring (xs i)) ∧
      (∀ i, residue v.valuationSubring (xs i) ∉ badX) ∧
      (∀ i, W_O.toAffine.Equation (xs i) (y₁ i)) ∧
      (∀ i, y₂ i = W_O.toAffine.negY (xs i) (y₁ i)) ∧
      (∀ i, IsUnit (y₁ i - y₂ i)) := by
  classical
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  let W_k := W_O.map π
  have hΨ₂_ne : W_k.ΨSq (2 : ℤ) ≠ 0 :=
    W_k.ΨSq_ne_zero_of_Δ_ne_zero W_k.isUnit_Δ.ne_zero (by norm_num)
  let S : Finset (ResidueField O) := badX ∪ (W_k.ΨSq (2 : ℤ)).roots.toFinset
  have hinf : (Set.univ \ (S : Set (ResidueField O))).Infinite :=
    Set.infinite_univ.sdiff S.finite_toSet
  obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq n
  let eT : Fin n ≃ T := (T.equivFinOfCardEq hT_card).symm
  let xbar : Fin n → ResidueField O := fun i ↦ (eT i).1
  have hxbar_inj : Function.Injective xbar := fun i j hij ↦
    eT.injective (Subtype.ext hij)
  have hxbar_notS (i : Fin n) : xbar i ∉ S := (hT_sub (eT i).2).2
  have hxs_ex : ∀ i : Fin n, ∃ x : O, π x = xbar i := fun i ↦
    IsLocalRing.residue_surjective (xbar i)
  choose xs hxs using hxs_ex
  have hy_ex : ∀ i : Fin n, ∃ y : O, W_O.toAffine.Equation (xs i) y := fun i ↦ by
    let g : O[X] := Polynomial.X ^ 2 +
      Polynomial.C (W_O.a₁ * xs i + W_O.a₃) * Polynomial.X -
      Polynomial.C (xs i ^ 3 + W_O.a₂ * xs i ^ 2 + W_O.a₄ * xs i + W_O.a₆)
    have hg_mon : g.Monic := (monic_and_natDegree_quadratic _ _).1
    have hgK_deg : (g.map ι).degree ≠ 0 := by
      have hdeg := (monic_and_natDegree_quadratic
        (ι (W_O.a₁ * xs i + W_O.a₃))
        (ι (xs i ^ 3 + W_O.a₂ * xs i ^ 2 + W_O.a₄ * xs i + W_O.a₆))).2 inferInstance
      have hmap : g.map ι = Polynomial.X ^ 2 +
          Polynomial.C (ι (W_O.a₁ * xs i + W_O.a₃)) * Polynomial.X -
          Polynomial.C (ι (xs i ^ 3 + W_O.a₂ * xs i ^ 2 + W_O.a₄ * xs i + W_O.a₆)) := by
        simp [g]
      rw [hmap, Polynomial.degree_eq_natDegree (by
        rw [← hmap]; exact (hg_mon.map ι).ne_zero), hdeg]
      norm_num
    obtain ⟨yK, hyK⟩ := IsAlgClosed.exists_root (g.map ι) hgK_deg
    have hyK_eval : Polynomial.eval₂ ι yK g = 0 := by
      rw [← Polynomial.eval_map]; exact Polynomial.IsRoot.def.mp hyK
    have hyK_int : IsIntegral O yK := ⟨g, hg_mon, hyK_eval⟩
    obtain ⟨yO, hyO⟩ := IsIntegrallyClosed.isIntegral_iff.mp hyK_int
    refine ⟨yO, ?_⟩
    have hg_eval : g.eval yO = 0 := by
      apply Subtype.val_injective
      change ι (g.eval yO) = 0
      rw [← Polynomial.eval_map_apply, Polynomial.eval_map, hyO]
      exact hyK_eval
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [g, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hg_eval
    linear_combination hg_eval
  choose y₁ hy₁ using hy_ex
  let y₂ : Fin n → O := fun i ↦ W_O.toAffine.negY (xs i) (y₁ i)
  refine ⟨xs, y₁, y₂, fun i j hij ↦ hxbar_inj ((hxs i).symm.trans (hij.trans (hxs j))),
    fun i hmem ↦ hxbar_notS i (Finset.mem_union_left _ (hxs i ▸ hmem)),
    hy₁, fun _ ↦ rfl, fun i ↦ ?_⟩
  refine notMem_maximalIdeal.mp fun hm ↦ ?_
  have hzero : π (y₁ i - y₂ i) = 0 := (residue_eq_zero_iff _).mpr hm
  have hψ₂_eq : y₁ i - y₂ i = W_O.ψ₂.evalEval (xs i) (y₁ i) := by
    dsimp only [y₂, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
    ring
  rw [hψ₂_eq] at hzero
  have hψ₂_k : W_k.ψ₂.evalEval (xbar i) (π (y₁ i)) = 0 := by
    rw [← hxs i]
    have hmap : W_k.ψ₂ = W_O.ψ₂.map (Polynomial.mapRingHom π) := WeierstrassCurve.map_ψ₂ W_O π
    rw [hmap, Polynomial.map_mapRingHom_evalEval]
    exact hzero
  have heq_k : W_k.toAffine.Equation (xbar i) (π (y₁ i)) := by
    rw [← hxs i]
    simpa [W_k] using (hy₁ i).map π
  have hns_k : W_k.toAffine.Nonsingular (xbar i) (π (y₁ i)) :=
    (W_k.toAffine.equation_iff_nonsingular_of_Δ_ne_zero W_k.isUnit_Δ.ne_zero).mp heq_k
  have h2pt : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some (xbar i) (π (y₁ i)) hns_k :
      W_k.toAffine.Point) = 0 :=
    (W_k.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero hns_k).mp hψ₂_k
  have hΨ₂_ev : (W_k.ΨSq (2 : ℤ)).eval (xbar i) = 0 :=
    (W_k.eval_ΨSq_eq_zero_iff_zsmul_eq_zero hns_k (2 : ℤ)).mpr <| by
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
      exact h2pt
  exact hxbar_notS i (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΨ₂_ne).mpr hΨ₂_ev)))

/-- **Bounded-degree reduction of `Y^n` in `W.toAffine.CoordinateRing`**: over any commutative
ring `R` and any Weierstrass curve `W : WeierstrassCurve R`, for every `n ≥ 1` the `n`-th power
of `Y = AdjoinRoot.root W.toAffine.polynomial` reduces to `A * Y + B` with `2 * deg A ≤ 3(n - 1)`
and `2 * deg B ≤ 3n`. -/
theorem exists_coordRing_pow_decomp {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ A B : R[X],
        2 * A.natDegree ≤ 3 * (n - 1) ∧
        2 * B.natDegree ≤ 3 * n ∧
        AdjoinRoot.root W.toAffine.polynomial ^ n =
          algebraMap R[X] W.toAffine.CoordinateRing A * AdjoinRoot.root W.toAffine.polynomial +
            algebraMap R[X] W.toAffine.CoordinateRing B := by
  let s : R[X] := Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃
  let f : R[X] := Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
    Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆
  have hs_deg : s.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hf_deg : f.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 3) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le 2).trans (by omega))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_le.trans (by omega))
  have hY2 : AdjoinRoot.root W.toAffine.polynomial ^ 2 =
      algebraMap R[X] W.toAffine.CoordinateRing (-s) * AdjoinRoot.root W.toAffine.polynomial +
        algebraMap R[X] W.toAffine.CoordinateRing f := by
    have hp : W.toAffine.polynomial =
        Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C f := by
      rw [WeierstrassCurve.Affine.polynomial]
    have hev : Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
        (AdjoinRoot.root W.toAffine.polynomial)
        (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C f) = 0 := by
      rw [← hp]
      exact AdjoinRoot.eval₂_root W.toAffine.polynomial
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at hev
    change AdjoinRoot.root W.toAffine.polynomial ^ 2 +
        algebraMap R[X] W.toAffine.CoordinateRing s * AdjoinRoot.root W.toAffine.polynomial -
        algebraMap R[X] W.toAffine.CoordinateRing f = 0 at hev
    rw [map_neg]
    linear_combination hev
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, 0, by simp, by simp, ?_⟩
      simp
    · obtain ⟨A, B, hA, hB, hAB⟩ := ih hk
      refine ⟨-s * A + B, f * A, ?_, ?_, ?_⟩
      · have h1 : 2 * (-s * A).natDegree ≤ 3 * k := by
          have hd : (-s * A).natDegree ≤ (-s).natDegree + A.natDegree := Polynomial.natDegree_mul_le
          rw [Polynomial.natDegree_neg] at hd
          omega
        have h2 : 2 * (-s * A + B).natDegree ≤ max (2 * (-s * A).natDegree) (2 * B.natDegree) := by
          have hd := Polynomial.natDegree_add_le (-s * A) B
          omega
        omega
      · have hd : (f * A).natDegree ≤ f.natDegree + A.natDegree := Polynomial.natDegree_mul_le
        omega
      · rw [pow_succ, hAB, add_mul, mul_assoc, ← sq, hY2]
        simp only [map_add, map_mul, map_neg]
        ring

end VandermondeIntegrality

end PaperLib.NumberTheory.Iwasawa.VeluSmoothCover
