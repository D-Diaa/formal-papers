module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingField

import TauCeti.AlgebraicGeometry.Gluing.Pushout

/-!
# Normal Proper Hecke Splitting Cover `W → X₁(L)`

For level `L ≥ 4` and a prime `ℓ`, this module constructs the normal proper integral model
`xOneHeckeSplitScheme L ℓ h4` of the `ℓ`-torsion splitting field `HeckeSplitField L ℓ h4` over
`Spec (AwayLevel L)`, together with:

1. **Integral chart rings `WFin` and `WInf`**:
   * `WFin L ℓ h4`: integral closure of `Y1CoordRing (AwayLevel L) L` in `HeckeSplitField L ℓ h4`,
     finite over `Y1CoordRing (AwayLevel L) L` (`moduleFinite_wFin`).
   * `WInf L ℓ h4`: integral closure of `Y1Inf L h4` in `HeckeSplitField L ℓ h4`, finite over
     `Y1Inf L h4` (`moduleFinite_wInf`).
   * `wGlueEquiv`: canonical `AwayLevel L`-algebra isomorphism
     `Localization.Away (wInfT L ℓ h4) ≃ₐ[AwayLevel L] Localization.Away (wFinJ L ℓ h4)` compatible
     with `y1InfAwayEquiv L h4`.
2. **Proper scheme and finite projection**:
   * `xOneHeckeSplitScheme L ℓ h4 : Over (Spec (.of (AwayLevel L)))` glued from `Spec WFin` and
     `Spec WInf`.
   * `xOneHeckeSplitProj L ℓ h4 : xOneHeckeSplitScheme L ℓ h4 ⟶ xOneScheme L h4`, finite and hence
     making `xOneHeckeSplitScheme L ℓ h4` proper over `Spec (AwayLevel L)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
open PaperLib TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Integral Chart Rings `WFin`, `WInf`, Finiteness, and Gluing Isomorphism -/

section ChartRings

/-- Embedding `Y1CoordRing (AwayLevel L) L →+* HeckeSplitField L ℓ h4`. -/
def y1CoordAwayToSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1CoordRing (AwayLevel L) L →+* HeckeSplitField L ℓ h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).comp
    (y1CoordAwayToFunctionField L h4)

theorem y1CoordAwayToSplitField_apply (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (a : Y1CoordRing (AwayLevel L) L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    y1CoordAwayToSplitField L ℓ h4 a =
      algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
        (y1CoordAwayToFunctionField L h4 a) := by
  rfl

theorem injective_y1CoordAwayToSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (y1CoordAwayToSplitField L ℓ h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).injective.comp
    (injective_y1CoordAwayToFunctionField L h4)

/-- Embedding `Y1Inf L h4 →+* HeckeSplitField L ℓ h4`. -/
def y1InfToSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1Inf L h4 →+* HeckeSplitField L ℓ h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).comp (y1InfToFunctionField L h4)

theorem y1InfToSplitField_apply (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (a : Y1Inf L h4) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    y1InfToSplitField L ℓ h4 a =
      algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) (y1InfToFunctionField L h4 a) := by
  rfl

theorem injective_y1InfToSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (y1InfToSplitField L ℓ h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).injective.comp
    (injective_y1InfToFunctionField L h4)

/-- Integral closure of `Y1CoordRing (AwayLevel L) L` inside `HeckeSplitField L ℓ h4`. -/
def wFinSubalgebra (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
      (y1CoordAwayToSplitField L ℓ h4).toAlgebra
    Subalgebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  integralClosure (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4)

/-- Finite chart coordinate ring of the Hecke splitting cover `W` over `Y₁(L)`. -/
def WFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  ↥(wFinSubalgebra L ℓ h4)

instance instCommRingWFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : CommRing (WFin L ℓ h4) :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (CommRing ↥(wFinSubalgebra L ℓ h4))

instance instIsDomainWFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : IsDomain (WFin L ℓ h4) :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (IsDomain ↥(wFinSubalgebra L ℓ h4))

instance instAlgebraY1CoordWFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (Algebra (Y1CoordRing (AwayLevel L) L) ↥(wFinSubalgebra L ℓ h4))

instance instAlgebraAwayWFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (AwayLevel L) (WFin L ℓ h4) :=
  ((algebraMap (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4)).comp
    (algebraMap (AwayLevel L) (Y1CoordRing (AwayLevel L) L))).toAlgebra

instance instIsScalarTowerAwayY1CoordWFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower (AwayLevel L) (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical embedding `WFin L ℓ h4 →+* HeckeSplitField L ℓ h4`. -/
def wFinToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : WFin L ℓ h4 →+* HeckeSplitField L ℓ h4 :=
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  (wFinSubalgebra L ℓ h4).val.toRingHom

theorem injective_wFinToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (wFinToField L ℓ h4) :=
  Subtype.val_injective

theorem wFinToField_algebraMap (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (x : Y1CoordRing (AwayLevel L) L) :
    wFinToField L ℓ h4 (algebraMap (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) x) =
      y1CoordAwayToSplitField L ℓ h4 x := by
  rfl

theorem mem_range_wFinToField_iff (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (z : HeckeSplitField L ℓ h4) :
    let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
      (y1CoordAwayToSplitField L ℓ h4).toAlgebra
    z ∈ Set.range (wFinToField L ℓ h4) ↔ IsIntegral (Y1CoordRing (AwayLevel L) L) z := by
  let _ : Algebra (Y1CoordRing (AwayLevel L) L) (HeckeSplitField L ℓ h4) :=
    (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

theorem wFinToField_algebraMap_away (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : AwayLevel L) :
    wFinToField L ℓ h4 (algebraMap (AwayLevel L) (WFin L ℓ h4) r) =
      algebraMap ℚ (HeckeSplitField L ℓ h4) (localizationAwayIntToRat L r) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  rw [IsScalarTower.algebraMap_apply (AwayLevel L) (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4),
    wFinToField_algebraMap]
  dsimp only [y1CoordAwayToSplitField]
  rw [RingHom.comp_apply, y1CoordAwayToFunctionField_apply, y1CoordRingMap_algebraMap,
    ← IsScalarTower.algebraMap_apply ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L),
    ← IsScalarTower.algebraMap_apply ℚ (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)]

/-- Integral closure of `Y1Inf L h4` inside `HeckeSplitField L ℓ h4`. -/
def wInfSubalgebra (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
    Subalgebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  integralClosure (Y1Inf L h4) (HeckeSplitField L ℓ h4)

/-- Infinity chart coordinate ring of the Hecke splitting cover `W` over `Spec (Y1Inf L h4)`. -/
def WInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  ↥(wInfSubalgebra L ℓ h4)

instance instCommRingWInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : CommRing (WInf L ℓ h4) :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (CommRing ↥(wInfSubalgebra L ℓ h4))

instance instIsDomainWInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : IsDomain (WInf L ℓ h4) :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (IsDomain ↥(wInfSubalgebra L ℓ h4))

instance instAlgebraY1InfWInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (Y1Inf L h4) (WInf L ℓ h4) :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  inferInstanceAs (Algebra (Y1Inf L h4) ↥(wInfSubalgebra L ℓ h4))

instance instAlgebraAwayWInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (AwayLevel L) (WInf L ℓ h4) :=
  ((algebraMap (Y1Inf L h4) (WInf L ℓ h4)).comp (algebraMap (AwayLevel L) (Y1Inf L h4))).toAlgebra

instance instIsScalarTowerAwayY1InfWInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower (AwayLevel L) (Y1Inf L h4) (WInf L ℓ h4) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical embedding `WInf L ℓ h4 →+* HeckeSplitField L ℓ h4`. -/
def wInfToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : WInf L ℓ h4 →+* HeckeSplitField L ℓ h4 :=
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  (wInfSubalgebra L ℓ h4).val.toRingHom

theorem injective_wInfToField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (wInfToField L ℓ h4) :=
  Subtype.val_injective

theorem wInfToField_algebraMap (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (x : Y1Inf L h4) :
    wInfToField L ℓ h4 (algebraMap (Y1Inf L h4) (WInf L ℓ h4) x) =
      y1InfToSplitField L ℓ h4 x := by
  rfl

theorem mem_range_wInfToField_iff (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (z : HeckeSplitField L ℓ h4) :
    let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
    z ∈ Set.range (wInfToField L ℓ h4) ↔ IsIntegral (Y1Inf L h4) z := by
  let _ : Algebra (Y1Inf L h4) (HeckeSplitField L ℓ h4) := (y1InfToSplitField L ℓ h4).toAlgebra
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

theorem wInfToField_algebraMap_away (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (r : AwayLevel L) :
    wInfToField L ℓ h4 (algebraMap (AwayLevel L) (WInf L ℓ h4) r) =
      algebraMap ℚ (HeckeSplitField L ℓ h4) (localizationAwayIntToRat L r) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  rw [IsScalarTower.algebraMap_apply (AwayLevel L) (Y1Inf L h4) (WInf L ℓ h4),
    wInfToField_algebraMap]
  dsimp only [y1InfToSplitField]
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (AwayLevel L) (AwayLevel L)[X]
    (Y1Inf L h4)]
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  have h1 : y1InfToFunctionField L h4 (algebraMap (AwayLevel L)[X] (Y1Inf L h4) (Polynomial.C r)) =
      algebraMap ℚ (Y1FunctionField ℚ L) (localizationAwayIntToRat L r) := by
    rw [y1InfToFunctionField_apply, (y1InfAlgEquivPoly L h4).commutes (Polynomial.C r)]
    exact y1InvJPolyHom_C L h4 r
  change algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
      (y1InfToFunctionField L h4 (algebraMap (AwayLevel L)[X] (Y1Inf L h4) (Polynomial.C r))) = _
  rw [h1, ← IsScalarTower.algebraMap_apply ℚ (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)]

/-- Distinguished `j`-coordinate inside `WFin L ℓ h4`. -/
def wFinJ (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : WFin L ℓ h4 :=
  algebraMap (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) (y1JInvariant (AwayLevel L) L)

theorem wFinJ_eq (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    wFinJ L ℓ h4 =
      algebraMap (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) (y1JInvariant (AwayLevel L) L) := by
  rfl

/-- Distinguished `t = 1/j` coordinate inside `WInf L ℓ h4`. -/
def wInfT (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : WInf L ℓ h4 :=
  algebraMap (Y1Inf L h4) (WInf L ℓ h4) (y1InfT L h4)

theorem wInfT_eq (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    wInfT L ℓ h4 = algebraMap (Y1Inf L h4) (WInf L ℓ h4) (y1InfT L h4) := by rfl

theorem isFractionRing_awayLevel_rat (L : ℕ) [NeZero L] :
    let _ : Algebra (AwayLevel L) ℚ := (localizationAwayIntToRat L).toAlgebra
    IsFractionRing (AwayLevel L) ℚ := by
  let R := AwayLevel L
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
      (localizationAwayIntToRat_injective L (h0.trans (map_zero _).symm)),
    fun q ↦ ?_, fun hab ↦ ⟨1, by simp [localizationAwayIntToRat_injective L hab]⟩⟩
  have hz (n : ℤ) : localizationAwayIntToRat L (algebraMap ℤ R n) = (n : ℚ) := by
    rw [eq_intCast, map_intCast]
  refine ⟨(algebraMap ℤ R q.num, ⟨algebraMap ℤ R q.den, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
      have h1 := congrArg (localizationAwayIntToRat L) h0
      rw [hz, map_zero, Int.cast_natCast, Nat.cast_eq_zero] at h1
      exact q.den_nz h1⟩), ?_⟩
  change q * localizationAwayIntToRat L (algebraMap ℤ R q.den) =
    localizationAwayIntToRat L (algebraMap ℤ R q.num)
  rw [hz, hz, Int.cast_natCast]
  exact Rat.mul_den_eq_num q

private theorem isIntegrallyClosed_awayLevel_poly (L : ℕ) [NeZero L] :
    IsIntegrallyClosed (AwayLevel L)[X] := by
  have _ : IsDomain (AwayLevel L) := isDomain_awayLevel L
  have _ : IsPrincipalIdealRing (AwayLevel L) :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  have _ : UniqueFactorizationMonoid (AwayLevel L)[X] := inferInstance
  infer_instance

/-- `WFin L ℓ h4` is a finite module over `Y1CoordRing (AwayLevel L) L`. -/
theorem moduleFinite_wFin (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Module.Finite (Y1CoordRing (AwayLevel L) L) (WFin L ℓ h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : IsDomain (AwayLevel L) := isDomain_awayLevel L
  have : IsIntegrallyClosed (AwayLevel L)[X] := isIntegrallyClosed_awayLevel_poly L
  let R := AwayLevel L
  let K₀ := Y1FunctionField ℚ L
  let K_W := HeckeSplitField L ℓ h4
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing R ℚ := isFractionRing_awayLevel_rat L
  let _ : Algebra R[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (localizationAwayIntToRat L))).toAlgebra
  have _ : IsFractionRing R[X] (RatFunc ℚ) := isFractionRing_polynomial_ratFunc (A := R) (K := ℚ)
  let _ : Algebra (Y1CoordRing R L) K_W := (y1CoordAwayToSplitField L ℓ h4).toAlgebra
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
  let _ : Algebra R[X] K_W :=
    ((y1CoordAwayToSplitField L ℓ h4).comp (y1JAlgHom R L).toRingHom).toAlgebra
  have _ : IsScalarTower R[X] (Y1CoordRing R L) K_W :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fJ : RatFunc ℚ →+* K₀ :=
    @AlgHom.toRingHom ℚ (RatFunc ℚ) K₀ _ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _
      (y1JRatFuncHom (algebraMap ℚ ℂ) L h4)
  let _ : Algebra (RatFunc ℚ) K₀ := fJ.toAlgebra
  let _ : Algebra (RatFunc ℚ) K_W := ((algebraMap K₀ K_W).comp fJ).toAlgebra
  have _ : IsScalarTower (RatFunc ℚ) K₀ K_W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R[X] (RatFunc ℚ) K_W := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    change algebraMap K₀ K_W (y1CoordAwayToFunctionField L h4 (y1JAlgHom R L p)) =
      algebraMap K₀ K_W (fJ (algebraMap ℚ[X] (RatFunc ℚ) (p.map (localizationAwayIntToRat L))))
    congr 1
    rw [y1CoordAwayToFunctionField_apply]
    have hfJ : fJ (algebraMap ℚ[X] (RatFunc ℚ) (p.map (localizationAwayIntToRat L))) =
        algebraMap (Y1CoordRing ℚ L) K₀ (y1JAlgHom ℚ L (p.map (localizationAwayIntToRat L))) := by
      exact y1JRatFuncHom_algebraMap (algebraMap ℚ ℂ) L h4 (p.map (localizationAwayIntToRat L))
    rw [hfJ]
    congr 1
    exact DFunLike.congr_fun (y1CoordRingMap_comp_y1JAlgHom (localizationAwayIntToRat L) L h4) p
  have _ : FiniteDimensional (RatFunc ℚ) K₀ := by
    change @Module.Finite (RatFunc ℚ) (Y1FunctionField ℚ L) _ _
      (y1JRatFuncHom (algebraMap ℚ ℂ) L h4).toAlgebra.toModule
    exact finiteDimensional_y1FunctionField_ratFunc (algebraMap ℚ ℂ) L h4
  have _ : FiniteDimensional K₀ K_W := finiteDimensional_heckeSplitField L ℓ h4 hℓ
  have _ : FiniteDimensional (RatFunc ℚ) K_W := Module.Finite.trans K₀ K_W
  have _ : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have _ : Algebra.IsSeparable (RatFunc ℚ) K_W := inferInstance
  -- `WFin L ℓ h4` coincides with `integralClosure R[X] K_W` because `Y1CoordRing R L` is finite
  -- (hence integral) over `R[X]`.
  have hfinA : Module.Finite R[X] (Y1CoordRing R L) :=
    RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
  have hintA : Algebra.IsIntegral R[X] (Y1CoordRing R L) := Algebra.IsIntegral.of_finite _ _
  have heq : (integralClosure (Y1CoordRing R L) K_W).toSubring =
      (integralClosure R[X] K_W).toSubring := by
    ext z
    exact ⟨fun hz ↦ isIntegral_trans (R := R[X]) (A := Y1CoordRing R L) (x := z) hz,
      fun hz ↦ hz.tower_top⟩
  have hfin_poly : Module.Finite R[X] (integralClosure R[X] K_W) :=
    IsIntegralClosure.finite R[X] (RatFunc ℚ) K_W (integralClosure R[X] K_W)
  let _ : Algebra R[X] (WFin L ℓ h4) :=
    ((algebraMap (Y1CoordRing R L) (WFin L ℓ h4)).comp (y1JAlgHom R L).toRingHom).toAlgebra
  have _ : IsScalarTower R[X] (Y1CoordRing R L) (WFin L ℓ h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eLin : integralClosure R[X] K_W ≃ₗ[R[X]] WFin L ℓ h4 :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ (integralClosure R[X] K_W).toSubring := x.2
        rwa [← heq] at hx⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ (integralClosure (Y1CoordRing R L) K_W).toSubring := x.2
        rwa [heq] at hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : Module.Finite R[X] (WFin L ℓ h4) := Module.Finite.equiv eLin
  exact Module.Finite.of_restrictScalars_finite R[X] (Y1CoordRing R L) (WFin L ℓ h4)

/-- Injectivity of `y1JAlgHom ℚ L : ℚ[X] →+* Y1CoordRing ℚ L`. -/
theorem injective_y1JAlgHom_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (y1JAlgHom ℚ L).toRingHom := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hEq : y1JAlgHom ℚ L = Polynomial.aeval (y1JInvariant ℚ L) :=
    Polynomial.algHom_ext (by simp [y1JAlgHom_X])
  exact transcendental_y1JInvariant_rat L h4 ⟨p, hp0, by
    change Polynomial.aeval (y1JInvariant ℚ L) p = 0
    rw [← hEq]; exact hp⟩

/-- Underlying ring homomorphism of `y1InvJRatFuncHom` (avoids `RatFunc ℚ` algebra diamonds). -/
def y1InvJRatFuncRingHom {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    RatFunc K →+* Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  @AlgHom.toRingHom K (RatFunc K) (Y1FunctionField K L) _ _ _
    (RatFunc.instAlgebraOfPolynomial K K) _ (y1InvJRatFuncHom φℂ L h4)

theorem y1InvJRatFuncRingHom_C {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : K) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    y1InvJRatFuncRingHom φℂ L h4 (algebraMap K[X] (RatFunc K) (Polynomial.C c)) =
      algebraMap K (Y1FunctionField K L) c := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  exact @AlgHom.commutes K (RatFunc K) (Y1FunctionField K L) _ _ _
    (RatFunc.instAlgebraOfPolynomial K K) _ (y1InvJRatFuncHom φℂ L h4) c

theorem y1InvJRatFuncRingHom_X {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    y1InvJRatFuncRingHom φℂ L h4 (algebraMap K[X] (RatFunc K) Polynomial.X) =
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L))⁻¹ := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  change y1InvJRatFuncHom φℂ L h4 (algebraMap K[X] (RatFunc K) Polynomial.X) = _
  rw [RatFunc.algebraMap_X]
  exact y1InvJRatFuncHom_X φℂ L h4

/-- `Y1FunctionField ℚ L` is finite-dimensional over `RatFunc ℚ` via `j⁻¹`. -/
theorem finiteDimensional_y1FunctionField_invJ (φℂ : ℚ →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc ℚ) (Y1FunctionField ℚ L) :=
      (y1InvJRatFuncRingHom φℂ L h4).toAlgebra
    FiniteDimensional (RatFunc ℚ) (Y1FunctionField ℚ L) := by
  have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  let K₀ := Y1FunctionField ℚ L
  let fInv : RatFunc ℚ →+* K₀ := y1InvJRatFuncRingHom φℂ L h4
  let fJ : RatFunc ℚ →+* K₀ :=
    @AlgHom.toRingHom ℚ (RatFunc ℚ) K₀ _ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _
      (y1JRatFuncHom φℂ L h4)
  have hfd_j : @Module.Finite (RatFunc ℚ) K₀ _ _ fJ.toAlgebra.toModule :=
    finiteDimensional_y1FunctionField_ratFunc φℂ L h4
  let _ : Algebra (RatFunc ℚ) K₀ := fJ.toAlgebra
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc ℚ) (M := K₀)
  have hspan : ∀ z : K₀, ∃ c : Fin n → RatFunc ℚ, ∑ i, fJ (c i) * b i = z := fun z ↦ by
    have hz : z ∈ Submodule.span (RatFunc ℚ) (Set.range b) := hb.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c, rfl⟩
  let _ : Algebra (RatFunc ℚ) K₀ := fInv.toAlgebra
  let f : (Fin n → RatFunc ℚ) →ₗ[RatFunc ℚ] K₀ :=
    { toFun := fun g ↦ ∑ i, fInv (g i) * b i
      map_add' := fun _ _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        change ∑ i, fInv (r * g i) * b i = fInv r * ∑ i, fInv (g i) * b i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, mul_assoc] }
  refine Module.Finite.of_surjective f fun z ↦ ?_
  obtain ⟨c, rfl⟩ := hspan z
  let invEq : RatFunc ℚ ≃+* RatFunc ℚ :=
    @AlgEquiv.toRingEquiv ℚ (RatFunc ℚ) (RatFunc ℚ) _ _ _
      (RatFunc.instAlgebraOfPolynomial ℚ ℚ) (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      (ratFuncInvEquiv ℚ)
  have hfInv_eq : fInv = fJ.comp invEq.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
    apply Polynomial.ringHom_ext
    · intro q
      change fInv (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q)) =
        fJ (invEq (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q)))
      have h1 : fInv (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q)) = algebraMap ℚ K₀ q :=
        y1InvJRatFuncRingHom_C φℂ L h4 q
      have h2 : invEq (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q)) =
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) :=
        @AlgEquiv.commutes ℚ (RatFunc ℚ) (RatFunc ℚ) _ _ _
          (RatFunc.instAlgebraOfPolynomial ℚ ℚ) (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
          (ratFuncInvEquiv ℚ) q
      have h3 : fJ (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q)) = algebraMap ℚ K₀ q :=
        @AlgHom.commutes ℚ (RatFunc ℚ) K₀ _ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _
          (y1JRatFuncHom φℂ L h4) q
      rw [h1, h2, h3]
    · change fInv (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) =
        fJ (invEq (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X))
      have h1 : fInv (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) =
          (algebraMap (Y1CoordRing ℚ L) K₀ (y1JInvariant ℚ L))⁻¹ :=
        y1InvJRatFuncRingHom_X φℂ L h4
      rw [RatFunc.algebraMap_X] at h1 ⊢
      have h2 : invEq RatFunc.X = RatFunc.X⁻¹ := ratFuncInvEquiv_X ℚ
      have h3 : fJ RatFunc.X = algebraMap (Y1CoordRing ℚ L) K₀ (y1JInvariant ℚ L) :=
        y1JRatFuncHom_X φℂ L h4
      rw [h1, h2, map_inv₀, h3]
  refine ⟨fun i ↦ invEq.symm (c i), ?_⟩
  change ∑ i, fInv (invEq.symm (c i)) * b i = ∑ i, fJ (c i) * b i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [hfInv_eq, RingHom.comp_apply]
  exact congrArg fJ (invEq.apply_symm_apply (c i))

/-- `WInf L ℓ h4` is a finite module over `Y1Inf L h4`. -/
theorem moduleFinite_wInf (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Module.Finite (Y1Inf L h4) (WInf L ℓ h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : IsDomain (AwayLevel L) := isDomain_awayLevel L
  have : IsIntegrallyClosed (AwayLevel L)[X] := isIntegrallyClosed_awayLevel_poly L
  let R := AwayLevel L
  let K₀ := Y1FunctionField ℚ L
  let K_W := HeckeSplitField L ℓ h4
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing R ℚ := isFractionRing_awayLevel_rat L
  let _ : Algebra R[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (localizationAwayIntToRat L))).toAlgebra
  have _ : IsFractionRing R[X] (RatFunc ℚ) := isFractionRing_polynomial_ratFunc (A := R) (K := ℚ)
  let _ : Algebra (Y1Inf L h4) K_W := (y1InfToSplitField L ℓ h4).toAlgebra
  let _ : Algebra R[X] K₀ := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra R[X] K_W := ((algebraMap K₀ K_W).comp (y1InvJPolyHom L h4)).toAlgebra
  have _ : IsScalarTower R[X] (Y1Inf L h4) K_W := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    change algebraMap K₀ K_W (y1InvJPolyHom L h4 p) =
      algebraMap K₀ K_W (y1InfToFunctionField L h4 (algebraMap R[X] (Y1Inf L h4) p))
    congr 1
    rw [y1InfToFunctionField_apply]
    exact ((y1InfAlgEquivPoly L h4).commutes p).symm |> congrArg Subtype.val
  let fInv : RatFunc ℚ →+* K₀ := y1InvJRatFuncRingHom (algebraMap ℚ ℂ) L h4
  let _ : Algebra (RatFunc ℚ) K₀ := fInv.toAlgebra
  let _ : Algebra (RatFunc ℚ) K_W := ((algebraMap K₀ K_W).comp fInv).toAlgebra
  have _ : IsScalarTower (RatFunc ℚ) K₀ K_W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R[X] (RatFunc ℚ) K_W := by
    refine IsScalarTower.of_algebraMap_eq fun p ↦ ?_
    change algebraMap K₀ K_W (y1InvJPolyHom L h4 p) =
      algebraMap K₀ K_W (fInv (algebraMap ℚ[X] (RatFunc ℚ) (p.map (localizationAwayIntToRat L))))
    congr 1
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [Polynomial.map_add, (y1InvJPolyHom L h4).map_add,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_add, fInv.map_add, h₁, h₂]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, (y1InvJPolyHom L h4).map_mul,
        (y1InvJPolyHom L h4).map_pow, (algebraMap ℚ[X] (RatFunc ℚ)).map_mul,
        (algebraMap ℚ[X] (RatFunc ℚ)).map_pow, fInv.map_mul, fInv.map_pow]
      congr 1
      · rw [y1InvJPolyHom_C L h4 r]
        exact (y1InvJRatFuncRingHom_C (algebraMap ℚ ℂ) L h4 (localizationAwayIntToRat L r)).symm
      · congr 1
        rw [y1InvJPolyHom_X L h4]
        exact (y1InvJRatFuncRingHom_X (algebraMap ℚ ℂ) L h4).symm
  have _ : FiniteDimensional (RatFunc ℚ) K₀ :=
    finiteDimensional_y1FunctionField_invJ (algebraMap ℚ ℂ) L h4
  have _ : FiniteDimensional K₀ K_W := finiteDimensional_heckeSplitField L ℓ h4 hℓ
  have _ : FiniteDimensional (RatFunc ℚ) K_W := Module.Finite.trans K₀ K_W
  have _ : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have _ : Algebra.IsSeparable (RatFunc ℚ) K_W := inferInstance
  have hfinB : Module.Finite R[X] (Y1Inf L h4) := inferInstance
  have hintB : Algebra.IsIntegral R[X] (Y1Inf L h4) := Algebra.IsIntegral.of_finite _ _
  have heq : (integralClosure (Y1Inf L h4) K_W).toSubring =
      (integralClosure R[X] K_W).toSubring := by
    ext z
    exact ⟨fun hz ↦ isIntegral_trans (R := R[X]) (A := Y1Inf L h4) (x := z) hz,
      fun hz ↦ hz.tower_top⟩
  have hfin_poly : Module.Finite R[X] (integralClosure R[X] K_W) :=
    IsIntegralClosure.finite R[X] (RatFunc ℚ) K_W (integralClosure R[X] K_W)
  let _ : Algebra R[X] (WInf L ℓ h4) :=
    ((algebraMap (Y1Inf L h4) (WInf L ℓ h4)).comp (algebraMap R[X] (Y1Inf L h4))).toAlgebra
  have _ : IsScalarTower R[X] (Y1Inf L h4) (WInf L ℓ h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eLin : integralClosure R[X] K_W ≃ₗ[R[X]] WInf L ℓ h4 :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ (integralClosure R[X] K_W).toSubring := x.2
        rwa [← heq] at hx⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ (integralClosure (Y1Inf L h4) K_W).toSubring := x.2
        rwa [heq] at hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ Subtype.ext <| by
        change algebraMap R[X] K_W r * x.1 =
          algebraMap (Y1Inf L h4) K_W (algebraMap R[X] (Y1Inf L h4) r) * x.1
        rw [← IsScalarTower.algebraMap_apply R[X] (Y1Inf L h4) K_W] }
  have _ : Module.Finite R[X] (WInf L ℓ h4) := Module.Finite.equiv eLin
  exact Module.Finite.of_restrictScalars_finite R[X] (Y1Inf L h4) (WInf L ℓ h4)


theorem isIntegral_pow_mul_of_isIntegral_localization_away {A K : Type*} [CommRing A]
    [Field K] (f : A →+* K) (s : A) (hs : f s ≠ 0) {z : K}
    (hz : let _ : Algebra (Localization.Away s) K :=
        (IsLocalization.Away.lift s (g := f) (isUnit_iff_ne_zero.mpr hs)).toAlgebra
      IsIntegral (Localization.Away s) z) :
    ∃ n : ℕ, let _ : Algebra A K := f.toAlgebra; IsIntegral A (f s ^ n * z) := by
  let _ : Algebra A K := f.toAlgebra
  let fLoc : Localization.Away s →+* K :=
    IsLocalization.Away.lift s (g := f) (isUnit_iff_ne_zero.mpr hs)
  let _ : Algebra (Localization.Away s) K := fLoc.toAlgebra
  obtain ⟨P, hPm, hPe⟩ := hz
  -- Clear denominators of all coefficients of `P` using a uniform power `s ^ m`.
  have hcoeff : ∀ k : ℕ, ∃ m : ℕ, ∃ a : A,
      algebraMap A (Localization.Away s) s ^ m * P.coeff k = algebraMap A _ a := by
    intro k
    obtain ⟨⟨a, t⟩, hk⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) (P.coeff k)
    obtain ⟨m, hm⟩ := t.2
    refine ⟨m, a, ?_⟩
    rw [← hk, ← map_pow]
    have hspec : IsLocalization.mk' (Localization.Away s) a t *
        algebraMap A (Localization.Away s) t.1 = algebraMap A (Localization.Away s) a :=
      IsLocalization.mk'_spec (Localization.Away s) a t
    have hm' : t.1 = s ^ m := hm.symm
    rw [mul_comm, ← hm']
    exact hspec
  choose m a hma using hcoeff
  let M : ℕ := (Finset.range (P.natDegree + 1)).sup m
  let Q : A[X] := Polynomial.X ^ P.natDegree +
    ∑ k ∈ Finset.range P.natDegree,
      Polynomial.C (s ^ (M * (P.natDegree - k) - m k) * a k) * Polynomial.X ^ k
  have hQm : Q.Monic := by
    have hdeg_lt : (∑ k ∈ Finset.range P.natDegree,
        Polynomial.C (s ^ (M * (P.natDegree - k) - m k) * a k) * Polynomial.X ^ k).degree <
        (P.natDegree : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun k hk ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    exact Polynomial.monic_X_pow_add hdeg_lt
  refine ⟨M, Q, hQm, ?_⟩
  have hmul := congrArg (f s ^ (M * P.natDegree) * ·) hPe
  rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, ← Polynomial.coe_eval₂RingHom, map_sum]
  simp only [Polynomial.coe_eval₂RingHom]
  have hlead : algebraMap (Localization.Away s) K (P.coeff P.natDegree) = 1 := by
    change fLoc P.leadingCoeff = 1; rw [hPm.leadingCoeff, map_one]
  rw [Finset.sum_range_succ, hlead, one_mul, add_comm] at hmul
  rw [← hmul]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm M P.natDegree]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < P.natDegree := Finset.mem_range.mp hk
    have hle : m k ≤ M * (P.natDegree - k) := by
      have hmM : m k ≤ M := Finset.le_sup (f := m) (Finset.mem_range.mpr (by omega))
      have hpos : 1 ≤ P.natDegree - k := by omega
      calc m k ≤ M := hmM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (P.natDegree - k) := Nat.mul_le_mul_left M hpos
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow, ← pow_mul]
    have hfa : f (a k) = f s ^ m k * fLoc (P.coeff k) := by
      have h1 := congrArg fLoc (hma k)
      simp only [map_mul, map_pow, fLoc, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    change f (s ^ (M * (P.natDegree - k) - m k) * a k) * (f s ^ (M * k) * z ^ k) =
      f s ^ (M * P.natDegree) * (fLoc (P.coeff k) * z ^ k)
    rw [map_mul, map_pow, hfa]
    have hexp : M * (P.natDegree - k) - m k + m k + M * k = M * P.natDegree := by
      rw [Nat.sub_add_cancel hle, ← Nat.mul_add, Nat.sub_add_cancel hklt.le]
    calc f s ^ (M * (P.natDegree - k) - m k) * (f s ^ m k * fLoc (P.coeff k)) *
            (f s ^ (M * k) * z ^ k)
        = f s ^ (M * (P.natDegree - k) - m k + m k + M * k) * (fLoc (P.coeff k) * z ^ k) := by
          rw [pow_add, pow_add]; ring
      _ = f s ^ (M * P.natDegree) * (fLoc (P.coeff k) * z ^ k) := by rw [hexp]


end ChartRings

/-! ### Section 2: Glued Scheme `xOneHeckeSplitScheme` and Finite Projection to `X₁(L)` -/

section GluedScheme

/-- Left gluing open immersion `Spec (WFin)[1/j] ⟶ Spec WFin`. -/
def wGlueInl (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Spec (.of (Localization.Away (wFinJ L ℓ h4))) ⟶ Spec (.of (WFin L ℓ h4)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (WFin L ℓ h4) (Localization.Away (wFinJ L ℓ h4))))

theorem wGlueInl_eq (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    wGlueInl L ℓ h4 =
      Spec.map (CommRingCat.ofHom
        (algebraMap (WFin L ℓ h4) (Localization.Away (wFinJ L ℓ h4)))) := by
  rfl

instance isOpenImmersion_wGlueInl (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsOpenImmersion (wGlueInl L ℓ h4) :=
  IsOpenImmersion.of_isLocalization (wFinJ L ℓ h4)


end GluedScheme


end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
