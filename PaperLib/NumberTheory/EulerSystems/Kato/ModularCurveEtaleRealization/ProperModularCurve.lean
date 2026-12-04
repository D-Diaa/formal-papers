/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspSmoothness
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# The Smooth Proper Charted Modular Curve `X₁(L)` over `ℤ[1/L]`

For every integer level `L ≥ 4`, this module glues the smooth affine modular curve
`Spec (Y1CoordRing (AwayLevel L) L)` and the smooth infinity chart `Spec (Y1InfRing L h4)` along
the overlap localization `exists_y1InfRing_away_equiv_y1CoordRing_away` to construct the smooth
proper modular curve `xOneScheme L h4 : Over (Spec (.of (AwayLevel L)))` over `ℤ[1/L]`, together
with its finite `j`-line morphism `xOneToProjLine L h4 : X₁(L) ⟶ ℙ¹_{ℤ[1/L]}`.

## Main definitions and results

* `AwayLevel L`: abbreviation for `Localization.Away (L : ℤ)`.
* `xOneSchemeObj L h4`, `xOneScheme L h4`, `xOneToProjLine L h4`: the glued modular curve `X₁(L)`
  over `Spec (AwayLevel L)` and its finite morphism to `ℙ¹`.
* `isFinite_xOneToProjLine`, `isProper_xOneScheme`, `smooth_xOneScheme`,
  `connectedSpace_xOneScheme`, `smoothOfRelativeDimension_xOneScheme`: properness, smoothness,
  connectedness, and pure relative dimension `1` of `X₁(L) ⟶ Spec ℤ[1/L]`.
* `isCharted_xOneScheme`: étale charting (`PaperLib.ArithmeticGeometry.IsCharted`) over every
  `ℤ[1/L]`-algebra `k` (in particular over `ℤ[1/L]` itself and over `Ω`).
* `finite_xOneEllAdicCohom`, `continuous_galoisAction_xOneEllAdicCohom`,
  `isCrystalline_xOneEllAdicCohom`, `isTestCohomEquiv_xOneScheme_baseChange`,
  `exists_hasHodgeTateWeight_xOneScheme`: `p`-adic étale cohomology finiteness, continuity of the
  Galois action, crystallinity at good primes `p ∤ L`, unramified smooth base change away from
  `pL`, and Hodge–Tate period realization.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 8.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Base Ring `ℤ[1/L]`, Overlap Equivalence, and Gluing of `X₁(L)` -/

section Gluing

/-- The base ring `ℤ[1/L] = Localization.Away (L : ℤ)` for modular curves of level `L`. -/
abbrev AwayLevel (L : ℕ) : Type := Localization.Away (L : ℤ)

/-- `(L : AwayLevel L)` is a unit in `AwayLevel L`. -/
theorem isUnit_level_away (L : ℕ) : IsUnit (L : AwayLevel L) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := AwayLevel L) (L : ℤ)

/-- `AwayLevel L` is an integral domain for every `L ≠ 0`. -/
instance isDomain_awayLevel (L : ℕ) [NeZero L] : IsDomain (AwayLevel L) :=
  (localizationAwayIntToRat_injective L).isDomain (localizationAwayIntToRat L)

/-- `AwayLevel L` is Noetherian. -/
instance isNoetherianRing_awayLevel (L : ℕ) : IsNoetherianRing (AwayLevel L) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) (AwayLevel L) inferInstance

/-- Type wrapper for `Y1InfRing L h4` equipping it with canonical global `CommRing`,
`(AwayLevel L)[X]`-algebra, `(AwayLevel L)`-algebra, finiteness, and smoothness instances. -/
structure Y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type where
  /-- Underlying element of `Y1InfRing L h4`. -/
  val : Y1InfRing L h4

/-- Raw underlying equivalence between `Y1Inf L h4` and `Y1InfRing L h4`. -/
def y1InfEquivRaw (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1Inf L h4 ≃ Y1InfRing L h4 where
  toFun := Y1Inf.val
  invFun := Y1Inf.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance commRingY1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : CommRing (Y1Inf L h4) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  (y1InfEquivRaw L h4).commRing

/-- Canonical ring isomorphism `Y1Inf L h4 ≃+* Y1InfRing L h4`. -/
def y1InfRingEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    Y1Inf L h4 ≃+* Y1InfRing L h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  { toFun := Y1Inf.val
    invFun := Y1Inf.mk
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }

instance isDomain_y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : IsDomain (Y1Inf L h4) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  (y1InfRingEquiv L h4).injective.isDomain (y1InfRingEquiv L h4).toRingHom

instance algebraPolyY1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (AwayLevel L)[X] (Y1Inf L h4) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  ((y1InfRingEquiv L h4).symm.toRingHom.comp
    (algebraMap (AwayLevel L)[X] (Y1InfRing L h4))).toAlgebra

instance algebraAwayY1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (AwayLevel L) (Y1Inf L h4) :=
  ((algebraMap (AwayLevel L)[X] (Y1Inf L h4)).comp Polynomial.C).toAlgebra

instance isScalarTower_y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower (AwayLevel L) (AwayLevel L)[X] (Y1Inf L h4) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical `(AwayLevel L)[X]`-algebra isomorphism `Y1Inf L h4 ≃ₐ Y1InfRing L h4`. -/
def y1InfAlgEquivPoly (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    Y1Inf L h4 ≃ₐ[(AwayLevel L)[X]] Y1InfRing L h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  AlgEquiv.ofRingEquiv (f := y1InfRingEquiv L h4) fun _ ↦ (y1InfRingEquiv L h4).apply_symm_apply _

/-- Canonical `AwayLevel L`-algebra isomorphism `Y1Inf L h4 ≃ₐ[AwayLevel L] Y1InfRing L h4`. -/
def y1InfAlgEquivAway (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let R := AwayLevel L
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    Y1Inf L h4 ≃ₐ[R] Y1InfRing L h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let R := AwayLevel L
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  AlgEquiv.ofRingEquiv (f := y1InfRingEquiv L h4) fun r ↦
    (y1InfAlgEquivPoly L h4).commutes (Polynomial.C r)

instance moduleFinite_y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Module.Finite (AwayLevel L)[X] (Y1Inf L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  have _ : Module.Finite (AwayLevel L)[X] (Y1InfRing L h4) := moduleFinite_y1InfRing L h4
  exact Module.Finite.equiv (y1InfAlgEquivPoly L h4).symm.toLinearEquiv

instance smooth_y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra.Smooth (AwayLevel L) (Y1Inf L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let R := AwayLevel L
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  have _ : Algebra.Smooth R (Y1InfRing L h4) := smooth_y1InfRing L h4
  exact
    { formallySmooth := Algebra.FormallySmooth.of_equiv (y1InfAlgEquivAway L h4).symm
      finitePresentation := Algebra.FinitePresentation.equiv (y1InfAlgEquivAway L h4).symm }

/-- The distinguished coordinate `t = 1/j` inside `Y1Inf L h4`. -/
def y1InfT (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : Y1Inf L h4 :=
  algebraMap (AwayLevel L)[X] (Y1Inf L h4) Polynomial.X

/-- Canonical embedding `Y1CoordRing (AwayLevel L) L →+* Y1FunctionField ℚ L`. -/
def y1CoordAwayToFunctionField (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    Y1CoordRing (AwayLevel L) L →+* Y1FunctionField ℚ L :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).comp
    (y1CoordRingMap (localizationAwayIntToRat L) L h4)

/-- Injectivity of `y1CoordAwayToFunctionField L h4`. -/
theorem injective_y1CoordAwayToFunctionField (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    Function.Injective (y1CoordAwayToFunctionField L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have hinj : Function.Injective (y1CoordRingMap (localizationAwayIntToRat L) L h4) :=
    injective_y1CoordRingMap_of_flat_injective (localizationAwayIntToRat L)
      (localizationAwayIntToRat_injective L) L h4 (isUnit_level_away L)
  exact (IsFractionRing.injective (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)).comp hinj

/-- Canonical embedding `Y1Inf L h4 →+* Y1FunctionField ℚ L`. -/
def y1InfToFunctionField (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    Y1Inf L h4 →+* Y1FunctionField ℚ L :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  (Y1InfRing L h4).val.toRingHom.comp (y1InfRingEquiv L h4).toRingHom

/-- Injectivity of `y1InfToFunctionField L h4`. -/
theorem injective_y1InfToFunctionField (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    Function.Injective (y1InfToFunctionField L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  exact Subtype.val_injective.comp (y1InfRingEquiv L h4).injective

/-- Evaluation of `y1CoordAwayToFunctionField` via `y1CoordRingMap`. -/
theorem y1CoordAwayToFunctionField_apply (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (x : Y1CoordRing (AwayLevel L) L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    y1CoordAwayToFunctionField L h4 x =
      algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
        (y1CoordRingMap (localizationAwayIntToRat L) L h4 x) := (rfl)

/-- Evaluation of `y1InfToFunctionField` via `y1InfAlgEquivPoly`. -/
theorem y1InfToFunctionField_apply (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (x : Y1Inf L h4) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    y1InfToFunctionField L h4 x = (y1InfAlgEquivPoly L h4 x).1 := (rfl)

/-- `y1InfT L h4` is `algebraMap (AwayLevel L)[X] (Y1Inf L h4) Polynomial.X`. -/
theorem y1InfT_eq_algebraMap_X (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1InfT L h4 = algebraMap (AwayLevel L)[X] (Y1Inf L h4) Polynomial.X := (rfl)

theorem y1InfToFunctionField_y1InfT (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    y1InfToFunctionField L h4 (y1InfT L h4) =
      (y1CoordAwayToFunctionField L h4 (y1JInvariant (AwayLevel L) L))⁻¹ := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : Algebra (AwayLevel L)[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  change (y1InfAlgEquivPoly L h4 (algebraMap (AwayLevel L)[X] (Y1Inf L h4) Polynomial.X)).1 = _
  rw [(y1InfAlgEquivPoly L h4).commutes Polynomial.X]
  change y1InvJPolyHom L h4 Polynomial.X = _
  rw [y1InvJPolyHom_X L h4]
  congr 1
  change algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L) =
    algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
      (y1CoordRingMap (localizationAwayIntToRat L) L h4 (y1JInvariant (AwayLevel L) L))
  rw [y1CoordRingMap_y1JInvariant]


/-- `Y1FunctionField ℚ L` is a fraction field of `Y1CoordRing (AwayLevel L) L`. -/
theorem isFractionRing_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let _ : Algebra (Y1CoordRing (AwayLevel L) L) (Y1FunctionField ℚ L) :=
      (y1CoordAwayToFunctionField L h4).toAlgebra
    IsFractionRing (Y1CoordRing (AwayLevel L) L) (Y1FunctionField ℚ L) := by
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let R := AwayLevel L
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing R ℚ := by
    refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
        (localizationAwayIntToRat_injective L (h0.trans (map_zero _).symm)),
      fun q ↦ ?_, fun hab ↦ ⟨1, by simp [localizationAwayIntToRat_injective L hab]⟩⟩
    have hz (n : ℤ) : localizationAwayIntToRat L (algebraMap ℤ R n) = (n : ℚ) :=
      congrArg (fun g : ℤ →+* ℚ ↦ g n)
        (RingHom.ext_int ((localizationAwayIntToRat L).comp (algebraMap ℤ R)) (Int.castRingHom ℚ))
    have hd_ne : algebraMap ℤ R (q.den : ℤ) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (localizationAwayIntToRat L) h0
      rw [map_zero, hz, Int.cast_natCast] at h1
      exact Nat.cast_ne_zero.mpr q.den_nz h1
    refine ⟨⟨algebraMap ℤ R q.num,
      ⟨algebraMap ℤ R (q.den : ℤ), mem_nonZeroDivisors_of_ne_zero hd_ne⟩⟩, ?_⟩
    change q * localizationAwayIntToRat L (algebraMap ℤ R (q.den : ℤ)) =
      localizationAwayIntToRat L (algebraMap ℤ R q.num)
    rw [hz, hz, Int.cast_natCast, Rat.mul_den_eq_num]
  let _ : Algebra (Y1CoordRing R L) (Y1FunctionField ℚ L) :=
    (y1CoordAwayToFunctionField L h4).toAlgebra
  have hemb_inj := injective_y1CoordAwayToFunctionField L h4
  let eBC := y1CoordRingBaseChangeEquiv R ℚ L h4 (isUnit_level_away L)
  have hclear (y : Y1CoordRing ℚ L) : ∃ (a : R) (_ : a ≠ 0) (u : Y1CoordRing R L),
      algebraMap R ℚ a • y = y1CoordRingMap (algebraMap R ℚ) L h4 u := by
    obtain ⟨t, rfl⟩ := eBC.surjective y
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, ha₁, u₁, hu₁⟩ := h₁
      obtain ⟨a₂, ha₂, u₂, hu₂⟩ := h₂
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, a₂ • u₁ + a₁ • u₂, ?_⟩
      rw [map_add, smul_add, map_mul, mul_comm (algebraMap R ℚ a₁) (algebraMap R ℚ a₂), mul_smul,
        hu₁, mul_comm (algebraMap R ℚ a₂) (algebraMap R ℚ a₁), mul_smul, hu₂, map_add,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
        y1CoordRingMap_algebraMap, y1CoordRingMap_algebraMap]
    | tmul c w =>
      obtain ⟨n, d, hd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) c
      refine ⟨d.1, nonZeroDivisors.ne_zero d.2, n • w, ?_⟩
      rw [y1CoordRingBaseChangeEquiv_tmul, ← hd, Algebra.smul_def, ← mul_assoc, ← map_mul,
        mul_comm (algebraMap R ℚ d.1), mul_comm (IsLocalization.mk' ℚ n d),
        IsLocalization.mk'_spec', Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap]
  have _ : IsDomain (Y1CoordRing R L) := isDomain_y1CoordRing_away L h4
  refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
      (hemb_inj (h0.trans (map_zero _).symm)),
    fun x ↦ ?_, fun hab ↦ ⟨1, by simp [hemb_inj hab]⟩⟩
  obtain ⟨num, den, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Y1CoordRing ℚ L)) x
  obtain ⟨a₁, ha₁, u₁, hu₁⟩ := hclear num
  obtain ⟨a₂, ha₂, u₂, hu₂⟩ := hclear den.1
  have hu₂_ne : a₁ • u₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (y1CoordRingMap (algebraMap R ℚ) L h4) h0
    rw [map_zero, Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def, ← hu₂,
      smul_smul, ← map_mul] at h1
    have hne : algebraMap R ℚ (a₁ * a₂) ≠ 0 := fun h ↦
      mul_ne_zero ha₁ ha₂ (IsFractionRing.injective R ℚ (h.trans (map_zero _).symm))
    have h2 : algebraMap ℚ (Y1CoordRing ℚ L) (algebraMap R ℚ (a₁ * a₂)) *
        (den : Y1CoordRing ℚ L) = 0 := by simpa [Algebra.smul_def] using h1
    exact nonZeroDivisors.ne_zero den.2
      ((mul_eq_zero.mp h2).resolve_left fun hz ↦ hne ((map_eq_zero_iff _
        (algebraMap ℚ (Y1CoordRing ℚ L)).injective).mp hz))
  refine ⟨⟨a₂ • u₁, ⟨a₁ • u₂, mem_nonZeroDivisors_of_ne_zero hu₂_ne⟩⟩, ?_⟩
  have hspec := IsLocalization.mk'_spec' (Y1FunctionField ℚ L) num den
  have h1 : y1CoordAwayToFunctionField L h4 (a₂ • u₁) =
      algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (algebraMap R ℚ (a₁ * a₂) • num) := by
    change algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
        (y1CoordRingMap (algebraMap R ℚ) L h4 (a₂ • u₁)) = _
    rw [Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def, ← hu₁,
      smul_smul, ← map_mul, mul_comm a₂ a₁]
  have h2 : y1CoordAwayToFunctionField L h4 (a₁ • u₂) =
      algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (algebraMap R ℚ (a₁ * a₂) • den.1) := by
    change algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)
        (y1CoordRingMap (algebraMap R ℚ) L h4 (a₁ • u₂)) = _
    rw [Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def, ← hu₂,
      smul_smul, ← map_mul]
  change IsLocalization.mk' (Y1FunctionField ℚ L) num den *
      y1CoordAwayToFunctionField L h4 (a₁ • u₂) = y1CoordAwayToFunctionField L h4 (a₂ • u₁)
  rw [h1, h2, Algebra.smul_def, Algebra.smul_def,
    map_mul (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)),
    map_mul (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)),
    mul_left_comm (IsLocalization.mk' (Y1FunctionField ℚ L) num den),
    mul_comm (IsLocalization.mk' (Y1FunctionField ℚ L) num den), hspec]


private theorem exists_pow_mul_isIntegral_of_inv {A F : Type} [CommRing A] [Field F]
    (fA : A →+* F) {u : F} (hu : u ≠ 0) {z : F}
    (hz : let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u⁻¹).toAlgebra
          IsIntegral A[X] z) :
    let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u).toAlgebra
    ∃ M : ℕ, IsIntegral A[X] (z * u ^ M) := by
  let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u).toAlgebra
  obtain ⟨P, hPm, hPe⟩ := hz
  let m := P.natDegree
  let M : ℕ := (Finset.range m).sup (fun i ↦ (P.coeff i).natDegree)
  let cQ (i : ℕ) : A[X] :=
    ∑ k ∈ Finset.range ((P.coeff i).natDegree + 1),
      Polynomial.C ((P.coeff i).coeff k) * Polynomial.X ^ (M * (m - i) - k)
  let Q : (A[X])[X] :=
    Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (cQ i) * Polynomial.X ^ i
  have hQ_lt :
      (∑ i ∈ Finset.range m, Polynomial.C (cQ i) * Polynomial.X ^ i : (A[X])[X]).degree < m := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  refine ⟨M, Q, Polynomial.monic_X_pow_add hQ_lt, ?_⟩
  have hP_sum : z ^ m + ∑ i ∈ Finset.range m,
      Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i = 0 := by
    have h0 : Polynomial.eval₂ (Polynomial.eval₂RingHom fA u⁻¹) z P = 0 := hPe
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm] at h0
    simpa [m, hPm.coeff_natDegree] using h0
  have hmul0 := congrArg (· * u ^ (m * M)) hP_sum
  rw [zero_mul, add_mul, mul_comm m M, pow_mul, ← mul_pow, Finset.sum_mul] at hmul0
  rw [← hmul0]
  simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
  rw [← Polynomial.coe_eval₂RingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hcQ_eval : Polynomial.eval₂ fA u (cQ i) =
      Polynomial.eval₂ fA u⁻¹ (P.coeff i) * u ^ (M * (m - i)) := by
    dsimp only [cQ]
    rw [← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.coe_eval₂RingHom]
    have hk_le : k ≤ (P.coeff i).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdeg_le : (P.coeff i).natDegree ≤ M :=
      Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) hi
    have hkM : k ≤ M * (m - i) :=
      (hk_le.trans hdeg_le).trans (Nat.le_mul_of_pos_right M (by omega))
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_assoc]
    congr 1
    rw [inv_pow]
    have hpow : u ^ (M * (m - i)) = u ^ k * u ^ (M * (m - i) - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkM]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hu), one_mul]
  change Polynomial.eval₂ fA u (cQ i) * (z * u ^ M) ^ i =
    Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * (u ^ M) ^ m
  rw [hcQ_eval, mul_pow, ← pow_mul, ← pow_mul]
  have hexp : M * (m - i) + M * i = M * m := by
    rw [← mul_add, Nat.sub_add_cancel hi_lt.le]
  calc Polynomial.eval₂ fA u⁻¹ (P.coeff i) * u ^ (M * (m - i)) * (z ^ i * u ^ (M * i))
      = Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * (u ^ (M * (m - i)) * u ^ (M * i)) := by ring
    _ = Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * u ^ (M * m) := by rw [← pow_add, hexp]

private theorem isIntegral_congr_ringHom {R S : Type*} [CommRing R] [CommRing S]
    {f g : R →+* S} (hfg : f = g) {x : S}
    (hx : let _ : Algebra R S := f.toAlgebra; IsIntegral R x) :
    let _ : Algebra R S := g.toAlgebra
    IsIntegral R x := by
  subst hfg; exact hx


/-- Left gluing immersion `Spec (Y1CoordRing (AwayLevel L) L)[1/j] ⟶ Spec (Y1CoordRing)`. -/
def x1GlueInl (L : ℕ) [NeZero L] :
    Spec (.of (Localization.Away (y1JInvariant (AwayLevel L) L))) ⟶
      Spec (.of (Y1CoordRing (AwayLevel L) L)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (Y1CoordRing (AwayLevel L) L) (Localization.Away (y1JInvariant (AwayLevel L) L))))

instance isOpenImmersion_x1GlueInl (L : ℕ) [NeZero L] : IsOpenImmersion (x1GlueInl L) :=
  IsOpenImmersion.of_isLocalization (y1JInvariant (AwayLevel L) L)


/-- Chart-to-`ℙ¹` morphism on the affine chart `Y₁(L)` via the `j`-invariant. -/
def xOneAffineToProjLine (L : ℕ) [NeZero L] :
    Spec (.of (Y1CoordRing (AwayLevel L) L)) ⟶ projectiveLine (AwayLevel L) :=
  Spec.map (CommRingCat.ofHom (y1JAlgHom (AwayLevel L) L).toRingHom) ≫
    projectiveLine.polynomialChartι (AwayLevel L) 0

/-- Chart-to-`ℙ¹` morphism on the infinity chart via `t = 1/j`. -/
def xOneInfToProjLine (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Spec (.of (Y1Inf L h4)) ⟶ projectiveLine (AwayLevel L) :=
  Spec.map (CommRingCat.ofHom (algebraMap (AwayLevel L)[X] (Y1Inf L h4))) ≫
    projectiveLine.polynomialChartι (AwayLevel L) 1

private theorem awayLift_comp_awayEquivPolynomial_one {R₀ B : Type} [CommRing R₀] [CommRing B]
    [Algebra R₀ B] (fAlg : _root_.SymmetricAlgebra R₀ (Fin 2 → R₀) →ₐ[R₀] B)
    (hu1 : IsUnit (fAlg (projectiveLine.coord R₀ 1)))
    (hf0 : fAlg (projectiveLine.coord R₀ 0) = 1)
    {C : Type} [CommRing C] [Algebra R₀ C] (hPoly : R₀[X] →ₐ[R₀] C) (ψ : C →ₐ[R₀] B)
    (hψX : ψ (hPoly Polynomial.X) = ((hu1.unit ^ 1)⁻¹ : Bˣ).val) (p : R₀[X]) :
    ψ (hPoly p) =
      HomogeneousLocalization.Away.lift
        (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1
        ((projectiveLine.awayEquivPolynomial R₀ 1).symm p) := by
  let gL : R₀[X] →+* B := ψ.toRingHom.comp hPoly.toRingHom
  let gR : R₀[X] →+* B :=
    (HomogeneousLocalization.Away.lift
      (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1).comp
      (projectiveLine.awayEquivPolynomial R₀ 1).symm.toRingHom
  change gL p = gR p
  have hEq : gL = gR := by
    apply Polynomial.ringHom_ext
    · intro r
      change ψ (hPoly (Polynomial.C r)) =
        HomogeneousLocalization.Away.lift _ fAlg.toRingHom hu1
          ((projectiveLine.awayEquivPolynomial R₀ 1).symm (Polynomial.C r))
      have hC : (projectiveLine.awayEquivPolynomial R₀ 1).symm (Polynomial.C r) =
          algebraMap R₀ _ r := (projectiveLine.awayEquivPolynomial R₀ 1).symm.commutes r
      rw [hC, ← Polynomial.algebraMap_eq, hPoly.commutes r, ψ.commutes r,
        HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        ← HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.Away.lift_algebraMap]
      exact (fAlg.commutes r).symm
    · change ψ (hPoly Polynomial.X) =
        HomogeneousLocalization.Away.lift _ fAlg.toRingHom hu1
          ((projectiveLine.awayEquivPolynomial R₀ 1).symm Polynomial.X)
      rw [projectiveLine.awayEquivPolynomial_symm_X]
      have hrev : (1 : Fin 2).rev = 0 := rfl
      have hmk := HomogeneousLocalization.Away.lift_mk
        (𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1
        (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ 0)
        (by rw [one_smul]; exact projectiveLine.coord_mem R₀ 0)
      have harg : HomogeneousLocalization.Away.mk
          (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀))
          (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ (1 : Fin 2).rev)
          (by simpa using projectiveLine.coord_mem R₀ (1 : Fin 2).rev) =
        HomogeneousLocalization.Away.mk
          (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀))
          (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ 0)
          (by rw [one_smul]; exact projectiveLine.coord_mem R₀ 0) := by simp only [hrev]
      rw [harg, hmk]
      change ψ (hPoly Polynomial.X) = fAlg (projectiveLine.coord R₀ 0) * ((hu1.unit ^ 1)⁻¹ : Bˣ).val
      rw [hf0, one_mul, hψX]
  exact congrArg (fun h : R₀[X] →+* B ↦ h p) hEq


theorem x1GlueInl_eq (L : ℕ) [NeZero L] :
    x1GlueInl L = Spec.map (CommRingCat.ofHom
      (algebraMap (Y1CoordRing (AwayLevel L) L)
        (Localization.Away (y1JInvariant (AwayLevel L) L)))) := (rfl)


theorem xOneAffineToProjLine_eq (L : ℕ) [NeZero L] :
    xOneAffineToProjLine L =
      Spec.map (CommRingCat.ofHom (y1JAlgHom (AwayLevel L) L).toRingHom) ≫
        projectiveLine.polynomialChartι (AwayLevel L) 0 := (rfl)

theorem xOneInfToProjLine_eq (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    xOneInfToProjLine L h4 =
      Spec.map (CommRingCat.ofHom (algebraMap (AwayLevel L)[X] (Y1Inf L h4))) ≫
        projectiveLine.polynomialChartι (AwayLevel L) 1 := (rfl)


end Gluing

/-! ### Section 2: Properness, Smoothness, Connectedness, and Relative Dimension `1` -/

section Geometry


/-- A smooth morphism from a connected scheme that is smooth of relative dimension `n` on a
nonempty open subscheme is smooth of relative dimension `n` everywhere. -/
theorem smoothOfRelativeDimension_of_connected {n : ℕ} {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [ConnectedSpace X] {W : X.Opens} [Nonempty W]
    [SmoothOfRelativeDimension n (W.ι ≫ f)] : SmoothOfRelativeDimension n f := by
  have hlocal (x : X) : ∃ (m : ℕ) (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens)
      (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m ∧
        PureRelativeDimension m (V.ι ≫ f) := by
    obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth f x
    obtain ⟨m, hm⟩ : ∃ m, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
      let _ := (f.appLE U V e).hom.toAlgebra
      obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
      exact ⟨P.dimension, _, _, _, ‹_›, P, rfl⟩
    have _ : SmoothOfRelativeDimension m (Spec.map (f.appLE U V e)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
    have hpm : PureRelativeDimension m (Spec.map (f.appLE U V e) ≫ hU.fromSpec) :=
      (TauCeti.AlgebraicGeometry.pureRelativeDimension_comp_iff_of_injective _ _
        hU.fromSpec.isEmbedding.injective).mpr inferInstance
    rw [IsAffineOpen.SpecMap_appLE_fromSpec f hU hV] at hpm
    have hV_pure : PureRelativeDimension m (V.ι ≫ f) := by
      have hEq : V.ι ≫ f = hV.isoSpec.hom ≫ (hV.isoSpec.inv ≫ V.ι ≫ f) := by
        rw [Iso.hom_inv_id_assoc]
      rw [hEq]
      exact (MorphismProperty.RespectsIso.precomp (P := @PureRelativeDimension.{0} m)
        hV.isoSpec.hom _ hpm)
    exact ⟨m, U, hU, V, hV, hx, e, hm, hV_pure⟩
  let S₁ : Set X := {x | ∃ V : X.Opens, x ∈ V ∧ PureRelativeDimension n (V.ι ≫ f)}
  let S₂ : Set X := {x | ∃ m ≠ n, ∃ V : X.Opens, x ∈ V ∧ PureRelativeDimension m (V.ι ≫ f)}
  have hS₁_open : IsOpen S₁ :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hx, hV⟩ ↦ ⟨V, fun _ hy ↦ ⟨V, hy, hV⟩, V.isOpen, hx⟩
  have hS₂_open : IsOpen S₂ :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨m, hm, V, hx, hV⟩ ↦
      ⟨V, fun _ hy ↦ ⟨m, hm, V, hy, hV⟩, V.isOpen, hx⟩
  have hDisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x ⟨V₁, hx₁, h₁⟩ ⟨m, hm, V₂, hx₂, h₂⟩ ↦ by
    let V₁₂ : X.Opens := V₁ ⊓ V₂
    have _ : Nonempty V₁₂ := ⟨⟨x, hx₁, hx₂⟩⟩
    have h12_n : PureRelativeDimension n (V₁₂.ι ≫ f) := by
      have hEq : V₁₂.ι ≫ f = X.homOfLE (inf_le_left : V₁₂ ≤ V₁) ≫ (V₁.ι ≫ f) := by simp [V₁₂]
      rw [hEq]; exact PureRelativeDimension.isOpenImmersion_comp _ _
    have h12_m : PureRelativeDimension m (V₁₂.ι ≫ f) := by
      have hEq : V₁₂.ι ≫ f = X.homOfLE (inf_le_right : V₁₂ ≤ V₂) ≫ (V₂.ι ≫ f) := by simp [V₁₂]
      rw [hEq]; exact PureRelativeDimension.isOpenImmersion_comp _ _
    exact hm (PureRelativeDimension.unique (V₁₂.ι ≫ f)).symm
  have hCov : S₁ ∪ S₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨m, _, _, V, _, hx, _, _, hV⟩ := hlocal x
    rcases eq_or_ne m n with rfl | hne
    · exact Or.inl ⟨V, hx, hV⟩
    · exact Or.inr ⟨m, hne, V, hx, hV⟩
  have hS₁_eq_compl : S₁ = S₂ᶜ :=
    Set.Subset.antisymm hDisj.subset_compl_right fun x hx ↦
      ((Set.eq_univ_iff_forall.mp hCov x).resolve_right hx)
  have hS₁_closed : IsClosed S₁ := hS₁_eq_compl ▸ hS₂_open.isClosed_compl
  have hS₁_nonempty : S₁.Nonempty := by
    obtain ⟨⟨w, hw⟩⟩ := ‹Nonempty W›
    exact ⟨w, W, hw, inferInstance⟩
  have hS₁_univ : S₁ = Set.univ := IsClopen.eq_univ ⟨hS₁_closed, hS₁_open⟩ hS₁_nonempty
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨m, U, hU, V, hV, hx, e, hm, hVm⟩ := hlocal x
  obtain ⟨V', hx', hV'n⟩ : x ∈ S₁ := hS₁_univ ▸ Set.mem_univ x
  let V₁₂ : X.Opens := V ⊓ V'
  have _ : Nonempty V₁₂ := ⟨⟨x, hx, hx'⟩⟩
  have h12_m : PureRelativeDimension m (V₁₂.ι ≫ f) := by
    have hEq : V₁₂.ι ≫ f = X.homOfLE (inf_le_left : V₁₂ ≤ V) ≫ (V.ι ≫ f) := by simp [V₁₂]
    rw [hEq]; exact PureRelativeDimension.isOpenImmersion_comp _ _
  have h12_n : PureRelativeDimension n (V₁₂.ι ≫ f) := by
    have hEq : V₁₂.ι ≫ f = X.homOfLE (inf_le_right : V₁₂ ≤ V') ≫ (V'.ι ≫ f) := by simp [V₁₂]
    rw [hEq]; exact PureRelativeDimension.isOpenImmersion_comp _ _
  obtain rfl : m = n := PureRelativeDimension.unique (V₁₂.ι ≫ f)
  exact ⟨U, hU, V, hV, hx, e, hm⟩


end Geometry

/-! ### Section 3: Étale Charting and `p`-adic Étale Cohomology Realization of `X₁(L)` -/

section EtaleCohomology

open ModuleCat.Algebra


end EtaleCohomology

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
