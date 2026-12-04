module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Ideal
public import PaperLib.RingTheory.FormalGroup.HeightTwoStabilizer

import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Basic
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Data.Fin.Sum
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Convergent Weierstrass Formal Group Evaluation and Height-Two Morava Stabilizer Bridge

This module bridges convergent evaluations of the formal group law of a Weierstrass curve over a
complete Hausdorff linearly topologized commutative ring with the topologically nilpotent point
functor of formal groups and the height-two Morava stabilizer algebra.

## Main Results

* `formalAddEval_comm_assoc_unit`: bundles commutativity, associativity, two-sided identity,
  two-sided inverse, and closure under `PowerSeries.HasEval` for `WeierstrassCurve.formalAddEval`.
* `formalSlopeEval_secant_compat`, `formalThirdRootEval_line_and_add_compat`, and
  `formalWEval_formalUEval_unit_compat`: secant-line, third-root, and `w`/`u` unit relations on
  convergent parameters.
* `formalInverseDenomEval_unit_of_mem_adicIdeal` and `formalInverseDenomEval_unit_on_maxIdeal`:
  adic-ideal and local-ring maximal-ideal unit criteria for `formalInverseDenomEval` and
  `formalUEval`, together with ideal congruence modulo `I` and `IsLocalRing.maximalIdeal O`.
* `topNilpotentPoint_val_add_eq_formalAddEval`, `topNilpotentPoint_val_neg_eq_formalInverseEval`,
  `formalGroupPointEquivIdealPointSubgroup`, and `formalGroupPoints_topnilpotent_addGroup`:
  exact evaluation identification and canonical `AddEquiv` between
  `WeierstrassCurve.FormalGroupPoint` and `(W.formalGroup).idealPointSubgroup`, plus filtration
  compatibility.
* `heightTwoStabilizer_sigmaNorm_mult`, `sigmaNormUnitsHom`, `heightTwoStabilizerRdetUnitsHom`,
  `heightTwoStabilizer_isUnit_of_mem_maximalIdeal`, and
  `heightTwoStabilizer_isUnit_of_formalInverseDenomEval_on_maxIdeal`: multiplicativity of
  `sigmaNorm`, reduced determinant `rdet`, and Cartier matrix determinant, unit-group
  homomorphisms, and the local-ring bridge from Weierstrass formal inverse denominators to units
  of the height-two Morava stabilizer algebra.
* Concrete witnesses over Witt vectors `W(𝔽_{p^2})`, the swap involution on `ℤ × ℤ`, and a
  Weierstrass curve over `ZMod 4` with maximal nilpotent adic ideal `(2)`.

All proofs depend only on standard Lean axioms.
-/

public section

namespace NumberTheory.FormalGroupHondaInterop

open FormalGroup

/-! ### Section 1: Convergent Weierstrass Evaluations, Chord-Tangent Laws, and Group Axioms -/

section ConvergentEval

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
  [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]

/-- The formal inverse is a left inverse for convergent formal group addition. -/
theorem formalAddEval_formalInverseEval_left (W : WeierstrassCurve O) {t : O}
    (ht : PowerSeries.HasEval t) :
    W.formalAddEval (W.formalInverseEval t) t = 0 := by
  rw [W.formalAddEval_comm (W.hasEval_formalInverseEval ht) ht]
  exact W.formalAddEval_formalInverseEval ht

/-- Convergent formal group addition satisfies commutativity, associativity, two-sided identity
at `0`, two-sided inversion via `formalInverseEval`, and preserves `PowerSeries.HasEval`. -/
theorem formalAddEval_comm_assoc_unit (W : WeierstrassCurve O) {t₁ t₂ t₃ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval t₁ t₂ = W.formalAddEval t₂ t₁ ∧
    W.formalAddEval (W.formalAddEval t₁ t₂) t₃ = W.formalAddEval t₁ (W.formalAddEval t₂ t₃) ∧
    W.formalAddEval 0 t₁ = t₁ ∧
    W.formalAddEval t₁ 0 = t₁ ∧
    W.formalAddEval t₁ (W.formalInverseEval t₁) = 0 ∧
    W.formalAddEval (W.formalInverseEval t₁) t₁ = 0 ∧
    PowerSeries.HasEval (W.formalAddEval t₁ t₂) :=
  ⟨W.formalAddEval_comm h₁ h₂,
    W.formalAddEval_assoc h₁ h₂ h₃,
    W.formalAddEval_zero_left h₁,
    W.formalAddEval_zero_right h₁,
    W.formalAddEval_formalInverseEval h₁,
    formalAddEval_formalInverseEval_left W h₁,
    W.hasEval_formalAddEval h₁ h₂⟩

/-- Evaluating the formal inverse series at `0` yields `0`. -/
theorem formalInverseEval_zero (W : WeierstrassCurve O) :
    W.formalInverseEval 0 = 0 := by
  have h0 : PowerSeries.HasEval (0 : O) := PowerSeries.HasEval.zero
  have h := W.formalAddEval_formalInverseEval h0
  rwa [W.formalAddEval_zero_left (W.hasEval_formalInverseEval h0)] at h

/-- Left cancellation for convergent Weierstrass formal group addition. -/
theorem formalAddEval_cancel_left (W : WeierstrassCurve O) {t₁ t₂ t₃ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval t₁ t₂ = W.formalAddEval t₁ t₃ ↔ t₂ = t₃ := by
  constructor
  · intro h
    have hi : PowerSeries.HasEval (W.formalInverseEval t₁) := W.hasEval_formalInverseEval h₁
    calc t₂ = W.formalAddEval 0 t₂ := (W.formalAddEval_zero_left h₂).symm
      _ = W.formalAddEval (W.formalAddEval (W.formalInverseEval t₁) t₁) t₂ := by
          rw [formalAddEval_formalInverseEval_left W h₁]
      _ = W.formalAddEval (W.formalInverseEval t₁) (W.formalAddEval t₁ t₂) :=
          W.formalAddEval_assoc hi h₁ h₂
      _ = W.formalAddEval (W.formalInverseEval t₁) (W.formalAddEval t₁ t₃) := by rw [h]
      _ = W.formalAddEval (W.formalAddEval (W.formalInverseEval t₁) t₁) t₃ :=
          (W.formalAddEval_assoc hi h₁ h₃).symm
      _ = W.formalAddEval 0 t₃ := by rw [formalAddEval_formalInverseEval_left W h₁]
      _ = t₃ := W.formalAddEval_zero_left h₃
  · rintro rfl
    rfl

/-- Right cancellation for convergent Weierstrass formal group addition. -/
theorem formalAddEval_cancel_right (W : WeierstrassCurve O) {t₁ t₂ t₃ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval t₁ t₃ = W.formalAddEval t₂ t₃ ↔ t₁ = t₂ := by
  rw [W.formalAddEval_comm h₁ h₃, W.formalAddEval_comm h₂ h₃]
  exact formalAddEval_cancel_left W h₃ h₁ h₂

/-- Uniqueness of the additive inverse for convergent Weierstrass formal group addition. -/
theorem formalAddEval_eq_zero_iff (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalAddEval t₁ t₂ = 0 ↔ t₂ = W.formalInverseEval t₁ := by
  rw [← W.formalAddEval_formalInverseEval h₁]
  exact formalAddEval_cancel_left W h₁ h₂ (W.hasEval_formalInverseEval h₁)

/-- `formalInverseEval` is an involution and hence injective on convergent parameters. -/
theorem formalInverseEval_injective_on_hasEval (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalInverseEval t₁ = W.formalInverseEval t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    have := congrArg W.formalInverseEval h
    rwa [W.formalInverseEval_formalInverseEval h₁, W.formalInverseEval_formalInverseEval h₂] at this
  · rintro rfl
    rfl

/-- `formalInverseEval` distributes over convergent `formalAddEval`. -/
theorem formalInverseEval_formalAddEval (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalInverseEval (W.formalAddEval t₁ t₂) =
      W.formalAddEval (W.formalInverseEval t₁) (W.formalInverseEval t₂) := by
  have hi₁ : PowerSeries.HasEval (W.formalInverseEval t₁) := W.hasEval_formalInverseEval h₁
  have hi₂ : PowerSeries.HasEval (W.formalInverseEval t₂) := W.hasEval_formalInverseEval h₂
  have h12 : PowerSeries.HasEval (W.formalAddEval t₁ t₂) := W.hasEval_formalAddEval h₁ h₂
  have hi12 :
      PowerSeries.HasEval (W.formalAddEval (W.formalInverseEval t₁) (W.formalInverseEval t₂)) :=
    W.hasEval_formalAddEval hi₁ hi₂
  symm
  rw [← formalAddEval_eq_zero_iff W h12 hi12]
  calc W.formalAddEval (W.formalAddEval t₁ t₂)
        (W.formalAddEval (W.formalInverseEval t₁) (W.formalInverseEval t₂))
      = W.formalAddEval t₁
          (W.formalAddEval t₂
            (W.formalAddEval (W.formalInverseEval t₁) (W.formalInverseEval t₂))) :=
        W.formalAddEval_assoc h₁ h₂ hi12
    _ = W.formalAddEval t₁
          (W.formalAddEval t₂
            (W.formalAddEval (W.formalInverseEval t₂) (W.formalInverseEval t₁))) := by
        rw [W.formalAddEval_comm hi₁ hi₂]
    _ = W.formalAddEval t₁
          (W.formalAddEval (W.formalAddEval t₂ (W.formalInverseEval t₂))
            (W.formalInverseEval t₁)) := by
        rw [← W.formalAddEval_assoc h₂ hi₂ hi₁]
    _ = W.formalAddEval t₁ (W.formalAddEval 0 (W.formalInverseEval t₁)) := by
        rw [W.formalAddEval_formalInverseEval h₂]
    _ = W.formalAddEval t₁ (W.formalInverseEval t₁) := by
        rw [W.formalAddEval_zero_left hi₁]
    _ = 0 := W.formalAddEval_formalInverseEval h₁

/-- Secant-line compatibility relating `formalSlopeEval`, `formalInterceptEval`, and
`formalWEval`. -/
theorem formalSlopeEval_secant_compat (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalSlopeEval t₁ t₂ * (t₂ - t₁) = W.formalWEval t₂ - W.formalWEval t₁ ∧
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₁ - W.formalSlopeEval t₁ t₂ * t₁ ∧
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₂ - W.formalSlopeEval t₁ t₂ * t₂ :=
  ⟨W.formalSlopeEval_mul_sub h₁ h₂,
    W.formalInterceptEval_eq h₁ h₂,
    W.formalInterceptEval_eq_inr h₁ h₂⟩

/-- Third-intersection collinearity and chord-tangent addition identity on convergent parameters. -/
theorem formalThirdRootEval_line_and_add_compat (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalWEval (W.formalThirdRootEval t₁ t₂) =
      W.formalSlopeEval t₁ t₂ * W.formalThirdRootEval t₁ t₂ + W.formalInterceptEval t₁ t₂ ∧
    W.formalAddEval t₁ t₂ = W.formalInverseEval (W.formalThirdRootEval t₁ t₂) ∧
    PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) :=
  ⟨W.formalWEval_formalThirdRootEval h₁ h₂,
    W.formalAddEval_eq h₁ h₂,
    W.hasEval_formalThirdRootEval h₁ h₂⟩

/-- Expressing the third collinear root as the formal inverse of the formal sum. -/
theorem formalThirdRootEval_eq_formalInverseEval_formalAddEval (W : WeierstrassCurve O)
    {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalThirdRootEval t₁ t₂ = W.formalInverseEval (W.formalAddEval t₁ t₂) := by
  rw [W.formalAddEval_eq h₁ h₂,
    W.formalInverseEval_formalInverseEval (W.hasEval_formalThirdRootEval h₁ h₂)]

/-- Symmetry of the third collinear intersection coordinate `formalThirdRootEval`. -/
theorem formalThirdRootEval_comm (W : WeierstrassCurve O) {t₁ t₂ : O}
    (h₁ : PowerSeries.HasEval t₁) (h₂ : PowerSeries.HasEval t₂) :
    W.formalThirdRootEval t₁ t₂ = W.formalThirdRootEval t₂ t₁ := by
  rw [formalThirdRootEval_eq_formalInverseEval_formalAddEval W h₁ h₂,
    formalThirdRootEval_eq_formalInverseEval_formalAddEval W h₂ h₁,
    W.formalAddEval_comm h₁ h₂]

/-- Combined compatibility for `formalWEval`, `formalUEval`, and `formalInverseEval` on a
convergent parameter `t`. -/
theorem formalWEval_formalUEval_unit_compat (W : WeierstrassCurve O) {t : O}
    (ht : PowerSeries.HasEval t) :
    W.formalWEval t = t ^ 3 * W.formalUEval t ∧
    IsUnit (W.formalUEval t) ∧
    W.formalInverseEval (W.formalInverseEval t) = t ∧
    W.formalInverseEval t * W.formalInverseDenomEval t = -t ∧
    W.formalWEval t = WeierstrassCurve.wEquationRHS W t (W.formalWEval t) :=
  ⟨W.formalWEval_eq_pow_mul_formalUEval ht,
    W.isUnit_formalUEval ht,
    W.formalInverseEval_formalInverseEval ht,
    W.formalInverseEval_mul_formalInverseDenomEval ht,
    W.formalWEval_wEquation ht⟩

/-- Adic filtration compatibility and first-order linearity of `formalAddEval`, `formalWEval`,
`formalUEval`, `formalInverseEval`, and `formalSlopeEval`. -/
theorem formalAddEval_adic_filtration_compat (W : WeierstrassCurve O) {I : Ideal O}
    (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    W.formalAddEval t₁ t₂ - (t₁ + t₂) ∈ I ^ (2 * k) ∧
    W.formalAddEval t₁ t₂ ∈ I ^ k ∧
    W.formalWEval t₁ ∈ I ^ k ∧
    W.formalUEval t₁ - 1 ∈ I ^ k ∧
    W.formalInverseEval t₁ ∈ I ^ k ∧
    W.formalSlopeEval t₁ t₂ ∈ I ^ k :=
  ⟨W.formalAddEval_sub_add_mem hI hk₁ hk₂,
    W.formalAddEval_mem hI hk₁ hk₂,
    W.formalWEval_mem h₁ hk₁,
    W.formalUEval_sub_one_mem hI h₁ hk₁,
    W.formalInverseEval_mem h₁ hk₁,
    W.formalSlopeEval_mem hI hk₁ hk₂⟩

/-- First-order congruence `formalInverseEval t ≡ -t (mod I^{2k})` in an adic filtration. -/
theorem formalInverseEval_add_self_mem (W : WeierstrassCurve O) {I : Ideal O}
    (hI : IsAdic I) {k : ℕ} {t : O} (ht : PowerSeries.HasEval t) (htk : t ∈ I ^ k) :
    W.formalInverseEval t + t ∈ I ^ (2 * k) := by
  have hi : W.formalInverseEval t ∈ I ^ k := W.formalInverseEval_mem ht htk
  have hsub := W.formalAddEval_sub_add_mem hI htk hi
  rw [W.formalAddEval_formalInverseEval ht, zero_sub] at hsub
  have hneg : -( -(t + W.formalInverseEval t) ) ∈ I ^ (2 * k) := neg_mem hsub
  simpa [add_comm] using hneg

end ConvergentEval

/-! ### Section 2: Adic-Ideal and Maximal-Ideal Unit Criteria -/

section AdicAndMaxIdealUnits

/-- Every element of an ideal defining an adic topology has `PowerSeries.HasEval`. -/
theorem formalWEval_hasEval_of_mem_adicIdeal {O : Type*} [CommRing O] [TopologicalSpace O]
    {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    PowerSeries.HasEval t := by
  rw [PowerSeries.hasEval_def]
  exact hI.isTopologicallyNilpotent_of_mem ht

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
  [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]

/-- Congruence `formalInverseDenomEval t ≡ 1 (mod I^k)` and `formalInverseDenomInvEval t ≡ 1`
modulo `I^k` for convergent `t ∈ I^k`. -/
theorem formalInverseDenomEval_sub_one_mem_pow (W : WeierstrassCurve O) {I : Ideal O}
    {k : ℕ} {t : O} (ht : PowerSeries.HasEval t) (htk : t ∈ I ^ k) :
    W.formalInverseDenomEval t - 1 ∈ I ^ k ∧
    W.formalInverseDenomInvEval t - 1 ∈ I ^ k := by
  have hw : W.formalWEval t ∈ I ^ k := W.formalWEval_mem ht htk
  have hd : W.formalInverseDenomEval t - 1 ∈ I ^ k := by
    rw [W.formalInverseDenomEval_eq ht]
    have h1 : -(W.a₁ * t + W.a₃ * W.formalWEval t) ∈ I ^ k :=
      neg_mem (Ideal.add_mem _ (Ideal.mul_mem_left _ _ htk) (Ideal.mul_mem_left _ _ hw))
    convert h1 using 1
    ring
  refine ⟨hd, ?_⟩
  have hmul : W.formalInverseDenomEval t * W.formalInverseDenomInvEval t = 1 :=
    W.formalInverseDenomEval_mul_inv ht
  have hEq : W.formalInverseDenomInvEval t - 1 =
      -(W.formalInverseDenomInvEval t * (W.formalInverseDenomEval t - 1)) := by
    linear_combination hmul
  rw [hEq]
  exact neg_mem (Ideal.mul_mem_left _ _ hd)

/-- General adic-ideal unit criterion: for any `t ∈ I` with `IsAdic I`, `t` is convergent and both
`formalInverseDenomEval t` and `formalUEval t` are units with explicit inverse and congruence
identities. -/
theorem formalInverseDenomEval_unit_of_mem_adicIdeal (W : WeierstrassCurve O) {I : Ideal O}
    (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    PowerSeries.HasEval t ∧
    IsUnit (W.formalInverseDenomEval t) ∧
    IsUnit (W.formalUEval t) ∧
    W.formalInverseDenomEval t * W.formalInverseDenomInvEval t = 1 ∧
    W.formalInverseDenomEval t = 1 - W.a₁ * t - W.a₃ * W.formalWEval t ∧
    W.formalInverseDenomEval t - 1 ∈ I := by
  have he : PowerSeries.HasEval t := formalWEval_hasEval_of_mem_adicIdeal hI ht
  have h1 : t ∈ I ^ 1 := by simpa using ht
  have hsub := (formalInverseDenomEval_sub_one_mem_pow W he h1).1
  rw [pow_one] at hsub
  exact ⟨he,
    W.isUnit_formalInverseDenomEval he,
    W.isUnit_formalUEval he,
    W.formalInverseDenomEval_mul_inv he,
    W.formalInverseDenomEval_eq he,
    hsub⟩

/-- Maximal-ideal unit criterion on a complete linearly topologized local ring whose topology is
`IsLocalRing.maximalIdeal O`-adic: for every `t ∈ IsLocalRing.maximalIdeal O`, `t` admits
power-series evaluation, `W.formalInverseDenomEval t` and `W.formalUEval t` are units, and
`W.formalInverseDenomEval t ≡ 1` modulo the maximal ideal. -/
theorem formalInverseDenomEval_unit_on_maxIdeal [IsLocalRing O] (W : WeierstrassCurve O)
    (hI : IsAdic (IsLocalRing.maximalIdeal O)) {t : O} (ht : t ∈ IsLocalRing.maximalIdeal O) :
    PowerSeries.HasEval t ∧
    IsUnit (W.formalInverseDenomEval t) ∧
    IsUnit (W.formalUEval t) ∧
    W.formalInverseDenomEval t * W.formalInverseDenomInvEval t = 1 ∧
    W.formalInverseDenomEval t - 1 ∈ IsLocalRing.maximalIdeal O := by
  obtain ⟨he, huD, huU, hmul, _, hsub⟩ :=
    formalInverseDenomEval_unit_of_mem_adicIdeal W hI ht
  exact ⟨he, huD, huU, hmul, hsub⟩

/-- On a local ring with maximal-ideal adic topology, `formalUEval t` is a unit congruent to `1`
modulo the maximal ideal and `formalWEval t` lies in the cube of the maximal ideal. -/
theorem formalUEval_unit_and_congruence_on_maxIdeal [IsLocalRing O] (W : WeierstrassCurve O)
    (hI : IsAdic (IsLocalRing.maximalIdeal O)) {t : O} (ht : t ∈ IsLocalRing.maximalIdeal O) :
    IsUnit (W.formalUEval t) ∧
    W.formalUEval t - 1 ∈ IsLocalRing.maximalIdeal O ∧
    W.formalWEval t ∈ IsLocalRing.maximalIdeal O ^ 3 := by
  have he : PowerSeries.HasEval t := formalWEval_hasEval_of_mem_adicIdeal hI ht
  have h1 : t ∈ IsLocalRing.maximalIdeal O ^ 1 := by simpa using ht
  have hu1 : W.formalUEval t - 1 ∈ IsLocalRing.maximalIdeal O := by
    simpa [pow_one] using W.formalUEval_sub_one_mem hI he h1
  have ht3 : t ^ 3 ∈ IsLocalRing.maximalIdeal O ^ 3 := Ideal.pow_mem_pow ht 3
  have hw3 : W.formalWEval t ∈ IsLocalRing.maximalIdeal O ^ 3 := by
    rw [W.formalWEval_eq_pow_mul_formalUEval he]
    exact Ideal.mul_mem_right _ _ ht3
  exact ⟨W.isUnit_formalUEval he, hu1, hw3⟩

end AdicAndMaxIdealUnits

/-! ### Section 3: Canonical `AddCommGroup` and `AddEquiv` Bridge on Adic-Ideal Points -/

section TopNilpotentBridge

private lemma finsupp_prod_sumElim_eq {O : Type*} [CommRing O] (x y : O) (d : Unit ⊕ Unit →₀ ℕ) :
    d.prod (fun s e ↦ Sum.elim (fun _ ↦ x) (fun _ ↦ y) s ^ e) =
      x ^ (d.equivMapDomain TauCeti.unitSumUnitEquivFinTwo 0) *
      y ^ (d.equivMapDomain TauCeti.unitSumUnitEquivFinTwo 1) := by
  have h0 : d.equivMapDomain TauCeti.unitSumUnitEquivFinTwo 0 = d (Sum.inl ()) := by
    rw [Finsupp.equivMapDomain_apply, TauCeti.unitSumUnitEquivFinTwo_symm_zero]
  have h1 : d.equivMapDomain TauCeti.unitSumUnitEquivFinTwo 1 = d (Sum.inr ()) := by
    rw [Finsupp.equivMapDomain_apply, TauCeti.unitSumUnitEquivFinTwo_symm_one]
  rw [h0, h1, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  simp [Fintype.prod_sum_type]

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
  [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]

/-- Addition on `(W.formalGroup).TopNilpotentPoint O` agrees with `W.formalAddEval` on underlying
values in `O`. -/
theorem topNilpotentPoint_val_add_eq_formalAddEval (W : WeierstrassCurve O)
    (x y : (W.formalGroup).TopNilpotentPoint O) :
    (x + y).val = W.formalAddEval x.val y.val := by
  have hsum₁ : HasSum
      (fun d : Fin 2 →₀ ℕ ↦
        MvPowerSeries.coeff d (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo W.formalAdd) •
          (x.val ^ d 0 * y.val ^ d 1))
      (x + y).val := by
    simpa [WeierstrassCurve.formalGroup_toPowerSeries] using
      FormalGroup.TopNilpotentPoint.hasSum_val_add W.formalGroup x y
  have hxy : MvPowerSeries.HasEval (Sum.elim (fun _ : Unit ↦ x.val) (fun _ : Unit ↦ y.val)) := by
    apply MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent
    rintro (⟨⟩ | ⟨⟩)
    · simpa [PowerSeries.hasEval_def] using x.hasEval
    · simpa [PowerSeries.hasEval_def] using y.hasEval
  have hsum₂ : HasSum
      (fun d : Unit ⊕ Unit →₀ ℕ ↦
        MvPowerSeries.coeff d W.formalAdd *
          d.prod (fun s e ↦ Sum.elim (fun _ : Unit ↦ x.val) (fun _ : Unit ↦ y.val) s ^ e))
      (W.formalAddEval x.val y.val) := by
    have h := MvPowerSeries.hasSum_eval₂ (φ := RingHom.id O) continuous_id hxy W.formalAdd
    rw [← W.formalAddEval_def] at h
    exact h
  let e : (Unit ⊕ Unit →₀ ℕ) ≃ (Fin 2 →₀ ℕ) :=
    Finsupp.equivCongrLeft TauCeti.unitSumUnitEquivFinTwo
  have hsum₁' : HasSum
      (fun d : Unit ⊕ Unit →₀ ℕ ↦
        MvPowerSeries.coeff (e d)
            (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo W.formalAdd) •
          (x.val ^ (e d) 0 * y.val ^ (e d) 1))
      (x + y).val :=
    (Equiv.hasSum_iff e).2 hsum₁
  have hfun :
      (fun d : Unit ⊕ Unit →₀ ℕ ↦
        MvPowerSeries.coeff (e d)
            (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo W.formalAdd) •
          (x.val ^ (e d) 0 * y.val ^ (e d) 1)) =
      (fun d : Unit ⊕ Unit →₀ ℕ ↦
        MvPowerSeries.coeff d W.formalAdd *
          d.prod (fun s e ↦ Sum.elim (fun _ : Unit ↦ x.val) (fun _ : Unit ↦ y.val) s ^ e)) := by
    funext d
    have hed : e d = d.equivMapDomain TauCeti.unitSumUnitEquivFinTwo :=
      Finsupp.equivCongrLeft_apply TauCeti.unitSumUnitEquivFinTwo d
    rw [hed, MvPowerSeries.coeff_equivMapDomain_rename, smul_eq_mul, finsupp_prod_sumElim_eq]
  rw [hfun] at hsum₁'
  exact hsum₁'.unique hsum₂

/-- Negation on `(W.formalGroup).TopNilpotentPoint O` agrees with `W.formalInverseEval` on
underlying values in `O`. -/
theorem topNilpotentPoint_val_neg_eq_formalInverseEval (W : WeierstrassCurve O)
    (x : (W.formalGroup).TopNilpotentPoint O) :
    (-x).val = W.formalInverseEval x.val := by
  have hsum₁ : HasSum
      (fun n : ℕ ↦ PowerSeries.coeff n W.formalInverse * x.val ^ n) (-x).val := by
    simpa [WeierstrassCurve.formalGroup_addInvX, smul_eq_mul] using
      FormalGroup.TopNilpotentPoint.hasSum_val_neg W.formalGroup x
  have hsum₂ : HasSum
      (fun n : ℕ ↦ PowerSeries.coeff n W.formalInverse * x.val ^ n)
      (W.formalInverseEval x.val) := by
    have h := PowerSeries.hasSum_eval₂ (φ := RingHom.id O) continuous_id x.hasEval W.formalInverse
    rw [← W.formalInverseEval_def] at h
    exact h
  exact hsum₁.unique hsum₂

/-- Subtraction on `(W.formalGroup).TopNilpotentPoint O` agrees with `formalAddEval` composed with
`formalInverseEval` on underlying values in `O`. -/
theorem topNilpotentPoint_val_sub_eq_formalAddEval (W : WeierstrassCurve O)
    (x y : (W.formalGroup).TopNilpotentPoint O) :
    (x - y).val = W.formalAddEval x.val (W.formalInverseEval y.val) := by
  rw [sub_eq_add_neg, topNilpotentPoint_val_add_eq_formalAddEval,
    topNilpotentPoint_val_neg_eq_formalInverseEval]

/-- Canonical additive group isomorphism between `WeierstrassCurve.FormalGroupPoint W I` and
`(W.formalGroup).idealPointSubgroup I` for any adic ideal `I` of `O`. -/
def formalGroupPointEquivIdealPointSubgroup (W : WeierstrassCurve O) (I : Ideal O)
    [Fact (IsAdic I)] :
    WeierstrassCurve.FormalGroupPoint W I ≃+ (W.formalGroup).idealPointSubgroup I where
  toFun P :=
    ⟨⟨(P : O), P.hasEval⟩,
      (FormalGroup.mem_idealPointSubgroup W.formalGroup I ⟨(P : O), P.hasEval⟩).2 P.property⟩
  invFun x :=
    ⟨x.val.val, (FormalGroup.mem_idealPointSubgroup W.formalGroup I x.val).1 x.property⟩
  left_inv P := by
    apply (WeierstrassCurve.FormalGroupPoint.coe_inj).1
    rfl
  right_inv x := by
    apply Subtype.ext
    apply FormalGroup.TopNilpotentPoint.ext
    rfl
  map_add' P Q := by
    apply Subtype.ext
    apply FormalGroup.TopNilpotentPoint.ext
    change ((P + Q : WeierstrassCurve.FormalGroupPoint W I) : O) =
      ((⟨(P : O), P.hasEval⟩ : (W.formalGroup).TopNilpotentPoint O) +
        ⟨(Q : O), Q.hasEval⟩).val
    rw [WeierstrassCurve.FormalGroupPoint.coe_add, topNilpotentPoint_val_add_eq_formalAddEval]

/-- Underlying value of `formalGroupPointEquivIdealPointSubgroup` in `O`. -/
@[simp]
theorem formalGroupPointEquivIdealPointSubgroup_apply_val (W : WeierstrassCurve O) (I : Ideal O)
    [Fact (IsAdic I)] (P : WeierstrassCurve.FormalGroupPoint W I) :
    ((formalGroupPointEquivIdealPointSubgroup W I P : (W.formalGroup).TopNilpotentPoint O).val) =
      (P : O) := by
  rfl

/-- Underlying value of the inverse of `formalGroupPointEquivIdealPointSubgroup` in `O`. -/
@[simp]
theorem formalGroupPointEquivIdealPointSubgroup_symm_apply_val (W : WeierstrassCurve O)
    (I : Ideal O) [Fact (IsAdic I)] (x : (W.formalGroup).idealPointSubgroup I) :
    (((formalGroupPointEquivIdealPointSubgroup W I).symm x :
      WeierstrassCurve.FormalGroupPoint W I) : O) = x.val.val := by
  rfl

/-- Canonical `AddCommGroup` equivalence and evaluation-law compatibility theorem on topologically
nilpotent and adic-ideal points of a Weierstrass curve `W`. -/
theorem formalGroupPoints_topnilpotent_addGroup (W : WeierstrassCurve O) (I : Ideal O)
    [Fact (IsAdic I)] :
    (∀ P : WeierstrassCurve.FormalGroupPoint W I,
      ((formalGroupPointEquivIdealPointSubgroup W I P :
        (W.formalGroup).TopNilpotentPoint O).val) = (P : O)) ∧
    (∀ P Q : WeierstrassCurve.FormalGroupPoint W I,
      ((P + Q : WeierstrassCurve.FormalGroupPoint W I) : O) = W.formalAddEval P Q ∧
      ((-P : WeierstrassCurve.FormalGroupPoint W I) : O) = W.formalInverseEval P) ∧
    (∀ x y : (W.formalGroup).TopNilpotentPoint O,
      (x + y).val = W.formalAddEval x.val y.val ∧
      (-x).val = W.formalInverseEval x.val ∧
      (0 : (W.formalGroup).TopNilpotentPoint O).val = 0) ∧
    Antitone (WeierstrassCurve.FormalGroupPoint.filtration W I) := by
  refine ⟨fun P ↦ formalGroupPointEquivIdealPointSubgroup_apply_val W I P,
    fun P Q ↦ ⟨P.coe_add Q, P.coe_neg⟩,
    fun x y ↦ ⟨topNilpotentPoint_val_add_eq_formalAddEval W x y,
      topNilpotentPoint_val_neg_eq_formalInverseEval W x,
      FormalGroup.TopNilpotentPoint.val_zero W.formalGroup⟩,
    WeierstrassCurve.FormalGroupPoint.filtration_antitone⟩

/-- Specialization of `formalGroupPointEquivIdealPointSubgroup` to the maximal ideal of a local
ring with maximal-ideal adic topology. -/
def formalGroupPointMaxIdealEquiv [IsLocalRing O] (W : WeierstrassCurve O)
    [Fact (IsAdic (IsLocalRing.maximalIdeal O))] :
    WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal O) ≃+
      (W.formalGroup).idealPointSubgroup (IsLocalRing.maximalIdeal O) :=
  formalGroupPointEquivIdealPointSubgroup W (IsLocalRing.maximalIdeal O)

/-- Underlying value of `formalGroupPointMaxIdealEquiv` in `O`. -/
@[simp]
theorem formalGroupPointMaxIdealEquiv_apply_val [IsLocalRing O] (W : WeierstrassCurve O)
    [Fact (IsAdic (IsLocalRing.maximalIdeal O))]
    (P : WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal O)) :
    ((formalGroupPointMaxIdealEquiv W P : (W.formalGroup).TopNilpotentPoint O).val) = (P : O) := by
  rfl

/-- Underlying value of `(formalGroupPointMaxIdealEquiv W).symm` in `O`. -/
@[simp]
theorem formalGroupPointMaxIdealEquiv_symm_apply_val [IsLocalRing O] (W : WeierstrassCurve O)
    [Fact (IsAdic (IsLocalRing.maximalIdeal O))]
    (x : (W.formalGroup).idealPointSubgroup (IsLocalRing.maximalIdeal O)) :
    (((formalGroupPointMaxIdealEquiv W).symm x :
      WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal O)) : O) = x.val.val := by
  rfl

/-- Filtration compatibility on `WeierstrassCurve.FormalGroupPoint W I`: closure under addition and
negation, first-order linearization modulo `I^{2k}`, and downward monotonicity. -/
theorem formalGroupPoint_filtration_compat (W : WeierstrassCurve O) (I : Ideal O)
    [hI : Fact (IsAdic I)] {k : ℕ} {P Q : WeierstrassCurve.FormalGroupPoint W I}
    (hP : P ∈ WeierstrassCurve.FormalGroupPoint.filtration W I k)
    (hQ : Q ∈ WeierstrassCurve.FormalGroupPoint.filtration W I k) :
    P + Q ∈ WeierstrassCurve.FormalGroupPoint.filtration W I k ∧
    -P ∈ WeierstrassCurve.FormalGroupPoint.filtration W I k ∧
    ((P + Q : WeierstrassCurve.FormalGroupPoint W I) : O) - ((P : O) + (Q : O)) ∈ I ^ (2 * k) ∧
    WeierstrassCurve.FormalGroupPoint.filtration W I (k + 1) ≤
      WeierstrassCurve.FormalGroupPoint.filtration W I k := by
  have hP' : (P : O) ∈ I ^ k := WeierstrassCurve.FormalGroupPoint.mem_filtration.1 hP
  have hQ' : (Q : O) ∈ I ^ k := WeierstrassCurve.FormalGroupPoint.mem_filtration.1 hQ
  refine ⟨AddSubgroup.add_mem _ hP hQ, AddSubgroup.neg_mem _ hP, ?_,
    WeierstrassCurve.FormalGroupPoint.filtration_antitone (Nat.le_succ k)⟩
  rw [WeierstrassCurve.FormalGroupPoint.coe_add]
  exact W.formalAddEval_sub_add_mem hI.out hP' hQ'

/-- Characterization of the filtration image inside `(W.formalGroup).idealPointSubgroup I` under
the canonical equivalence `formalGroupPointEquivIdealPointSubgroup`. -/
theorem formalGroupPoint_mem_map_filtration_iff (W : WeierstrassCurve O) (I : Ideal O)
    [Fact (IsAdic I)] (k : ℕ) (x : (W.formalGroup).idealPointSubgroup I) :
    x ∈ (WeierstrassCurve.FormalGroupPoint.filtration W I k).map
        (formalGroupPointEquivIdealPointSubgroup W I).toAddMonoidHom ↔
      x.val.val ∈ I ^ k := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact WeierstrassCurve.FormalGroupPoint.mem_filtration.1 hP
  · intro hx
    refine ⟨(formalGroupPointEquivIdealPointSubgroup W I).symm x, ?_,
      (formalGroupPointEquivIdealPointSubgroup W I).apply_symm_apply x⟩
    exact WeierstrassCurve.FormalGroupPoint.mem_filtration.2 hx

end TopNilpotentBridge

/-! ### Section 4: Height-Two Morava Stabilizer Algebra and Local-Ring Bridge -/

section HeightTwoStabilizerBridge

/-- Multiplicativity package for `sigmaNorm`, `sigmaNormHom`, reduced determinant `rdet`, and
Cartier matrix determinant on a height-two Morava base `(R, σ, π)`. -/
theorem heightTwoStabilizer_sigmaNorm_mult {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] (r s : R) (x y : HeightTwoStabilizerAlg σ π) :
    sigmaNorm σ (r * s) = sigmaNorm σ r * sigmaNorm σ s ∧
    sigmaNormHom σ (r * s) = sigmaNormHom σ r * sigmaNormHom σ s ∧
    (HeightTwoStabilizerAlg.ofScalar σ π r).rdet = sigmaNorm σ r ∧
    (x * y).rdet = x.rdet * y.rdet ∧
    (x * y).cartierMatrix.det = x.cartierMatrix.det * y.cartierMatrix.det := by
  refine ⟨sigmaNorm_mul σ r s, map_mul (sigmaNormHom σ) r s,
    HeightTwoStabilizerAlg.rdet_ofScalar r, HeightTwoStabilizerAlg.rdet_mul x y, ?_⟩
  rw [HeightTwoStabilizerAlg.det_cartierMatrix, HeightTwoStabilizerAlg.det_cartierMatrix,
    HeightTwoStabilizerAlg.det_cartierMatrix, HeightTwoStabilizerAlg.rdet_mul]

/-- The `σ`-norm homomorphism on the unit group `Rˣ →* Rˣ`. -/
def sigmaNormUnitsHom {R : Type*} [CommRing R] (σ : R →+* R) : Rˣ →* Rˣ :=
  Units.map (sigmaNormHom σ).toMonoidHom

/-- Unfolded definition of `sigmaNormUnitsHom`. -/
theorem sigmaNormUnitsHom_def {R : Type*} [CommRing R] (σ : R →+* R) :
    sigmaNormUnitsHom σ = Units.map (sigmaNormHom σ).toMonoidHom := by
  rfl

/-- Underlying value of `sigmaNormUnitsHom σ u` in `R`. -/
@[simp]
theorem sigmaNormUnitsHom_val {R : Type*} [CommRing R] (σ : R →+* R) (u : Rˣ) :
    ((sigmaNormUnitsHom σ u : Rˣ) : R) = sigmaNorm σ u := by
  rw [sigmaNormUnitsHom_def, Units.coe_map]
  exact sigmaNormHom_apply σ (u : R)

/-- The reduced determinant homomorphism on units of the height-two Morava stabilizer algebra. -/
def heightTwoStabilizerRdetUnitsHom {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] :
    (HeightTwoStabilizerAlg σ π)ˣ →* Rˣ :=
  Units.map (HeightTwoStabilizerAlg.rdetHom σ π).toMonoidHom

/-- Unfolded definition of `heightTwoStabilizerRdetUnitsHom`. -/
theorem heightTwoStabilizerRdetUnitsHom_def {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] :
    heightTwoStabilizerRdetUnitsHom σ π =
      Units.map (HeightTwoStabilizerAlg.rdetHom σ π).toMonoidHom := by
  rfl

/-- Underlying value of `heightTwoStabilizerRdetUnitsHom σ π g` in `R`. -/
@[simp]
theorem heightTwoStabilizerRdetUnitsHom_val {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] (g : (HeightTwoStabilizerAlg σ π)ˣ) :
    ((heightTwoStabilizerRdetUnitsHom σ π g : Rˣ) : R) = (g : HeightTwoStabilizerAlg σ π).rdet := by
  rw [heightTwoStabilizerRdetUnitsHom_def, Units.coe_map]
  exact HeightTwoStabilizerAlg.rdetHom_apply (g : HeightTwoStabilizerAlg σ π)

/-- Compatibility between `inlUnit`, `heightTwoStabilizerRdetUnitsHom`, and `sigmaNormUnitsHom`. -/
theorem heightTwoStabilizerRdetUnitsHom_inlUnit {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] (u : Rˣ) :
    heightTwoStabilizerRdetUnitsHom σ π (HeightTwoStabilizerAlg.inlUnit σ π u) =
      sigmaNormUnitsHom σ u := by
  ext
  rw [heightTwoStabilizerRdetUnitsHom_val, HeightTwoStabilizerAlg.val_inlUnit_apply,
    HeightTwoStabilizerAlg.rdet_ofScalar, sigmaNormUnitsHom_val]

/-- The reduced determinant unit homomorphism recovers `u` from `unitOfRdetUnit x hu`. -/
theorem heightTwoStabilizerRdetUnitsHom_unitOfRdetUnit {R : Type*} [CommRing R] (σ : R →+* R)
    (π : R) [IsHeightTwoMoravaBase σ π] (x : HeightTwoStabilizerAlg σ π) {u : Rˣ}
    (hu : (u : R) = x.rdet) :
    heightTwoStabilizerRdetUnitsHom σ π (HeightTwoStabilizerAlg.unitOfRdetUnit x hu) = u := by
  ext
  rw [heightTwoStabilizerRdetUnitsHom_val, HeightTwoStabilizerAlg.val_unitOfRdetUnit, hu]

/-- Conjugation, coordinate involution, and Cartier matrix determinant compatibility on a height-two
Morava stabilizer algebra. -/
theorem heightTwoStabilizer_conj_cartier_compat {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] (x y : HeightTwoStabilizerAlg σ π) :
    x.conj.rdet = x.rdet ∧
    x.coordInvolution.rdet = x.rdet ∧
    x.cartierMatrix.det = x.rdet ∧
    (x * y).cartierMatrix = y.cartierMatrix * x.cartierMatrix ∧
    (HeightTwoStabilizerAlg.ofScalar σ π x.rdet).cartierMatrix.det = sigmaNorm σ x.rdet := by
  refine ⟨HeightTwoStabilizerAlg.rdet_conj x, ?_,
    HeightTwoStabilizerAlg.det_cartierMatrix x,
    HeightTwoStabilizerAlg.cartierMatrix_mul x y, ?_⟩
  · rw [HeightTwoStabilizerAlg.rdet_def, HeightTwoStabilizerAlg.rdet_def,
      HeightTwoStabilizerAlg.coordInvolution_a0, HeightTwoStabilizerAlg.coordInvolution_a1,
      sigma_sigma π, sigma_sigma π]
    ring
  · rw [HeightTwoStabilizerAlg.det_cartierMatrix, HeightTwoStabilizerAlg.rdet_ofScalar]

/-- Every Hilbert-90 quotient `σ(u) · u⁻¹` lies in the kernel of `sigmaNormUnitsHom σ` and induces
a scalar stabilizer unit of reduced determinant `1`. -/
theorem sigmaNorm_hilbert90Quotient_unit {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [h : IsHeightTwoMoravaBase σ π] (u : Rˣ) :
    sigmaNormUnitsHom σ (hilbert90Quotient σ u) = 1 ∧
    heightTwoStabilizerRdetUnitsHom σ π
      (HeightTwoStabilizerAlg.inlUnit σ π (hilbert90Quotient σ u)) = 1 ∧
    (HeightTwoStabilizerAlg.ofScalar σ π (hilbert90Quotient σ u : R)).cartierMatrix.det = 1 := by
  have h1 : sigmaNormUnitsHom σ (hilbert90Quotient σ u) = 1 := by
    ext
    rw [sigmaNormUnitsHom_val, Units.val_one]
    exact sigmaNorm_hilbert90Quotient h.involutive u
  refine ⟨h1, ?_, ?_⟩
  · rw [heightTwoStabilizerRdetUnitsHom_inlUnit, h1]
  · rw [HeightTwoStabilizerAlg.det_cartierMatrix, HeightTwoStabilizerAlg.rdet_ofScalar]
    exact sigmaNorm_hilbert90Quotient h.involutive u

/-- Cartier matrix determinant of a scalar element equals `sigmaNorm σ r`. -/
theorem cartierMatrix_ofScalar_det {R : Type*} [CommRing R] (σ : R →+* R) (π : R)
    [IsHeightTwoMoravaBase σ π] (r : R) :
    (HeightTwoStabilizerAlg.ofScalar σ π r).cartierMatrix.det = sigmaNorm σ r := by
  rw [HeightTwoStabilizerAlg.det_cartierMatrix, HeightTwoStabilizerAlg.rdet_ofScalar]

/-- Local-ring unit criterion: if `π` lies in the maximal ideal of a local height-two Morava base
`(R, σ, π)` and `x.a0` is a unit, then `x`, its reduced determinant, and its Cartier matrix
determinant are all units. -/
theorem heightTwoStabilizer_isUnit_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (σ : R →+* R) (π : R) [IsHeightTwoMoravaBase σ π]
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (x : HeightTwoStabilizerAlg σ π) (ha0 : IsUnit x.a0) :
    IsUnit x ∧ IsUnit x.rdet ∧ IsUnit x.cartierMatrix.det := by
  have hπJ : π ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hπ
  have hx : IsUnit x := HeightTwoStabilizerAlg.isUnit_of_isUnit_a0_of_mem_jacobson ha0 hπJ
  have hr : IsUnit x.rdet := (HeightTwoStabilizerAlg.isUnit_iff_isUnit_rdet x).1 hx
  refine ⟨hx, hr, ?_⟩
  rwa [HeightTwoStabilizerAlg.det_cartierMatrix]

/-- Cross-stack Weierstrass–Morava stabilizer bridge: over a complete linearly topologized local
height-two Morava base `(O, σ, π)` whose topology is maximal-ideal adic with `π ∈ m_O`, evaluating
`W.formalInverseDenomEval` at any `t ∈ m_O` produces a unit of `HeightTwoStabilizerAlg σ π` for
every coefficient `a1 : O` of `S`. -/
theorem heightTwoStabilizer_isUnit_of_formalInverseDenomEval_on_maxIdeal
    {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
    [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] [IsLocalRing O]
    (hI : IsAdic (IsLocalRing.maximalIdeal O)) (σ : O →+* O) (π : O)
    [IsHeightTwoMoravaBase σ π] (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (W : WeierstrassCurve O) {t : O} (ht : t ∈ IsLocalRing.maximalIdeal O) (a1 : O) :
    let x : HeightTwoStabilizerAlg σ π :=
      HeightTwoStabilizerAlg.ofScalar σ π (W.formalInverseDenomEval t) +
        HeightTwoStabilizerAlg.ofScalar σ π a1 * HeightTwoStabilizerAlg.genS σ π
    IsUnit x ∧ IsUnit x.rdet ∧ IsUnit x.cartierMatrix.det ∧
      x.a0 - 1 ∈ IsLocalRing.maximalIdeal O := by
  intro x
  obtain ⟨_, huD, _, _, hsub⟩ := formalInverseDenomEval_unit_on_maxIdeal W hI ht
  have ha0_eq : x.a0 = W.formalInverseDenomEval t := by
    change (HeightTwoStabilizerAlg.ofScalar σ π (W.formalInverseDenomEval t) +
      HeightTwoStabilizerAlg.ofScalar σ π a1 * HeightTwoStabilizerAlg.genS σ π).a0 =
      W.formalInverseDenomEval t
    simp [HeightTwoStabilizerAlg.ofScalar_a0, HeightTwoStabilizerAlg.ofScalar_a1,
      HeightTwoStabilizerAlg.genS_a0]
  have ha0 : IsUnit x.a0 := by rwa [ha0_eq]
  obtain ⟨hx, hr, hd⟩ := heightTwoStabilizer_isUnit_of_mem_maximalIdeal σ π hπ x ha0
  exact ⟨hx, hr, hd, by rwa [ha0_eq]⟩

/-- Cross-stack bridge for `formalUEval`: for any `t ∈ m_O` over a local maximal-ideal adic
height-two Morava base `(O, σ, π)` with `π ∈ m_O`, `ofScalar (W.formalUEval t) + ofScalar a1 * S`
is a unit in `HeightTwoStabilizerAlg σ π`. -/
theorem heightTwoStabilizer_isUnit_of_formalUEval_on_maxIdeal
    {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
    [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] [IsLocalRing O]
    (hI : IsAdic (IsLocalRing.maximalIdeal O)) (σ : O →+* O) (π : O)
    [IsHeightTwoMoravaBase σ π] (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (W : WeierstrassCurve O) {t : O} (ht : t ∈ IsLocalRing.maximalIdeal O) (a1 : O) :
    let x : HeightTwoStabilizerAlg σ π :=
      HeightTwoStabilizerAlg.ofScalar σ π (W.formalUEval t) +
        HeightTwoStabilizerAlg.ofScalar σ π a1 * HeightTwoStabilizerAlg.genS σ π
    IsUnit x ∧ IsUnit x.rdet ∧ IsUnit x.cartierMatrix.det ∧
      x.a0 - 1 ∈ IsLocalRing.maximalIdeal O := by
  intro x
  obtain ⟨huU, hsub, _⟩ := formalUEval_unit_and_congruence_on_maxIdeal W hI ht
  have ha0_eq : x.a0 = W.formalUEval t := by
    change (HeightTwoStabilizerAlg.ofScalar σ π (W.formalUEval t) +
      HeightTwoStabilizerAlg.ofScalar σ π a1 * HeightTwoStabilizerAlg.genS σ π).a0 =
      W.formalUEval t
    simp [HeightTwoStabilizerAlg.ofScalar_a0, HeightTwoStabilizerAlg.ofScalar_a1,
      HeightTwoStabilizerAlg.genS_a0]
  have ha0 : IsUnit x.a0 := by rwa [ha0_eq]
  obtain ⟨hx, hr, hd⟩ := heightTwoStabilizer_isUnit_of_mem_maximalIdeal σ π hπ x ha0
  exact ⟨hx, hr, hd, by rwa [ha0_eq]⟩

/-- Point-level cross-stack bridge: every point `P` of `WeierstrassCurve.FormalGroupPoint W m_O`
yields both a topologically nilpotent point in `(W.formalGroup).idealPointSubgroup m_O` and a
stabilizer unit attached to its formal inverse denominator. -/
theorem formalGroupPoint_moravaStabilizer_unit_compat
    {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O]
    [CompleteSpace O] [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] [IsLocalRing O]
    [hI : Fact (IsAdic (IsLocalRing.maximalIdeal O))] (σ : O →+* O) (π : O)
    [IsHeightTwoMoravaBase σ π] (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (W : WeierstrassCurve O)
    (P : WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal O)) (a1 : O) :
    ((formalGroupPointMaxIdealEquiv W P : (W.formalGroup).TopNilpotentPoint O).val) = (P : O) ∧
    IsUnit (HeightTwoStabilizerAlg.ofScalar σ π (W.formalInverseDenomEval P) +
      HeightTwoStabilizerAlg.ofScalar σ π a1 * HeightTwoStabilizerAlg.genS σ π) ∧
    IsUnit (W.formalInverseDenomEval P) := by
  obtain ⟨hx, _, _, _⟩ :=
    heightTwoStabilizer_isUnit_of_formalInverseDenomEval_on_maxIdeal hI.out σ π hπ W P.property a1
  exact ⟨rfl, hx, W.isUnit_formalInverseDenomEval P.hasEval⟩

end HeightTwoStabilizerBridge

/-! ### Section 5: Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- Non-vacuity witness on Witt vectors `W(𝔽_{p^2})` for every prime `p`: Frobenius and `p` form
a height-two Morava base on which `sigmaNorm`, `rdet`, and `cartierMatrix.det` multiply. -/
theorem moravaBase_wittVectorGaloisFieldTwo_witness (p : ℕ) [Fact p.Prime]
    (r s : WittVector p (GaloisField p 2))
    (x y : HeightTwoStabilizerAlg
      (WittVector.frobenius : WittVector p (GaloisField p 2) →+* WittVector p (GaloisField p 2))
      (p : WittVector p (GaloisField p 2))) :
    IsHeightTwoMoravaBase
      (WittVector.frobenius : WittVector p (GaloisField p 2) →+* WittVector p (GaloisField p 2))
      (p : WittVector p (GaloisField p 2)) ∧
    sigmaNorm (WittVector.frobenius :
        WittVector p (GaloisField p 2) →+* WittVector p (GaloisField p 2)) (r * s) =
      sigmaNorm WittVector.frobenius r * sigmaNorm WittVector.frobenius s ∧
    (x * y).rdet = x.rdet * y.rdet ∧
    (x * y).cartierMatrix.det = x.cartierMatrix.det * y.cartierMatrix.det := by
  have hbase := wittVectorGaloisFieldTwo_isHeightTwoMoravaBase p
  obtain ⟨hsn, _, _, hrdet, hdet⟩ :=
    heightTwoStabilizer_sigmaNorm_mult
      (WittVector.frobenius : WittVector p (GaloisField p 2) →+* WittVector p (GaloisField p 2))
      (p : WittVector p (GaloisField p 2)) r s x y
  exact ⟨hbase, hsn, hrdet, hdet⟩

/-- Explicit non-scalar calculation and unit/non-unit separation witness over
`(ℤ × ℤ, swap, (2, 2))`. -/
theorem heightTwoStabilizer_intProdSwap_witness :
    let _ : IsHeightTwoMoravaBase intProdSwapRingHom (2, 2) :=
      (intProdSwap_isHeightTwoMoravaBase 2).1
    let x : HeightTwoStabilizerAlg intProdSwapRingHom (2, 2) := ⟨(1, 2), (3, 5)⟩
    let u : HeightTwoStabilizerAlg intProdSwapRingHom (2, 2) := ⟨(1, -1), (0, 0)⟩
    x.rdet = (-28, -28) ∧
    x.cartierMatrix.det = (-28, -28) ∧
    ¬ IsUnit x ∧
    IsUnit u ∧
    (x * x).rdet = x.rdet * x.rdet ∧
    (x * x).cartierMatrix.det = x.cartierMatrix.det * x.cartierMatrix.det := by
  intro _ x u
  have hx_rdet : x.rdet = (-28, -28) := by
    rw [HeightTwoStabilizerAlg.rdet_def]
    decide
  have hx_det : x.cartierMatrix.det = (-28, -28) := by
    rw [HeightTwoStabilizerAlg.det_cartierMatrix, hx_rdet]
  have hnot_u : ¬ IsUnit x := by
    rw [HeightTwoStabilizerAlg.isUnit_iff_isUnit_rdet, hx_rdet]
    intro h
    rcases h with ⟨v, hv⟩
    have h1 : (v.val.1 : ℤ) * (v.inv.1 : ℤ) = 1 := congrArg Prod.fst v.val_inv
    have hv1 : v.val.1 = -28 := congrArg Prod.fst hv
    rw [hv1] at h1
    omega
  have hu : IsUnit u := by
    rw [HeightTwoStabilizerAlg.isUnit_iff_isUnit_rdet]
    have hur : u.rdet = (-1, -1) := by
      rw [HeightTwoStabilizerAlg.rdet_def]
      decide
    rw [hur]
    refine ⟨⟨(-1, -1), (-1, -1), by decide, by decide⟩, rfl⟩
  obtain ⟨_, _, _, hrdet, hdet⟩ :=
    heightTwoStabilizer_sigmaNorm_mult intProdSwapRingHom (2, 2) (1, 2) (3, 5) x x
  exact ⟨hx_rdet, hx_det, hnot_u, hu, hrdet, hdet⟩

private lemma zmod4_isUnit_three : IsUnit (3 : ZMod 4) :=
  ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

private lemma zmod4_isLocalRing : IsLocalRing (ZMod 4) := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a ↦ ?_)
  fin_cases a
  · right; exact isUnit_one
  · left; exact isUnit_one
  · right
    change IsUnit (1 - (2 : ZMod 4))
    have h : (1 - (2 : ZMod 4)) = 3 := by decide
    rw [h]
    exact zmod4_isUnit_three
  · left
    exact zmod4_isUnit_three

private lemma zmod4_not_isUnit_two : ¬ IsUnit (2 : ZMod 4) := by
  rintro ⟨u, hu⟩
  have h0 : (2 : ZMod 4) * 2 = 0 := by decide
  have h2 : (2 : ZMod 4) = 0 := by
    calc (2 : ZMod 4) = (2 : ZMod 4) * ((u : ZMod 4) * (u⁻¹ : ZMod 4)) := by simp
      _ = ((2 : ZMod 4) * 2) * (u⁻¹ : ZMod 4) := by rw [hu]; ring
      _ = 0 := by rw [h0, zero_mul]
  revert h2
  decide

private lemma zmod4_maximalIdeal_eq :
    let _ := zmod4_isLocalRing
    IsLocalRing.maximalIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  let _ := zmod4_isLocalRing
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  ext x
  rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_span_singleton]
  fin_cases x
  · constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; exact not_isUnit_zero
  · constructor
    · intro h; exfalso; exact h isUnit_one
    · rintro ⟨c, hc⟩
      exfalso
      have hc' : (1 : ZMod 4) = 2 * c := hc
      fin_cases c <;> exact absurd hc' (by decide)
  · constructor
    · intro _; exact ⟨1, rfl⟩
    · intro _; exact zmod4_not_isUnit_two
  · constructor
    · intro h; exfalso; exact h zmod4_isUnit_three
    · rintro ⟨c, hc⟩
      exfalso
      have hc' : (3 : ZMod 4) = 2 * c := hc
      fin_cases c <;> exact absurd hc' (by decide)

private lemma zmod4_isAdic_span_two :
    let _ : UniformSpace (ZMod 4) := ⊥
    IsAdic (Ideal.span {(2 : ZMod 4)}) := by
  let _ : UniformSpace (ZMod 4) := ⊥
  have : DiscreteUniformity (ZMod 4) := ⟨rfl⟩
  have : DiscreteTopology (ZMod 4) := DiscreteUniformity.instDiscreteTopology (ZMod 4)
  have : IsTopologicalRing (ZMod 4) := ⟨⟩
  rw [isAdic_iff]
  refine ⟨fun _ ↦ isOpen_discrete _, fun s hs ↦ ⟨2, ?_⟩⟩
  have hpow : (Ideal.span {(2 : ZMod 4)}) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow]
    have h22 : (2 : ZMod 4) ^ 2 = 0 := by decide
    rw [h22, Ideal.span_singleton_eq_bot]
  rw [hpow]
  intro x hx
  have hx0 : x = 0 := Ideal.mem_bot.1 hx
  rw [hx0]
  exact mem_of_mem_nhds hs

/-- Concrete non-vacuity witness on the Weierstrass curve `y² + xy + y = x³` over `ZMod 4`
equipped with the discrete (`(2)`-adic) uniformity: the nonzero maximal-ideal point `t = 2` is
convergent, has `formalInverseDenomEval 2 = 3` (a unit congruent to `1` modulo `(2)`), satisfies
`formalAddEval 2 2 = 0`, and defines a nonzero `2`-torsion point in `FormalGroupPoint` and in
`idealPointSubgroup`. -/
theorem formalGroupPoint_zmod4_witness :
    let _ : UniformSpace (ZMod 4) := ⊥
    let W : WeierstrassCurve (ZMod 4) := ⟨1, 0, 1, 0, 0⟩
    ∃ (_ : IsLocalRing (ZMod 4)) (_ : Fact (IsAdic (IsLocalRing.maximalIdeal (ZMod 4))))
      (P : WeierstrassCurve.FormalGroupPoint W (IsLocalRing.maximalIdeal (ZMod 4))),
      (P : ZMod 4) = 2 ∧
      P ≠ 0 ∧
      W.formalWEval 2 = 0 ∧
      W.formalInverseDenomEval 2 = 3 ∧
      IsUnit (W.formalInverseDenomEval 2) ∧
      W.formalAddEval 2 2 = 0 ∧
      P + P = 0 ∧
      formalGroupPointMaxIdealEquiv W P ≠ 0 := by
  let _ : UniformSpace (ZMod 4) := ⊥
  have : DiscreteUniformity (ZMod 4) := ⟨rfl⟩
  have : DiscreteTopology (ZMod 4) := DiscreteUniformity.instDiscreteTopology (ZMod 4)
  have : IsUniformAddGroup (ZMod 4) :=
    ⟨DiscreteUniformity.uniformContinuous (ZMod 4 × ZMod 4) _⟩
  have : CompleteSpace (ZMod 4) := DiscreteUniformity.instCompleteSpace
  have : T2Space (ZMod 4) := inferInstance
  have : IsTopologicalRing (ZMod 4) := ⟨⟩
  have : IsLinearTopology (ZMod 4) (ZMod 4) := inferInstance
  have hLoc : IsLocalRing (ZMod 4) := zmod4_isLocalRing
  let W : WeierstrassCurve (ZMod 4) := ⟨1, 0, 1, 0, 0⟩
  let I : Ideal (ZMod 4) := IsLocalRing.maximalIdeal (ZMod 4)
  have hI_eq : I = Ideal.span {(2 : ZMod 4)} := zmod4_maximalIdeal_eq
  have hAdic : IsAdic I := by
    rw [hI_eq]
    exact zmod4_isAdic_span_two
  have hFact : Fact (IsAdic I) := ⟨hAdic⟩
  have h2I : (2 : ZMod 4) ∈ I := by
    rw [hI_eq]
    exact Ideal.subset_span rfl
  let P : WeierstrassCurve.FormalGroupPoint W I := ⟨2, h2I⟩
  have hPne : P ≠ 0 := by
    intro h
    have hval : (P : ZMod 4) = 0 := by
      rw [h, WeierstrassCurve.FormalGroupPoint.coe_zero]
    change (2 : ZMod 4) = 0 at hval
    revert hval
    decide
  obtain ⟨he, huD, _, _, hD_eq, _⟩ :=
    formalInverseDenomEval_unit_of_mem_adicIdeal W hAdic h2I
  have hw2 : W.formalWEval 2 = 0 := by
    rw [W.formalWEval_eq_pow_mul_formalUEval he]
    have h8 : (2 : ZMod 4) ^ 3 = 0 := by decide
    rw [h8, zero_mul]
  have hD2 : W.formalInverseDenomEval 2 = 3 := by
    rw [hD_eq, hw2]
    change 1 - (1 : ZMod 4) * 2 - 1 * 0 = 3
    decide
  have hpow2 : I ^ 2 = ⊥ := by
    rw [hI_eq, Ideal.span_singleton_pow]
    have h22 : (2 : ZMod 4) ^ 2 = 0 := by decide
    rw [h22, Ideal.span_singleton_eq_bot]
  have hadd2 : W.formalAddEval 2 2 = 0 := by
    have h1 : (2 : ZMod 4) ∈ I ^ 1 := by simpa using h2I
    have hsub := W.formalAddEval_sub_add_mem hAdic h1 h1
    rw [mul_one, hpow2] at hsub
    have hzero : W.formalAddEval 2 2 - ((2 : ZMod 4) + 2) = 0 := Ideal.mem_bot.1 hsub
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    rw [h22, sub_zero] at hzero
    exact hzero
  have hPP : P + P = 0 := by
    apply (WeierstrassCurve.FormalGroupPoint.coe_inj).1
    rw [WeierstrassCurve.FormalGroupPoint.coe_add, WeierstrassCurve.FormalGroupPoint.coe_zero]
    exact hadd2
  have hEquivNe : formalGroupPointMaxIdealEquiv W P ≠ 0 := by
    intro h
    apply hPne
    exact (formalGroupPointMaxIdealEquiv W).injective (by simpa using h)
  exact ⟨hLoc, hFact, P, rfl, hPne, hw2, hD2, huD, hadd2, hPP, hEquivNe⟩

end ConcreteWitnesses

end NumberTheory.FormalGroupHondaInterop
