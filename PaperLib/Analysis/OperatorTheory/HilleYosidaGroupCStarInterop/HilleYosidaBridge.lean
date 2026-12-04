/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation

import PaperLib.Analysis.Semigroups.CommutingPerturbation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Perturbation
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Limit
import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Hille–Yosida Contraction Semigroups, Laplace Resolvent Bounds, and Uniform Yosida Limits

This module builds an interoperability bridge across `TauCeti.Analysis.Semigroups` and
`PaperLib.Analysis.Semigroups`, consolidating:

1. **Yosida contraction semigroups and Laplace resolvent bounds**: connecting
   `TauCeti.Semigroups.yosidaSemigroup` and
   `TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_le_one` with Laplace-integral resolvent
   representations, bounded operator resolvents `_root_.resolvent`, and contraction power
   estimates (`yosidaSemigroup_contraction_laplaceBound`).
2. **Rescaled and shifted Hille–Yosida limit semigroups**: combining
   `TauCeti.Semigroups.yosidaLimit`, `TauCeti.Semigroups.yosidaLimitSemigroupOfTendsto`, and
   `TauCeti.Semigroups.hilleYosidaLimitSemigroup` with time rescaling
   (`TauCeti.Semigroups.StronglyContinuousSemigroup.rescale`) and exponential shifting
   (`TauCeti.Semigroups.StronglyContinuousSemigroup.expShift`), proving sharp growth bounds and
   generator formulas (`hilleYosidaLimit_rescaledShift_growthBound`,
   `hilleYosidaSemigroup_rescaledShift_growthBound`).
3. **Commuting bounded operators and intertwining**: proving equivalence between operator
   commutation on the generator domain and resolvent commutation, and lifting intertwining through
   Yosida exponentials to `yosidaLimit`, `IsMDissipative.yosidaLimitSemigroup`, and
   `hilleYosidaLimitSemigroup` (`yosidaLimitSemigroup_commutingBounded_intertwine`).
4. **Closedness of common fixed-point subspaces**: characterizing the fixed-point subspace
   `semigroupFixedPointSubspace` of a `C₀`-semigroup as the kernel of its infinitesimal generator
   and the `λ R(λ, A) = I` eigenspace, and proving closedness and domain-kernel coincidence for
   `yosidaLimitFixedPointSet` (`yosidaLimit_fixedPointSubspace_closed`).
5. **Uniform-on-compacts perturbation and approximation bounds**: quantitative compact-time error
   estimates between Yosida approximations and limits, commuting generators, exponential shifts, and
   non-commuting bounded operator perturbations.
6. **Non-vacuity witnesses**: an explicit diagonal dissipative operator `diagNegOneZero` on
   `EuclideanSpace ℝ (Fin 2)` realizing every theorem in the module simultaneously with nontrivial
   fixed-point and decaying subspaces.

All results are proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Analysis.HilleYosidaGroupCStarInterop.yosidaSemigroup_contraction_laplaceBound`
* `Analysis.HilleYosidaGroupCStarInterop.hilleYosidaLimit_rescaledShift_growthBound`
* `Analysis.HilleYosidaGroupCStarInterop.tendstoUniformlyOn_rescaledShift_yosidaApproximation`
* `Analysis.HilleYosidaGroupCStarInterop.yosidaLimitSemigroup_commutingBounded_intertwine`
* `Analysis.HilleYosidaGroupCStarInterop.semigroupFixedPointSubspace`
* `Analysis.HilleYosidaGroupCStarInterop.yosidaLimitFixedPointSet`
* `Analysis.HilleYosidaGroupCStarInterop.yosidaLimit_fixedPointSubspace_closed`
* `Analysis.HilleYosidaGroupCStarInterop.norm_exp_yosidaApproximation_sub_yosidaLimit_le_on_compact`
* `Analysis.HilleYosidaGroupCStarInterop.norm_yosidaLimit_sub_yosidaLimit_le_of_commute_on_compact`
* `Analysis.HilleYosidaGroupCStarInterop.norm_expShift_yosidaLimit_sub_le_on_compact`
* `Analysis.HilleYosidaGroupCStarInterop.norm_exp_boundedPerturb_sub_le_on_compact`
* `Analysis.HilleYosidaGroupCStarInterop.yosidaLimit_diagNegOneZero_witness`
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Topology
open scoped InnerProductSpace NNReal Topology

namespace Analysis.HilleYosidaGroupCStarInterop

open TauCeti.Semigroups

/-! ### 1. Yosida Contraction Semigroups and Laplace Resolvent Bounds -/

section YosidaLaplace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- At any nonnegative real time `t`, the real-time operator of `yosidaSemigroup` is the
exponential `exp (t • yosidaApproximation A lambda)` and is contractive. -/
theorem yosidaSemigroup_realOperator_of_nonneg {A : X →ₗ.[ℝ] X} {lambda t : ℝ}
    (hres : lambda * ‖LinearPMap.resolvent A lambda‖ ≤ 1) (hlambda : 0 < lambda) (ht : 0 ≤ t) :
    (yosidaSemigroup A lambda hres hlambda).realOperator t =
      exp (t • LinearPMap.yosidaApproximation A lambda) ∧
    ‖(yosidaSemigroup A lambda hres hlambda).realOperator t‖ ≤ 1 := by
  have heq : (yosidaSemigroup A lambda hres hlambda).realOperator t =
      exp (t • LinearPMap.yosidaApproximation A lambda) := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, yosidaSemigroup_apply,
      Real.coe_toNNReal t ht]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact norm_exp_smul_yosidaApproximation_le_one hres hlambda ht

/-- Every positive real number `mu` lies in the bounded resolvent set of the Yosida approximation
`yosidaApproximation A lambda` whenever `lambda ‖R(lambda, A)‖ ≤ 1`. -/
theorem yosidaApproximation_mem_resolventSet_of_pos {A : X →ₗ.[ℝ] X} {lambda mu : ℝ}
    (hres : lambda * ‖LinearPMap.resolvent A lambda‖ ≤ 1) (hlambda : 0 < lambda) (hmu : 0 < mu) :
    mu ∈ _root_.resolventSet ℝ (LinearPMap.yosidaApproximation A lambda) := by
  rw [← ContinuousLinearMap.mem_resolventSet_toPMap_top_iff,
    ← yosidaSemigroup_generator A lambda hres hlambda]
  exact ContractionSemigroup.mem_resolventSet_generator (yosidaSemigroup A lambda hres hlambda) hmu

/-- For `mu > 0`, the semigroup resolvent of `yosidaSemigroup A lambda hres hlambda` coincides with
the bounded resolvent `_root_.resolvent (LinearPMap.yosidaApproximation A lambda) mu`. -/
theorem yosidaSemigroup_resolvent_eq_boundedResolvent {A : X →ₗ.[ℝ] X} {lambda mu : ℝ}
    (hres : lambda * ‖LinearPMap.resolvent A lambda‖ ≤ 1) (hlambda : 0 < lambda) (hmu : 0 < mu) :
    (yosidaSemigroup A lambda hres hlambda).resolvent mu hmu =
      _root_.resolvent (LinearPMap.yosidaApproximation A lambda) mu := by
  have hmem : mu ∈ _root_.resolventSet ℝ (LinearPMap.yosidaApproximation A lambda) :=
    yosidaApproximation_mem_resolventSet_of_pos hres hlambda hmu
  rw [← ContractionSemigroup.generator_resolvent_eq (yosidaSemigroup A lambda hres hlambda) hmu,
    yosidaSemigroup_generator A lambda hres hlambda,
    ContinuousLinearMap.resolvent_toPMap_top _ hmem]

/-- **Yosida contraction semigroup Laplace resolvent bound**: for `lambda > 0` satisfying
`lambda * ‖R(lambda, A)‖ ≤ 1` and any `mu > 0`, the exponentially damped Yosida orbit is
Bochner integrable on `(0, ∞)`, its Laplace integral computes the resolvent of `A_lambda`,
and all resolvent powers satisfy the contraction bound `‖R(mu, A_lambda) ^ n‖ ≤ (1 / mu) ^ n`. -/
theorem yosidaSemigroup_contraction_laplaceBound {A : X →ₗ.[ℝ] X} {lambda mu : ℝ}
    (hres : lambda * ‖LinearPMap.resolvent A lambda‖ ≤ 1) (hlambda : 0 < lambda) (hmu : 0 < mu)
    (x : X) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(mu * t)) •
        (yosidaSemigroup A lambda hres hlambda).realOperator t x) (Set.Ioi 0) ∧
    (yosidaSemigroup A lambda hres hlambda).resolvent mu hmu x =
      ∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
        exp (t • LinearPMap.yosidaApproximation A lambda) x ∧
    ‖(yosidaSemigroup A lambda hres hlambda).resolvent mu hmu‖ ≤ 1 / mu ∧
    ‖∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
        exp (t • LinearPMap.yosidaApproximation A lambda) x‖ ≤ ‖x‖ / mu ∧
    ∀ n : ℕ,
      ‖_root_.resolvent (LinearPMap.yosidaApproximation A lambda) mu ^ n‖ ≤ (1 / mu) ^ n := by
  let S := yosidaSemigroup A lambda hres hlambda
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(mu * t)) • S.realOperator t x)
      (Set.Ioi 0) :=
    S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand S.hasGrowthBound mu
      (by simpa using hmu) x
  have hcongr :
      (∫ t in Set.Ioi 0, Real.exp (-(mu * t)) • S.realOperator t x) =
        ∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
          exp (t • LinearPMap.yosidaApproximation A lambda) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [(yosidaSemigroup_realOperator_of_nonneg hres hlambda (le_of_lt ht)).1]
  have hlap : S.resolvent mu hmu x =
      ∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
        exp (t • LinearPMap.yosidaApproximation A lambda) x := by
    rw [S.resolvent_apply mu hmu x, hcongr]
  have hnorm_op : ‖S.resolvent mu hmu‖ ≤ 1 / mu := S.resolvent_norm_le mu hmu
  have hnorm_vec :
      ‖∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
          exp (t • LinearPMap.yosidaApproximation A lambda) x‖ ≤ ‖x‖ / mu := by
    rw [← hlap]
    calc ‖S.resolvent mu hmu x‖
        ≤ ‖S.resolvent mu hmu‖ * ‖x‖ := (S.resolvent mu hmu).le_opNorm x
      _ ≤ (1 / mu) * ‖x‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg x)
      _ = ‖x‖ / mu := by ring
  have hpow : ∀ n : ℕ,
      ‖_root_.resolvent (LinearPMap.yosidaApproximation A lambda) mu ^ n‖ ≤ (1 / mu) ^ n := by
    intro n
    rw [← yosidaSemigroup_resolvent_eq_boundedResolvent hres hlambda hmu]
    exact S.resolvent_pow_norm_le mu hmu n
  exact ⟨hint, hlap, hnorm_op, hnorm_vec, hpow⟩

/-- Specialization of `yosidaSemigroup_contraction_laplaceBound` to an m-dissipative operator `A`
for every `lambda > 0` and `mu > 0`. -/
theorem isMDissipative_yosidaSemigroup_laplaceBound {A : X →ₗ.[ℝ] X} (hA : IsMDissipative A)
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (x : X) :
    (yosidaSemigroup A lambda (hA.mul_norm_resolvent_le_one hlambda) hlambda).resolvent mu hmu x =
      ∫ t in Set.Ioi 0, Real.exp (-(mu * t)) •
        exp (t • LinearPMap.yosidaApproximation A lambda) x ∧
    ‖(yosidaSemigroup A lambda (hA.mul_norm_resolvent_le_one hlambda) hlambda).resolvent
        mu hmu‖ ≤ 1 / mu := by
  have h := yosidaSemigroup_contraction_laplaceBound (hA.mul_norm_resolvent_le_one hlambda)
    hlambda hmu x
  exact ⟨h.2.1, h.2.2.1⟩

/-- Short-time quantitative displacement estimate for `yosidaSemigroup`:
`‖yosidaSemigroup A lambda hres hlambda t x - x‖ ≤ t * ‖A_lambda x‖` and
`≤ 2 * lambda * t * ‖x‖`. -/
theorem norm_yosidaSemigroup_sub_id_apply_le {A : X →ₗ.[ℝ] X} {lambda : ℝ}
    (hres : lambda * ‖LinearPMap.resolvent A lambda‖ ≤ 1) (hlambda : 0 < lambda)
    (t : ℝ≥0) (x : X) :
    ‖yosidaSemigroup A lambda hres hlambda t x - x‖ ≤
        (t : ℝ) * ‖LinearPMap.yosidaApproximation A lambda x‖ ∧
      ‖yosidaSemigroup A lambda hres hlambda t x - x‖ ≤ 2 * lambda * (t : ℝ) * ‖x‖ := by
  have h1 : ‖yosidaSemigroup A lambda hres hlambda t x - x‖ ≤
      (t : ℝ) * ‖LinearPMap.yosidaApproximation A lambda x‖ := by
    rw [yosidaSemigroup_apply, ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral]
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ‖exp (u • LinearPMap.yosidaApproximation A lambda)
            (LinearPMap.yosidaApproximation A lambda x)‖ ≤
          ‖LinearPMap.yosidaApproximation A lambda x‖ := fun u hu ↦ by
      calc ‖exp (u • LinearPMap.yosidaApproximation A lambda)
              (LinearPMap.yosidaApproximation A lambda x)‖
          ≤ ‖exp (u • LinearPMap.yosidaApproximation A lambda)‖ *
              ‖LinearPMap.yosidaApproximation A lambda x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖LinearPMap.yosidaApproximation A lambda x‖ :=
            mul_le_mul_of_nonneg_right
              (norm_exp_smul_yosidaApproximation_le_one hres hlambda hu.1) (norm_nonneg _)
        _ = ‖LinearPMap.yosidaApproximation A lambda x‖ := one_mul _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (f := fun u : ℝ ↦ exp (u • LinearPMap.yosidaApproximation A lambda)
        (LinearPMap.yosidaApproximation A lambda x))
      fun u hu ↦ by
        have hu' : u ∈ Set.Ioc 0 (t : ℝ) := Set.uIoc_of_le t.coe_nonneg ▸ hu
        exact hbound u ⟨le_of_lt hu'.1, hu'.2⟩
    simpa [sub_zero, mul_comm] using hle
  have hnorm_y : ‖LinearPMap.yosidaApproximation A lambda‖ ≤ 2 * lambda := by
    have hres' : ‖lambda‖ * ‖LinearPMap.resolvent A lambda‖ ≤ 1 := by
      simpa [Real.norm_eq_abs, abs_of_pos hlambda] using hres
    simpa [Real.norm_eq_abs, abs_of_pos hlambda] using
      LinearPMap.norm_yosidaApproximation_le hres'
  have h2 : ‖yosidaSemigroup A lambda hres hlambda t x - x‖ ≤ 2 * lambda * (t : ℝ) * ‖x‖ :=
    calc ‖yosidaSemigroup A lambda hres hlambda t x - x‖
        ≤ (t : ℝ) * ‖LinearPMap.yosidaApproximation A lambda x‖ := h1
      _ ≤ (t : ℝ) * (‖LinearPMap.yosidaApproximation A lambda‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) t.coe_nonneg
      _ ≤ (t : ℝ) * (2 * lambda * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm_y (norm_nonneg x)) t.coe_nonneg
      _ = 2 * lambda * (t : ℝ) * ‖x‖ := by ring
  exact ⟨h1, h2⟩

end YosidaLaplace

/-! ### 2. Rescaled and Shifted Hille–Yosida Limit Semigroups -/

section RescaledShift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Time rescaling by `c : ℝ≥0` and exponential shifting commute up to rescaling the shift
parameter: `(S.expShift a).rescale c = (S.rescale c).expShift ((c : ℝ) * a)`. -/
theorem expShift_rescale_eq_rescale_expShift (S : StronglyContinuousSemigroup X)
    (c : ℝ≥0) (a : ℝ) :
    (S.expShift a).rescale c = (S.rescale c).expShift ((c : ℝ) * a) := by
  ext t x
  simp only [StronglyContinuousSemigroup.rescale_apply,
    StronglyContinuousSemigroup.expShift_apply_apply]
  congr 2
  rw [NNReal.coe_mul]
  ring

/-- For positive rescaling `0 < c`, the generator domain of `(S.rescale c).expShift a` equals
`S.domain`. -/
theorem rescale_expShift_domain_of_pos (S : StronglyContinuousSemigroup X)
    {c : ℝ≥0} (hc : 0 < c) (a : ℝ) :
    ((S.rescale c).expShift a).domain = S.domain := by
  rw [← StronglyContinuousSemigroup.generator_domain,
    StronglyContinuousSemigroup.generator_expShift, LinearPMap.subScalar_domain,
    StronglyContinuousSemigroup.generator_domain, S.rescale_domain_of_pos hc]

/-- For positive rescaling `0 < c`, the infinitesimal generator of `(S.rescale c).expShift a` is
`LinearPMap.subScalar ((c : ℝ) • S.generator) a`. -/
theorem rescale_expShift_generator_of_pos (S : StronglyContinuousSemigroup X)
    {c : ℝ≥0} (hc : 0 < c) (a : ℝ) :
    ((S.rescale c).expShift a).generator = LinearPMap.subScalar ((c : ℝ) • S.generator) a := by
  rw [StronglyContinuousSemigroup.generator_expShift, S.rescale_generator_of_pos hc]

section Complete

variable [CompleteSpace X]

/-- **Rescaled-shift growth bound for `yosidaLimitSemigroupOfTendsto`**: rescaling time by `c` and
exponentially shifting by `a` turns a limit semigroup with norm bound `M ≥ 1` into a
`C₀`-semigroup with growth bound `(-a, M)`. -/
theorem yosidaLimitSemigroupOfTendsto_rescaledShift_growthBound {A : X →ₗ.[ℝ] X} {M : ℝ}
    (hM : 1 ≤ M)
    (htend : ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x) atTop
        (𝓝 (yosidaLimit A t x)))
    (hunif : ∀ (x : X) (T : ℝ), 0 ≤ T →
      TendstoUniformlyOn (fun lambda t : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x)
        (fun t : ℝ ↦ yosidaLimit A t x) atTop (Set.Icc 0 T))
    (hbound : ∀ t : ℝ, 0 ≤ t →
      ∀ᶠ lambda in atTop, ‖exp (t • LinearPMap.yosidaApproximation A lambda)‖ ≤ M)
    (c : ℝ≥0) (a : ℝ) :
    (((yosidaLimitSemigroupOfTendsto htend hunif hbound).rescale c).expShift a).HasGrowthBound
        (-a) M ∧
      ∀ (t : ℝ≥0) (x : X),
        (((yosidaLimitSemigroupOfTendsto htend hunif hbound).rescale c).expShift a) t x =
          Real.exp (-(a * (t : ℝ))) • yosidaLimit A ((c : ℝ) * (t : ℝ)) x := by
  have hb0 : (yosidaLimitSemigroupOfTendsto htend hunif hbound).HasGrowthBound 0 M :=
    hasGrowthBound_yosidaLimitSemigroupOfTendsto hM htend hunif hbound
  have hbres :
      ((yosidaLimitSemigroupOfTendsto htend hunif hbound).rescale c).HasGrowthBound 0 M := by
    simpa only [mul_zero] using hb0.rescale c
  refine ⟨by simpa only [zero_sub] using hbres.expShift (lambda := a), fun t x ↦ ?_⟩
  simp only [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.rescale_apply, yosidaLimitSemigroupOfTendsto_apply, NNReal.coe_mul]

/-- **Rescaled-shift Hille–Yosida limit semigroup growth bound and generator theorem**: for a
densely defined operator `A` satisfying the exponent-zero Hille–Yosida resolvent-power estimates
with bound `M ≥ 1`, the rescaled and exponentially shifted limit semigroup
`((hilleYosidaLimitSemigroup hM hres hpow hdense).rescale c).expShift a` satisfies
`HasGrowthBound (-a) M`, is the strong limit of the rescaled damped Yosida exponentials, and for
`0 < c` has generator `LinearPMap.subScalar ((c : ℝ) • A) a`. -/
theorem hilleYosidaLimit_rescaledShift_growthBound {A : X →ₗ.[ℝ] X} {M : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, 0 < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, 0 < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / lambda ^ n)
    (hdense : Dense (A.domain : Set X)) (c : ℝ≥0) (a : ℝ) :
    (((hilleYosidaLimitSemigroup hM hres hpow hdense).rescale c).expShift a).HasGrowthBound
        (-a) M ∧
      (∀ (t : ℝ≥0) (x : X),
        (((hilleYosidaLimitSemigroup hM hres hpow hdense).rescale c).expShift a) t x =
          Real.exp (-(a * (t : ℝ))) • yosidaLimit A ((c : ℝ) * (t : ℝ)) x) ∧
      (∀ (t : ℝ≥0) (x : X),
        Tendsto (fun lambda : ℝ ↦ Real.exp (-(a * (t : ℝ))) •
            exp (((c : ℝ) * (t : ℝ)) • LinearPMap.yosidaApproximation A lambda) x)
          atTop
          (𝓝 ((((hilleYosidaLimitSemigroup hM hres hpow hdense).rescale c).expShift a) t x))) ∧
      (0 < c →
        (((hilleYosidaLimitSemigroup hM hres hpow hdense).rescale c).expShift a).generator =
          LinearPMap.subScalar ((c : ℝ) • A) a) := by
  let S₀ := hilleYosidaLimitSemigroup hM hres hpow hdense
  have hb0 : S₀.HasGrowthBound 0 M := hasGrowthBound_hilleYosidaLimitSemigroup hM hres hpow hdense
  have hbres : (S₀.rescale c).HasGrowthBound 0 M := by simpa only [mul_zero] using hb0.rescale c
  have hb : ((S₀.rescale c).expShift a).HasGrowthBound (-a) M := by
    simpa only [zero_sub] using hbres.expShift (lambda := a)
  have happly : ∀ (t : ℝ≥0) (x : X),
      ((S₀.rescale c).expShift a) t x =
        Real.exp (-(a * (t : ℝ))) • yosidaLimit A ((c : ℝ) * (t : ℝ)) x := fun t x ↦ by
    simp only [S₀, StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.rescale_apply, hilleYosidaLimitSemigroup_apply, NNReal.coe_mul]
  have htend : ∀ (t : ℝ≥0) (x : X),
      Tendsto (fun lambda : ℝ ↦ Real.exp (-(a * (t : ℝ))) •
          exp (((c : ℝ) * (t : ℝ)) • LinearPMap.yosidaApproximation A lambda) x)
        atTop (𝓝 (((S₀.rescale c).expShift a) t x)) := fun t x ↦ by
    rw [happly t x]
    have hlim := tendsto_yosidaLimit_of_norm_resolvent_pow_le hM hres hpow hdense
      (mul_nonneg c.coe_nonneg t.coe_nonneg) x
    exact hlim.const_smul _
  have hgen : 0 < c → ((S₀.rescale c).expShift a).generator =
      LinearPMap.subScalar ((c : ℝ) • A) a := fun hc ↦ by
    rw [rescale_expShift_generator_of_pos S₀ hc a,
      hilleYosidaLimitSemigroup_generator hM hres hpow hdense]
  exact ⟨hb, happly, htend, hgen⟩

/-- Uniform-on-compacts convergence of the rescaled and exponentially damped Yosida exponentials
to the rescaled-shifted Hille–Yosida limit semigroup on `[0, T]`. -/
theorem tendstoUniformlyOn_rescaledShift_yosidaApproximation {A : X →ₗ.[ℝ] X} {M : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, 0 < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, 0 < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / lambda ^ n)
    (hdense : Dense (A.domain : Set X)) (c : ℝ≥0) (a : ℝ) (x : X) (T : ℝ) :
    TendstoUniformlyOn
      (fun lambda t : ℝ ↦ Real.exp (-(a * t)) •
        exp (((c : ℝ) * t) • LinearPMap.yosidaApproximation A lambda) x)
      (fun t : ℝ ↦ Real.exp (-(a * t)) • yosidaLimit A ((c : ℝ) * t) x)
      atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hCpos : 0 < Real.exp (|a| * max T 0) := Real.exp_pos _
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_exp_yosidaApproximation_of_norm_resolvent_pow_le hM hres hpow hdense x
      (T := (c : ℝ) * T))
    (ε / Real.exp (|a| * max T 0)) (div_pos hε hCpos)
  filter_upwards [hunif] with lambda hlam t ht
  have hct : (c : ℝ) * t ∈ Set.Icc 0 ((c : ℝ) * T) :=
    ⟨mul_nonneg c.coe_nonneg ht.1, mul_le_mul_of_nonneg_left ht.2 c.coe_nonneg⟩
  have hdist := hlam ((c : ℝ) * t) hct
  have hexp_le : Real.exp (-(a * t)) ≤ Real.exp (|a| * max T 0) := by
    refine Real.exp_le_exp.mpr ?_
    calc -(a * t) ≤ |a * t| := neg_le_abs _
      _ = |a| * |t| := abs_mul a t
      _ = |a| * t := by rw [abs_of_nonneg ht.1]
      _ ≤ |a| * max T 0 := mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) (abs_nonneg a)
  rw [dist_eq_norm] at hdist ⊢
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_sub_rev (yosidaLimit A ((c : ℝ) * t) x)]
  rw [norm_sub_rev (yosidaLimit A ((c : ℝ) * t) x)] at hdist
  calc Real.exp (-(a * t)) *
        ‖exp (((c : ℝ) * t) • LinearPMap.yosidaApproximation A lambda) x -
          yosidaLimit A ((c : ℝ) * t) x‖
      ≤ Real.exp (|a| * max T 0) *
          ‖exp (((c : ℝ) * t) • LinearPMap.yosidaApproximation A lambda) x -
            yosidaLimit A ((c : ℝ) * t) x‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ < Real.exp (|a| * max T 0) * (ε / Real.exp (|a| * max T 0)) :=
        mul_lt_mul_of_pos_left hdist hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- General `(M, ω)` Hille–Yosida rescaled-shift theorem: rescaling `hilleYosidaSemigroup` by
`c : ℝ≥0` and shifting by `a : ℝ` yields growth bound `((c : ℝ) * ω - a, M)` and, for `0 < c`,
generator `LinearPMap.subScalar ((c : ℝ) • A) a`. -/
theorem hilleYosidaSemigroup_rescaledShift_growthBound {A : X →ₗ.[ℝ] X} {M ω : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, ω < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, ω < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / (lambda - ω) ^ n)
    (hdense : Dense (A.domain : Set X)) (c : ℝ≥0) (a : ℝ) :
    (((hilleYosidaSemigroup hM hres hpow hdense).rescale c).expShift a).HasGrowthBound
        ((c : ℝ) * ω - a) M ∧
      (∀ (t : ℝ≥0) (x : X),
        (((hilleYosidaSemigroup hM hres hpow hdense).rescale c).expShift a) t x =
          Real.exp (((c : ℝ) * ω - a) * (t : ℝ)) •
            yosidaLimit (LinearPMap.subScalar A ω) ((c : ℝ) * (t : ℝ)) x) ∧
      (0 < c →
        (((hilleYosidaSemigroup hM hres hpow hdense).rescale c).expShift a).generator =
          LinearPMap.subScalar ((c : ℝ) • A) a) := by
  let S := hilleYosidaSemigroup hM hres hpow hdense
  have hbS : S.HasGrowthBound ω M := hasGrowthBound_hilleYosidaSemigroup hM hres hpow hdense
  have hb : ((S.rescale c).expShift a).HasGrowthBound ((c : ℝ) * ω - a) M :=
    (hbS.rescale c).expShift (lambda := a)
  have happly : ∀ (t : ℝ≥0) (x : X),
      ((S.rescale c).expShift a) t x =
        Real.exp (((c : ℝ) * ω - a) * (t : ℝ)) •
          yosidaLimit (LinearPMap.subScalar A ω) ((c : ℝ) * (t : ℝ)) x := fun t x ↦ by
    simp only [S, StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.rescale_apply, hilleYosidaSemigroup_apply, NNReal.coe_mul,
      smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hgen : 0 < c → ((S.rescale c).expShift a).generator =
      LinearPMap.subScalar ((c : ℝ) • A) a := fun hc ↦ by
    rw [rescale_expShift_generator_of_pos S hc a,
      hilleYosidaSemigroup_generator hM hres hpow hdense]
  exact ⟨hb, happly, hgen⟩

end Complete

end RescaledShift

/-! ### 3. Commuting Bounded Operators and Intertwining Preservation -/

section Intertwining

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bounded linear operator `B : X →L[ℝ] X` commutes with the resolvent `LinearPMap.resolvent A
lambda` (at `lambda ∈ A.resolventSet`) if and only if `B` preserves `A.domain` and intertwines `A`
on `A.domain`. -/
theorem commute_resolvent_iff_intertwine {A : X →ₗ.[ℝ] X} {lambda : ℝ}
    (hlambda : lambda ∈ LinearPMap.resolventSet A) (B : X →L[ℝ] X) :
    B.comp (LinearPMap.resolvent A lambda) = (LinearPMap.resolvent A lambda).comp B ↔
      ∀ x : A.domain, ∃ hmem : B (x : X) ∈ A.domain, A ⟨B (x : X), hmem⟩ = B (A x) := by
  constructor
  · intro hcomm x
    have hcomp : B (LinearPMap.resolvent A lambda (lambda • (x : X) - A x)) =
        LinearPMap.resolvent A lambda (B (lambda • (x : X) - A x)) :=
      congrArg (fun f : X →L[ℝ] X ↦ f (lambda • (x : X) - A x)) hcomm
    rw [LinearPMap.resolvent_smul_sub_apply hlambda x] at hcomp
    have hmem : B (x : X) ∈ A.domain := by
      rw [hcomp]
      exact LinearPMap.resolvent_mem_domain hlambda _
    refine ⟨hmem, ?_⟩
    have happ := LinearPMap.apply_resolvent hlambda (B (lambda • (x : X) - A x))
    have hsub : (⟨LinearPMap.resolvent A lambda (B (lambda • (x : X) - A x)),
        LinearPMap.resolvent_mem_domain hlambda _⟩ : A.domain) = ⟨B (x : X), hmem⟩ :=
      Subtype.ext hcomp.symm
    rw [hsub] at happ
    rw [happ, ← hcomp, map_sub, map_smul]
    abel
  · intro hinter
    ext y
    let u : A.domain := ⟨LinearPMap.resolvent A lambda y,
      LinearPMap.resolvent_mem_domain hlambda y⟩
    obtain ⟨hmem, hAu⟩ := hinter u
    have hstep : lambda • B (u : X) - A ⟨B (u : X), hmem⟩ = B y := by
      rw [hAu, ← map_smul, ← map_sub, LinearPMap.smul_sub_apply_resolvent hlambda y]
    have hret := LinearPMap.resolvent_smul_sub_apply hlambda ⟨B (u : X), hmem⟩
    change LinearPMap.resolvent A lambda (lambda • B (u : X) - A ⟨B (u : X), hmem⟩) =
        B (u : X) at hret
    rw [hstep] at hret
    exact hret.symm

private lemma commute_clm_exp_of_commute [CompleteSpace X] {B C : X →L[ℝ] X}
    (hcomm : B.comp C = C.comp B) (t : ℝ) :
    B.comp (exp (t • C)) = (exp (t • C)).comp B := by
  have h1 : Commute B (t • C) := by
    change B * (t • C) = (t • C) * B
    change B * C = C * B at hcomm
    rw [mul_smul_comm, smul_mul_assoc, hcomm]
  change B * exp (t • C) = exp (t • C) * B
  have hpow : ∀ n : ℕ, B * (t • C) ^ n = (t • C) ^ n * B := fun n ↦ h1.pow_right n
  rw [exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • C) ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • C)
  have hL : B * ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • C) ^ n =
      ∑' n : ℕ, B * (((n.factorial : ℝ)⁻¹) • (t • C) ^ n) :=
    ((ContinuousLinearMap.mul ℝ (X →L[ℝ] X)) B).map_tsum hsum
  have hR : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • C) ^ n) * B =
      ∑' n : ℕ, (((n.factorial : ℝ)⁻¹) • (t • C) ^ n) * B :=
    (((ContinuousLinearMap.mul ℝ (X →L[ℝ] X)).flip) B).map_tsum hsum
  rw [hL, hR]
  refine tsum_congr fun n ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, hpow n]

/-- If `B : X →L[ℝ] X` commutes with `LinearPMap.resolvent A lambda`, then `B` commutes with
`yosidaApproximation A lambda` and with `exp (t • yosidaApproximation A lambda)` for all `t`. -/
theorem commute_yosidaApproximation_of_commute_resolvent [CompleteSpace X] {A : X →ₗ.[ℝ] X}
    {lambda : ℝ} (B : X →L[ℝ] X)
    (hcomm : B.comp (LinearPMap.resolvent A lambda) = (LinearPMap.resolvent A lambda).comp B)
    (t : ℝ) :
    B.comp (LinearPMap.yosidaApproximation A lambda) =
        (LinearPMap.yosidaApproximation A lambda).comp B ∧
      B.comp (exp (t • LinearPMap.yosidaApproximation A lambda)) =
        (exp (t • LinearPMap.yosidaApproximation A lambda)).comp B := by
  have hy : B.comp (LinearPMap.yosidaApproximation A lambda) =
      (LinearPMap.yosidaApproximation A lambda).comp B := by
    rw [LinearPMap.yosidaApproximation_def]
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub,
      map_smul]
    have h1 := congrArg (fun f : X →L[ℝ] X ↦ f x) hcomm
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1]
  exact ⟨hy, commute_clm_exp_of_commute hy t⟩

section CompleteIntertwine

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- Pointwise convergence of the Yosida exponentials lifts resolvent commutation to intertwining
of `yosidaLimit A t` (even across two operators `A : X →ₗ.[ℝ] X` and `A' : Y →ₗ.[ℝ] Y`). -/
theorem yosidaLimit_commutingBounded_intertwine {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A : X →ₗ.[ℝ] X} {A' : Y →ₗ.[ℝ] Y}
    (B : X →L[ℝ] Y) {t : ℝ} (x : X)
    (hcomm : ∀ᶠ lambda in atTop,
      B.comp (exp (t • LinearPMap.yosidaApproximation A lambda)) =
        (exp (t • LinearPMap.yosidaApproximation A' lambda)).comp B)
    (hx : Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x)
      atTop (𝓝 (yosidaLimit A t x)))
    (hBx : Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A' lambda) (B x))
      atTop (𝓝 (yosidaLimit A' t (B x)))) :
    B (yosidaLimit A t x) = yosidaLimit A' t (B x) := by
  have h1 : Tendsto (fun lambda : ℝ ↦ B (exp (t • LinearPMap.yosidaApproximation A lambda) x))
      atTop (𝓝 (B (yosidaLimit A t x))) :=
    (B.continuous.tendsto (yosidaLimit A t x)).comp hx
  have h2 : Tendsto (fun lambda : ℝ ↦ B (exp (t • LinearPMap.yosidaApproximation A lambda) x))
      atTop (𝓝 (yosidaLimit A' t (B x))) :=
    hBx.congr' <| hcomm.mono fun lambda hlam ↦ (congrArg (fun f : X →L[ℝ] Y ↦ f x) hlam).symm
  exact tendsto_nhds_unique h1 h2

/-- A bounded operator `B` that commutes with `LinearPMap.resolvent A lambda` for large `lambda`
intertwines `yosidaLimitSemigroupOfTendsto`. -/
theorem yosidaLimitSemigroupOfTendsto_commutingBounded_intertwine {A : X →ₗ.[ℝ] X} {M : ℝ}
    (htend : ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x) atTop
        (𝓝 (yosidaLimit A t x)))
    (hunif : ∀ (x : X) (T : ℝ), 0 ≤ T →
      TendstoUniformlyOn (fun lambda t : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x)
        (fun t : ℝ ↦ yosidaLimit A t x) atTop (Set.Icc 0 T))
    (hbound : ∀ t : ℝ, 0 ≤ t →
      ∀ᶠ lambda in atTop, ‖exp (t • LinearPMap.yosidaApproximation A lambda)‖ ≤ M)
    {B : X →L[ℝ] X}
    (hcomm : ∀ᶠ lambda in atTop,
      B.comp (LinearPMap.resolvent A lambda) = (LinearPMap.resolvent A lambda).comp B)
    (t : ℝ≥0) :
    B.comp (yosidaLimitSemigroupOfTendsto htend hunif hbound t) =
      (yosidaLimitSemigroupOfTendsto htend hunif hbound t).comp B := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, yosidaLimitSemigroupOfTendsto_apply]
  refine yosidaLimit_commutingBounded_intertwine B x ?_ (htend t.1 t.2 x) (htend t.1 t.2 (B x))
  exact hcomm.mono fun lambda hlam ↦ (commute_yosidaApproximation_of_commute_resolvent B hlam t.1).2

/-- **Intertwining preservation for `IsMDissipative.yosidaLimitSemigroup`**: if a bounded operator
`B : X →L[ℝ] X` leaves `A.domain` invariant and commutes with `A` on `A.domain`, then `B`
intertwines the contraction semigroup `hA.yosidaLimitSemigroup hdense` at all times `t` (both on
`ℝ≥0` and as `realOperator`). -/
theorem yosidaLimitSemigroup_commutingBounded_intertwine {A : X →ₗ.[ℝ] X} (hA : IsMDissipative A)
    (hdense : Dense (A.domain : Set X)) {B : X →L[ℝ] X}
    (hB : ∀ x : A.domain, ∃ hmem : B (x : X) ∈ A.domain, A ⟨B (x : X), hmem⟩ = B (A x)) :
    (∀ t : ℝ≥0, B.comp (hA.yosidaLimitSemigroup hdense t) =
        (hA.yosidaLimitSemigroup hdense t).comp B) ∧
      (∀ (t : ℝ≥0) (x : X),
        B (hA.yosidaLimitSemigroup hdense t x) = hA.yosidaLimitSemigroup hdense t (B x)) ∧
      (∀ (t : ℝ) (x : X),
        B ((hA.yosidaLimitSemigroup hdense).realOperator t x) =
          (hA.yosidaLimitSemigroup hdense).realOperator t (B x)) := by
  have hcomp : ∀ t : ℝ≥0,
      B.comp (hA.yosidaLimitSemigroup hdense t) = (hA.yosidaLimitSemigroup hdense t).comp B := by
    intro t
    ext x
    simp only [ContinuousLinearMap.comp_apply, IsMDissipative.yosidaLimitSemigroup_apply]
    refine yosidaLimit_commutingBounded_intertwine B x ?_
      (hA.tendsto_yosidaLimit hdense t.2 x) (hA.tendsto_yosidaLimit hdense t.2 (B x))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlambda
    have hcommR : B.comp (LinearPMap.resolvent A lambda) =
        (LinearPMap.resolvent A lambda).comp B :=
      (commute_resolvent_iff_intertwine (hA.mem_resolventSet hlambda) B).mpr hB
    exact (commute_yosidaApproximation_of_commute_resolvent B hcommR t.1).2
  have happly : ∀ (t : ℝ≥0) (x : X),
      B (hA.yosidaLimitSemigroup hdense t x) = hA.yosidaLimitSemigroup hdense t (B x) :=
    fun t x ↦ congrArg (fun f : X →L[ℝ] X ↦ f x) (hcomp t)
  have hreal : ∀ (t : ℝ) (x : X),
      B ((hA.yosidaLimitSemigroup hdense).realOperator t x) =
        (hA.yosidaLimitSemigroup hdense).realOperator t (B x) := fun t x ↦ by
    simp only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact happly t.toNNReal x
  exact ⟨hcomp, happly, hreal⟩

/-- Intertwining preservation for `hilleYosidaLimitSemigroup` under commuting bounded operators
`B` preserving `A.domain` and commuting with `A`. -/
theorem hilleYosidaLimitSemigroup_commutingBounded_intertwine {A : X →ₗ.[ℝ] X} {M : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, 0 < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, 0 < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / lambda ^ n)
    (hdense : Dense (A.domain : Set X)) {B : X →L[ℝ] X}
    (hB : ∀ x : A.domain, ∃ hmem : B (x : X) ∈ A.domain, A ⟨B (x : X), hmem⟩ = B (A x)) :
    (∀ t : ℝ≥0, B.comp (hilleYosidaLimitSemigroup hM hres hpow hdense t) =
        (hilleYosidaLimitSemigroup hM hres hpow hdense t).comp B) ∧
      (∀ (t : ℝ≥0) (x : X),
        B (hilleYosidaLimitSemigroup hM hres hpow hdense t x) =
          hilleYosidaLimitSemigroup hM hres hpow hdense t (B x)) := by
  have hcomp : ∀ t : ℝ≥0,
      B.comp (hilleYosidaLimitSemigroup hM hres hpow hdense t) =
        (hilleYosidaLimitSemigroup hM hres hpow hdense t).comp B := by
    intro t
    ext x
    simp only [ContinuousLinearMap.comp_apply, hilleYosidaLimitSemigroup_apply]
    refine yosidaLimit_commutingBounded_intertwine B x ?_
      (tendsto_yosidaLimit_of_norm_resolvent_pow_le hM hres hpow hdense t.2 x)
      (tendsto_yosidaLimit_of_norm_resolvent_pow_le hM hres hpow hdense t.2 (B x))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlambda
    have hcommR : B.comp (LinearPMap.resolvent A lambda) =
        (LinearPMap.resolvent A lambda).comp B :=
      (commute_resolvent_iff_intertwine (hres lambda hlambda) B).mpr hB
    exact (commute_yosidaApproximation_of_commute_resolvent B hcommR t.1).2
  exact ⟨hcomp, fun t x ↦ congrArg (fun f : X →L[ℝ] X ↦ f x) (hcomp t)⟩

end CompleteIntertwine

end Intertwining

/-! ### 4. Common Fixed-Point Subspaces and Closedness -/

section FixedPoints

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The common fixed-point submodule of a strongly continuous semigroup `S`:
`{x : X | ∀ t : ℝ≥0, S t x = x}`. -/
@[expose]
def semigroupFixedPointSubspace (S : StronglyContinuousSemigroup X) : Submodule ℝ X where
  carrier := {x : X | ∀ t : ℝ≥0, S t x = x}
  zero_mem' t := (S t).map_zero
  add_mem' hx hy t := by rw [map_add, hx t, hy t]
  smul_mem' c x hx t := by rw [map_smul, hx t]

/-- Definitional unfolding of `semigroupFixedPointSubspace`. -/
theorem semigroupFixedPointSubspace_def (S : StronglyContinuousSemigroup X) :
    (semigroupFixedPointSubspace S : Set X) = {x : X | ∀ t : ℝ≥0, S t x = x} := rfl

/-- Membership characterization for `semigroupFixedPointSubspace`. -/
@[simp, grind =]
theorem mem_semigroupFixedPointSubspace_iff (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ semigroupFixedPointSubspace S ↔ ∀ t : ℝ≥0, S t x = x := Iff.rfl

/-- Every strongly continuous semigroup `S` has a closed common fixed-point subspace. -/
theorem isClosed_semigroupFixedPointSubspace (S : StronglyContinuousSemigroup X) :
    IsClosed (semigroupFixedPointSubspace S : Set X) := by
  have heq : (semigroupFixedPointSubspace S : Set X) =
      ⋂ t : ℝ≥0, {x : X | S t x = x} := by
    ext x
    simp [Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq (S t).continuous continuous_id

/-- **Generator-kernel characterization of semigroup fixed points**: when `X` is complete, a
vector `x` is fixed by every `S t` (`t ≥ 0`) if and only if `x ∈ S.domain` and
`S.generator x = 0`. -/
theorem mem_semigroupFixedPointSubspace_iff_generator_eq_zero [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ semigroupFixedPointSubspace S ↔
      ∃ hx : x ∈ S.domain, S.generator ⟨x, S.generator_domain.symm ▸ hx⟩ = 0 := by
  constructor
  · intro hx
    have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _ht
      rw [StronglyContinuousSemigroup.realOperator_def, hx t.toNNReal, sub_self, smul_zero]
    have hxdom : x ∈ S.domain := (S.mem_domain_iff_tendsto x).mpr ⟨0, htend⟩
    exact ⟨hxdom, S.generator_eq_of_tendsto hxdom htend⟩
  · rintro ⟨hxdom, hgen⟩ t
    have hconst : S.realOperator (t : ℝ) x = S.realOperator 0 x := by
      have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u x) (0 : X) (Set.Ici 0) s :=
        fun s hs ↦ by
          have h := S.realOperator_hasDerivWithinAt_Ici ⟨x, hxdom⟩ hs
          rw [S.realOperator_generator_map ⟨x, hxdom⟩] at h
          have hgen' : S.generator ⟨x, by rw [S.generator_domain]; exact hxdom⟩ = 0 := hgen
          simpa [hgen'] using h
      refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ici (0 : ℝ))
        (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
        (fun s hs ↦ ?_) t.2 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
      rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)]
      ext
      simp
    rw [← S.realOperator_coe t, hconst, S.realOperator_zero_apply]

/-- **Resolvent characterization of semigroup fixed points**: for any `lambda > ω` in the
half-plane of a growth bound `S.HasGrowthBound ω M`, `x` is fixed by `S` iff
`lambda • S.resolvent hb lambda hlam x = x`. -/
theorem mem_semigroupFixedPointSubspace_iff_smul_resolvent [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {ω M lambda : ℝ}
    (hb : S.HasGrowthBound ω M) (hlam : ω < lambda) (x : X) :
    x ∈ semigroupFixedPointSubspace S ↔ lambda • S.resolvent hb lambda hlam x = x := by
  rw [mem_semigroupFixedPointSubspace_iff_generator_eq_zero]
  constructor
  · rintro ⟨hxdom, hgen⟩
    have hleft := S.resolventLeftInv hb lambda hlam ⟨x, hxdom⟩
    have hgen_sub : S.generator ⟨x, by rw [S.generator_domain]; exact hxdom⟩ = 0 := hgen
    rw [hgen_sub, sub_zero, map_smul] at hleft
    exact hleft
  · intro hres
    have hmem : S.resolvent hb lambda hlam x ∈ S.domain := S.resolvent_mem_domain hb lambda hlam x
    have hxdom : x ∈ S.domain := by
      rw [← hres]
      exact S.domain.smul_mem lambda hmem
    have hright := S.resolventRightInv hb lambda hlam x
    rw [hres] at hright
    have hG0 : S.generator ⟨S.resolvent hb lambda hlam x,
        by rw [S.generator_domain]; exact hmem⟩ = 0 := by
      have hsub := congrArg (fun z : X ↦ x - z) hright
      simpa [sub_sub_cancel, sub_self] using hsub
    have hscale : (⟨x, S.generator_domain.symm ▸ hxdom⟩ : S.generator.domain) =
        lambda • ⟨S.resolvent hb lambda hlam x, S.generator_domain.symm ▸ hmem⟩ :=
      Subtype.ext hres.symm
    refine ⟨hxdom, ?_⟩
    rw [hscale, LinearPMap.map_smul, hG0, smul_zero]

/-- Any bounded operator `B` commuting with `S` preserves `semigroupFixedPointSubspace S`. -/
theorem semigroupFixedPointSubspace_invariant_of_commute (S : StronglyContinuousSemigroup X)
    {B : X →L[ℝ] X} (hB : ∀ (t : ℝ≥0) (x : X), B (S t x) = S t (B x))
    {x : X} (hx : x ∈ semigroupFixedPointSubspace S) :
    B x ∈ semigroupFixedPointSubspace S := fun t ↦ by
  rw [← hB t x, hx t]

/-- The common fixed-point set of the Yosida limit family at all nonnegative times `t ≥ 0`:
`{x : X | ∀ t : ℝ, 0 ≤ t → yosidaLimit A t x = x}`. -/
@[expose]
def yosidaLimitFixedPointSet (A : X →ₗ.[ℝ] X) : Set X :=
  {x : X | ∀ t : ℝ, 0 ≤ t → yosidaLimit A t x = x}

/-- Definitional unfolding of `yosidaLimitFixedPointSet`. -/
theorem yosidaLimitFixedPointSet_def (A : X →ₗ.[ℝ] X) :
    yosidaLimitFixedPointSet A = {x : X | ∀ t : ℝ, 0 ≤ t → yosidaLimit A t x = x} := rfl

/-- Membership characterization for `yosidaLimitFixedPointSet`. -/
@[simp, grind =]
theorem mem_yosidaLimitFixedPointSet_iff (A : X →ₗ.[ℝ] X) (x : X) :
    x ∈ yosidaLimitFixedPointSet A ↔ ∀ t : ℝ, 0 ≤ t → yosidaLimit A t x = x := Iff.rfl

private lemma linearPMap_ker_set_eq_of_eq {A B : X →ₗ.[ℝ] X} (h : A = B) :
    {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0} =
      {x : X | ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ = 0} := by
  subst h
  rfl

private lemma linearPMap_resolvent_eq_of_eq {A B : X →ₗ.[ℝ] X} (h : A = B) (lambda : ℝ) :
    LinearPMap.resolvent A lambda = LinearPMap.resolvent B lambda := by
  subst h
  rfl

/-- **Closedness of the Yosida limit fixed-point subspace**: for any densely defined m-dissipative
operator `A` on a real Banach space `X`, `yosidaLimitFixedPointSet A` is closed in `X`, coincides
with the carrier of
`semigroupFixedPointSubspace (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup`,
and equals `{x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0}` as well as
`{x : X | ∀ lambda : ℝ, 0 < lambda → lambda • LinearPMap.resolvent A lambda x = x}`. -/
theorem yosidaLimit_fixedPointSubspace_closed [CompleteSpace X] {A : X →ₗ.[ℝ] X}
    (hA : IsMDissipative A) (hdense : Dense (A.domain : Set X)) :
    IsClosed (yosidaLimitFixedPointSet A) ∧
      yosidaLimitFixedPointSet A =
        (semigroupFixedPointSubspace
          (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup : Set X) ∧
      yosidaLimitFixedPointSet A = {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0} ∧
      yosidaLimitFixedPointSet A =
        {x : X | ∀ lambda : ℝ, 0 < lambda → lambda • LinearPMap.resolvent A lambda x = x} := by
  let S := hA.yosidaLimitSemigroup hdense
  have hSgen : S.toStronglyContinuousSemigroup.generator = A :=
    hA.yosidaLimitSemigroup_generator hdense
  have hset_eq : yosidaLimitFixedPointSet A =
      (semigroupFixedPointSubspace S.toStronglyContinuousSemigroup : Set X) := by
    ext x
    simp only [mem_yosidaLimitFixedPointSet_iff, SetLike.mem_coe,
      mem_semigroupFixedPointSubspace_iff,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    constructor
    · intro h t
      rw [IsMDissipative.yosidaLimitSemigroup_apply]
      exact h (t : ℝ) t.2
    · intro h t ht
      have ht_eq := h t.toNNReal
      rw [IsMDissipative.yosidaLimitSemigroup_apply, Real.coe_toNNReal t ht] at ht_eq
      exact ht_eq
  have hclosed : IsClosed (yosidaLimitFixedPointSet A) := by
    rw [hset_eq]
    exact isClosed_semigroupFixedPointSubspace S.toStronglyContinuousSemigroup
  have hker_eq : yosidaLimitFixedPointSet A = {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0} := by
    rw [hset_eq]
    have h1 : (semigroupFixedPointSubspace S.toStronglyContinuousSemigroup : Set X) =
        {x : X | ∃ hx : x ∈ S.toStronglyContinuousSemigroup.generator.domain,
          S.toStronglyContinuousSemigroup.generator ⟨x, hx⟩ = 0} := by
      ext x
      simp only [SetLike.mem_coe, mem_semigroupFixedPointSubspace_iff_generator_eq_zero,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hgx⟩ ↦ ⟨S.toStronglyContinuousSemigroup.generator_domain.symm ▸ hx, hgx⟩,
        fun ⟨hx, hgx⟩ ↦ ⟨S.toStronglyContinuousSemigroup.generator_domain ▸ hx, hgx⟩⟩
    exact h1.trans (linearPMap_ker_set_eq_of_eq hSgen)
  have hres_eq : yosidaLimitFixedPointSet A =
      {x : X | ∀ lambda : ℝ, 0 < lambda → lambda • LinearPMap.resolvent A lambda x = x} := by
    rw [hset_eq]
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hx lambda hlam
      have hiff := mem_semigroupFixedPointSubspace_iff_smul_resolvent
        S.toStronglyContinuousSemigroup S.hasGrowthBound hlam x
      have hres := hiff.mp hx
      rwa [← ContractionSemigroup.resolvent_eq_stronglyContinuousSemigroup_resolvent,
        ← S.generator_resolvent_eq hlam, linearPMap_resolvent_eq_of_eq hSgen lambda] at hres
    · intro hx
      have hiff := mem_semigroupFixedPointSubspace_iff_smul_resolvent
        S.toStronglyContinuousSemigroup S.hasGrowthBound one_pos x
      refine hiff.mpr ?_
      rw [← ContractionSemigroup.resolvent_eq_stronglyContinuousSemigroup_resolvent,
        ← S.generator_resolvent_eq one_pos, linearPMap_resolvent_eq_of_eq hSgen 1]
      exact hx 1 one_pos
  exact ⟨hclosed, hset_eq, hker_eq, hres_eq⟩

/-- Under general Hille–Yosida resolvent-power bounds `(M, 0)`, `yosidaLimitFixedPointSet A` is
likewise closed and equals `{x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0}`. -/
theorem hilleYosida_fixedPointSubspace_closed [CompleteSpace X] {A : X →ₗ.[ℝ] X} {M : ℝ}
    (hM : 1 ≤ M)
    (hres : ∀ lambda : ℝ, 0 < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, 0 < lambda →
      ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / lambda ^ n)
    (hdense : Dense (A.domain : Set X)) :
    IsClosed (yosidaLimitFixedPointSet A) ∧
      yosidaLimitFixedPointSet A =
        (semigroupFixedPointSubspace (hilleYosidaLimitSemigroup hM hres hpow hdense) : Set X) ∧
      yosidaLimitFixedPointSet A = {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0} := by
  let S := hilleYosidaLimitSemigroup hM hres hpow hdense
  have hSgen : S.generator = A := hilleYosidaLimitSemigroup_generator hM hres hpow hdense
  have hset_eq : yosidaLimitFixedPointSet A = (semigroupFixedPointSubspace S : Set X) := by
    ext x
    simp only [mem_yosidaLimitFixedPointSet_iff, SetLike.mem_coe,
      mem_semigroupFixedPointSubspace_iff]
    constructor
    · intro h t
      rw [hilleYosidaLimitSemigroup_apply]
      exact h (t : ℝ) t.2
    · intro h t ht
      have ht_eq := h t.toNNReal
      rw [hilleYosidaLimitSemigroup_apply, Real.coe_toNNReal t ht] at ht_eq
      exact ht_eq
  have hclosed : IsClosed (yosidaLimitFixedPointSet A) := by
    rw [hset_eq]
    exact isClosed_semigroupFixedPointSubspace S
  have hker_eq : yosidaLimitFixedPointSet A = {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0} := by
    rw [hset_eq]
    have h1 : (semigroupFixedPointSubspace S : Set X) =
        {x : X | ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0} := by
      ext x
      simp only [SetLike.mem_coe, mem_semigroupFixedPointSubspace_iff_generator_eq_zero,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hgx⟩ ↦ ⟨S.generator_domain.symm ▸ hx, hgx⟩,
        fun ⟨hx, hgx⟩ ↦ ⟨S.generator_domain ▸ hx, hgx⟩⟩
    exact h1.trans (linearPMap_ker_set_eq_of_eq hSgen)
  exact ⟨hclosed, hset_eq, hker_eq⟩

end FixedPoints

/-! ### 5. Uniform-on-Compacts Perturbation and Approximation Bounds -/

section PerturbationBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Uniform-on-compacts Yosida approximation error bound**: on any domain vector `x : A.domain`
and any compact interval `[0, T]` (`T ≥ 0`), the Yosida exponential `exp (t A_lambda) x` differs
from the limit `yosidaLimit A t x` by at most `M ^ 2 * T * ‖A_lambda x - A x‖`. -/
theorem norm_exp_yosidaApproximation_sub_yosidaLimit_le_on_compact [CompleteSpace X]
    {A : X →ₗ.[ℝ] X} {K M : ℝ}
    (hres : ∀ lambda : ℝ, 0 < lambda → lambda ∈ LinearPMap.resolventSet A)
    (hbound : ∀ lambda : ℝ, 0 < lambda → ‖LinearPMap.resolvent A lambda‖ ≤ K / lambda)
    (hexp : ∀ lambda : ℝ, 0 < lambda → ∀ s : ℝ, 0 ≤ s →
      ‖exp (s • LinearPMap.yosidaApproximation A lambda)‖ ≤ M)
    (hdense : Dense (A.domain : Set X)) {lambda : ℝ} (hlambda : 0 < lambda)
    (x : A.domain) {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖exp (t • LinearPMap.yosidaApproximation A lambda) (x : X) - yosidaLimit A t (x : X)‖ ≤
      M * M * T * ‖LinearPMap.yosidaApproximation A lambda (x : X) - A x‖ := by
  have hcauchy := exp_yosidaApproximation_uniformCauchySeqOn_compact hres hbound hexp hdense
    (x : X) (T := T)
  have htend_lim : Tendsto (fun mu : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A mu) (x : X))
      atTop (𝓝 (yosidaLimit A t (x : X))) :=
    tendsto_yosidaLimit_of_cauchySeq A t (x : X) (hcauchy.cauchySeq ht)
  have htend_lhs :
      Tendsto (fun mu : ℝ ↦
          ‖exp (t • LinearPMap.yosidaApproximation A lambda) (x : X) -
            exp (t • LinearPMap.yosidaApproximation A mu) (x : X)‖)
        atTop (𝓝 ‖exp (t • LinearPMap.yosidaApproximation A lambda) (x : X) -
          yosidaLimit A t (x : X)‖) :=
    (tendsto_const_nhds.sub htend_lim).norm
  have htend_rhs :
      Tendsto (fun mu : ℝ ↦
          M * M * T *
            ‖LinearPMap.yosidaApproximation A lambda (x : X) -
              LinearPMap.yosidaApproximation A mu (x : X)‖)
        atTop (𝓝 (M * M * T * ‖LinearPMap.yosidaApproximation A lambda (x : X) - A x‖)) := by
    have htend_y := tendsto_yosidaApproximation_apply_atTop hres hbound hdense x
    exact ((tendsto_const_nhds.sub htend_y).norm).const_mul (M * M * T)
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
  have hcomp := norm_exp_smul_sub_exp_smul_apply_le_of_commute
    (LinearPMap.yosidaApproximation A lambda) (LinearPMap.yosidaApproximation A mu)
    (LinearPMap.yosidaApproximation_comm (hres lambda hlambda) (hres mu hmu))
    (fun s hs ↦ hexp lambda hlambda s hs) (fun s hs ↦ hexp mu hmu s hs) ht.1 (x : X)
  have hMM : 0 ≤ M * M := mul_self_nonneg M
  calc ‖exp (t • LinearPMap.yosidaApproximation A lambda) (x : X) -
          exp (t • LinearPMap.yosidaApproximation A mu) (x : X)‖
      ≤ M * M * t *
          ‖(LinearPMap.yosidaApproximation A lambda -
              LinearPMap.yosidaApproximation A mu) (x : X)‖ := hcomp
    _ = M * M * t *
          ‖LinearPMap.yosidaApproximation A lambda (x : X) -
            LinearPMap.yosidaApproximation A mu (x : X)‖ := by rw [sub_apply]
    _ ≤ M * M * T *
          ‖LinearPMap.yosidaApproximation A lambda (x : X) -
            LinearPMap.yosidaApproximation A mu (x : X)‖ := by
        gcongr; exact ht.2

/-- **Uniform-on-compacts Yosida limit comparison bound**: if `A` and `B` have eventually
commuting Yosida approximations bounded exponentially by `M` and `N`, converge pointwise at `t`
to `yosidaLimit`, and converge to `A x` and `B x` on `A.domain ⊓ B.domain`, then
`‖yosidaLimit A t x - yosidaLimit B t x‖ ≤ M * N * T * ‖A x - B x‖` for all `t ∈ [0, T]`. -/
theorem norm_yosidaLimit_sub_yosidaLimit_le_of_commute_on_compact [CompleteSpace X]
    {A B : X →ₗ.[ℝ] X} {M N : ℝ}
    (hexpA : ∀ᶠ lambda in atTop, ∀ s : ℝ, 0 ≤ s →
      ‖exp (s • LinearPMap.yosidaApproximation A lambda)‖ ≤ M)
    (hexpB : ∀ᶠ lambda in atTop, ∀ s : ℝ, 0 ≤ s →
      ‖exp (s • LinearPMap.yosidaApproximation B lambda)‖ ≤ N)
    (hcomm : ∀ᶠ lambda in atTop,
      Commute (LinearPMap.yosidaApproximation A lambda)
        (LinearPMap.yosidaApproximation B lambda))
    {x : X} {hxA : x ∈ A.domain} {hxB : x ∈ B.domain}
    (hyA : Tendsto (fun lambda : ℝ ↦ LinearPMap.yosidaApproximation A lambda x)
      atTop (𝓝 (A ⟨x, hxA⟩)))
    (hyB : Tendsto (fun lambda : ℝ ↦ LinearPMap.yosidaApproximation B lambda x)
      atTop (𝓝 (B ⟨x, hxB⟩)))
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (htendA : Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation A lambda) x)
      atTop (𝓝 (yosidaLimit A t x)))
    (htendB : Tendsto (fun lambda : ℝ ↦ exp (t • LinearPMap.yosidaApproximation B lambda) x)
      atTop (𝓝 (yosidaLimit B t x))) :
    ‖yosidaLimit A t x - yosidaLimit B t x‖ ≤ M * N * T * ‖A ⟨x, hxA⟩ - B ⟨x, hxB⟩‖ := by
  have hMN : 0 ≤ M * N := by
    obtain ⟨lam, hA, hB⟩ := (hexpA.and hexpB).exists
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hA 0 le_rfl)
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hB 0 le_rfl)
    exact mul_nonneg hM0 hN0
  have htend_lhs :
      Tendsto (fun lambda : ℝ ↦
          ‖exp (t • LinearPMap.yosidaApproximation A lambda) x -
            exp (t • LinearPMap.yosidaApproximation B lambda) x‖)
        atTop (𝓝 ‖yosidaLimit A t x - yosidaLimit B t x‖) :=
    (htendA.sub htendB).norm
  have htend_rhs :
      Tendsto (fun lambda : ℝ ↦
          M * N * T *
            ‖LinearPMap.yosidaApproximation A lambda x -
              LinearPMap.yosidaApproximation B lambda x‖)
        atTop (𝓝 (M * N * T * ‖A ⟨x, hxA⟩ - B ⟨x, hxB⟩‖)) :=
    ((hyA.sub hyB).norm).const_mul (M * N * T)
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [hexpA, hexpB, hcomm] with lambda hA hB hc
  have hcomp := norm_exp_smul_sub_exp_smul_apply_le_of_commute
    (LinearPMap.yosidaApproximation A lambda) (LinearPMap.yosidaApproximation B lambda)
    hc hA hB ht.1 x
  calc ‖exp (t • LinearPMap.yosidaApproximation A lambda) x -
          exp (t • LinearPMap.yosidaApproximation B lambda) x‖
      ≤ M * N * t *
          ‖(LinearPMap.yosidaApproximation A lambda -
              LinearPMap.yosidaApproximation B lambda) x‖ := hcomp
    _ = M * N * t *
          ‖LinearPMap.yosidaApproximation A lambda x -
            LinearPMap.yosidaApproximation B lambda x‖ := by rw [sub_apply]
    _ ≤ M * N * T *
          ‖LinearPMap.yosidaApproximation A lambda x -
            LinearPMap.yosidaApproximation B lambda x‖ := by
        gcongr; exact ht.2

/-- **Uniform-on-compacts commuting perturbation bound**: for any `C₀`-semigroup `S` with
growth bound `(ω, M)` and any bounded operator `B : X →L[ℝ] X` commuting with `S`
(`∀ t : ℝ≥0, B.comp (S t) = (S t).comp B`), on `t ∈ [0, T]` we have
`‖S.realOperator t (exp (t • B) x) - S.realOperator t x‖ ≤`
`M * Real.exp (max ω 0 * T + T * ‖B‖) * T * ‖B x‖`. -/
theorem norm_expShift_yosidaLimit_sub_le_on_compact [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    {B : X →L[ℝ] X} (hB : ∀ t : ℝ≥0, B.comp (S t) = (S t).comp B)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : X) :
    ‖S.realOperator t (exp (t • B) x) - S.realOperator t x‖ ≤
      M * Real.exp (max ω 0 * T + T * ‖B‖) * T * ‖B x‖ := by
  have hcomm : S.CommutesWith B := (S.commutesWith_iff B).mpr hB
  have hdiff : S.realOperator t (exp (t • B) x) - S.realOperator t x =
      (S.commPerturb B hcomm).realOperator t x - S.realOperator t x := by
    rw [S.commPerturb_realOperator_of_nonneg B hcomm ht.1, ContinuousLinearMap.comp_apply]
  have hdiff' : (S.commPerturb B hcomm).realOperator t x - S.realOperator t x =
      S.realOperator t (exp (t • B) x - x) := by
    rw [← hdiff, map_sub]
  rw [hdiff, hdiff', ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral]
  have hS : ‖S.realOperator t‖ ≤ M * Real.exp (max ω 0 * T) :=
    hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
  have hBbound : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖exp (u • B) (B x)‖ ≤ Real.exp (T * ‖B‖) * ‖B x‖ := fun u hu ↦ by
    have hnorm : ‖exp (u • B)‖ ≤ Real.exp (‖B‖ * ‖u‖) :=
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B u
    have hnorm' : ‖exp (u • B)‖ ≤ Real.exp (T * ‖B‖) := by
      refine hnorm.trans (Real.exp_le_exp.mpr ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm ‖B‖ u]
      exact mul_le_mul_of_nonneg_right (hu.2.trans ht.2) (norm_nonneg B)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm' (norm_nonneg (B x)))
  have hint : ‖∫ u in (0 : ℝ)..t, exp (u • B) (B x)‖ ≤
      Real.exp (T * ‖B‖) * ‖B x‖ * t := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun u : ℝ ↦ exp (u • B) (B x)) fun u hu ↦ by
        have hu' : u ∈ Set.Ioc 0 t := Set.uIoc_of_le ht.1 ▸ hu
        exact hBbound u ⟨le_of_lt hu'.1, hu'.2⟩
    simpa [sub_zero, abs_of_nonneg ht.1] using hle
  calc ‖S.realOperator t (∫ u in (0 : ℝ)..t, exp (u • B) (B x))‖
      ≤ ‖S.realOperator t‖ * ‖∫ u in (0 : ℝ)..t, exp (u • B) (B x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * Real.exp (max ω 0 * T)) * (Real.exp (T * ‖B‖) * ‖B x‖ * t) := by
        refine mul_le_mul hS hint (norm_nonneg _) ?_
        exact mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
    _ ≤ (M * Real.exp (max ω 0 * T)) * (Real.exp (T * ‖B‖) * ‖B x‖ * T) := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        · exact mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
    _ = M * Real.exp (max ω 0 * T + T * ‖B‖) * T * ‖B x‖ := by
        rw [Real.exp_add]; ring

/-- **Non-commuting uniform-on-compacts bounded Duhamel perturbation bound**: for any two bounded
operators `A B : X →L[ℝ] X` (not assumed to commute) whose exponentials satisfy `‖exp (s • A)‖ ≤ M`
and `‖exp (s • B)‖ ≤ N` on `[0, T]`, we have
`‖exp (t • A) x - exp (t • B) x‖ ≤ M * N * T * ‖A - B‖ * ‖x‖` for every `t ∈ [0, T]`. -/
theorem norm_exp_boundedPerturb_sub_le_on_compact [CompleteSpace X]
    {A B : X →L[ℝ] X} {M N T : ℝ}
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖exp (s • A)‖ ≤ M)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖exp (s • B)‖ ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : X) :
    ‖exp (t • A) x - exp (t • B) x‖ ≤ M * N * T * ‖A - B‖ * ‖x‖ := by
  let φ : ℝ → X := fun u ↦ exp ((t - u) • B) (exp (u • A) x)
  let ψ : ℝ → X := fun u ↦ exp ((t - u) • B) ((A - B) (exp (u • A) x))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt φ (ψ u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ exp ((t - v) • B))
        ((-1 : ℝ) • (exp ((t - u) • B) * B)) u := by
      have ht_sub : HasDerivAt (fun v : ℝ ↦ t - v) (-1 : ℝ) u := by
        simpa using (hasDerivAt_id u).const_sub t
      exact (hasDerivAt_exp_smul_const B (t - u)).scomp u ht_sub
    have h2 : HasDerivAt (fun v : ℝ ↦ exp (v • A) x) (A (exp (u • A) x)) u := by
      have hd := (hasDerivAt_exp_smul_const' A u).clm_apply (hasDerivAt_const u x)
      simpa using hd
    have hprod := h1.clm_apply h2
    have hder_eq : ((-1 : ℝ) • (exp ((t - u) • B) * B)) (exp (u • A) x) +
        exp ((t - u) • B) (A (exp (u • A) x)) = ψ u := by
      simp only [ψ, neg_one_smul, neg_apply, mul_apply_eq_comp, map_sub, sub_apply]
      abel
    exact hder_eq ▸ hprod
  have hcont : Continuous ψ := by
    have hF : Continuous fun u : ℝ ↦ exp ((t - u) • B) :=
      (differentiable_exp_smul_const (𝕂 := ℝ) B).continuous.comp
        (continuous_const.sub continuous_id)
    have hG : Continuous fun u : ℝ ↦ (A - B) (exp (u • A) x) :=
      (A - B).continuous.comp
        (((differentiable_exp_smul_const (𝕂 := ℝ) A).continuous).clm_apply continuous_const)
    exact hF.clm_apply hG
  have hint_eq : ∫ u in (0 : ℝ)..t, ψ u = φ t - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have hφ_sub : φ t - φ 0 = exp (t • A) x - exp (t • B) x := by
    simp only [φ, sub_self, zero_smul, exp_zero, one_apply_eq_self, sub_zero]
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) t, ‖ψ u‖ ≤ M * N * ‖A - B‖ * ‖x‖ := fun u hu ↦ by
    have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
    have htuT : t - u ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hA u huT)
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hB (t - u) htuT)
    calc ‖exp ((t - u) • B) ((A - B) (exp (u • A) x))‖
        ≤ ‖exp ((t - u) • B)‖ * ‖(A - B) (exp (u • A) x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * (‖A - B‖ * ‖exp (u • A) x‖) := by
          refine mul_le_mul (hB (t - u) htuT) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            hN0
      _ ≤ N * (‖A - B‖ * (‖exp (u • A)‖ * ‖x‖)) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * (‖A - B‖ * (M * ‖x‖)) := by gcongr; exact hA u huT
      _ = M * N * ‖A - B‖ * ‖x‖ := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := ψ) fun u hu ↦ by
      have hu' : u ∈ Set.Ioc 0 t := Set.uIoc_of_le ht.1 ▸ hu
      exact hbound u ⟨le_of_lt hu'.1, hu'.2⟩
  rw [hint_eq, hφ_sub, sub_zero, abs_of_nonneg ht.1] at hle
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hA t ht)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hB t ht)
  have hcoef : 0 ≤ M * N * ‖A - B‖ * ‖x‖ := by positivity
  calc ‖exp (t • A) x - exp (t • B) x‖
      ≤ M * N * ‖A - B‖ * ‖x‖ * t := hle
    _ ≤ M * N * ‖A - B‖ * ‖x‖ * T := mul_le_mul_of_nonneg_left ht.2 hcoef
    _ = M * N * T * ‖A - B‖ * ‖x‖ := by ring

end PerturbationBounds

/-! ### 6. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private lemma norm_sq_eucTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma norm_sq_toLp_eucTwo (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_eucTwo]
  simp

/-- Explicit bounded diagonal operator `diag (-1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def diagNegOneZero : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(x.ofLp 0), 0]
       map_add' := fun x y ↦ by
         ext i
         fin_cases i
         · simp; ring
         · simp
       map_smul' := fun c x ↦ by
         ext i
         fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    1
    fun x ↦ by
      change ‖(WithLp.toLp 2 ![-(x.ofLp 0), 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 ![-(x.ofLp 0), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        rw [norm_sq_toLp_eucTwo, norm_sq_eucTwo, neg_sq, zero_pow two_ne_zero, add_zero]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)

/-- Definitional evaluation formula for `diagNegOneZero`. -/
theorem diagNegOneZero_def (x : EuclideanSpace ℝ (Fin 2)) :
    diagNegOneZero x = WithLp.toLp 2 ![-(x.ofLp 0), 0] := rfl

/-- Unbounded partial linear operator view of `diagNegOneZero` with domain `⊤`. -/
@[expose]
def diagNegOneZeroOp : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (diagNegOneZero : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toPMap ⊤

/-- Definitional unfolding of `diagNegOneZeroOp`. -/
theorem diagNegOneZeroOp_def :
    diagNegOneZeroOp =
      (diagNegOneZero : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toPMap ⊤ := rfl

private def projSecondEucTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    ({ toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, x.ofLp 1]
       map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    1
    fun x ↦ by
      change ‖(WithLp.toLp 2 ![0, x.ofLp 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 ![0, x.ofLp 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        rw [norm_sq_toLp_eucTwo, norm_sq_eucTwo, zero_pow two_ne_zero, zero_add]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)

/-- **Comprehensive non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)`: `diagNegOneZeroOp` is
nonzero and m-dissipative, its Yosida limit semigroup `S` equals `t ↦ exp (t • diagNegOneZero)`,
`S` is intertwined by the nontrivial projection `projSecondEucTwo`, `yosidaLimitFixedPointSet` is
closed and strictly between `⊥` and `⊤` (containing `e₁` and excluding `e₀`), and the
rescaled-shift semigroup `(S.rescale 2).expShift (-1)` has growth bound `(1, 1)` with strict
exponential growth on `e₁`. -/
theorem yosidaLimit_diagNegOneZero_witness :
    ∃ (hA : IsMDissipative diagNegOneZeroOp)
      (hdense : Dense (diagNegOneZeroOp.domain : Set (EuclideanSpace ℝ (Fin 2))))
      (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      diagNegOneZeroOp ≠ 0 ∧
      (∀ t : ℝ≥0, hA.yosidaLimitSemigroup hdense t = exp ((t : ℝ) • diagNegOneZero)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), B x = WithLp.toLp 2 ![0, x.ofLp 1]) ∧
      B ≠ 0 ∧ B ≠ 1 ∧
      (∀ t : ℝ≥0, B.comp (hA.yosidaLimitSemigroup hdense t) =
        (hA.yosidaLimitSemigroup hdense t).comp B) ∧
      IsClosed (yosidaLimitFixedPointSet diagNegOneZeroOp) ∧
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ yosidaLimitFixedPointSet diagNegOneZeroOp ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ yosidaLimitFixedPointSet diagNegOneZeroOp ∧
      (((hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.rescale 2).expShift
          (-1)).HasGrowthBound 1 1 ∧
      ‖(((hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.rescale 2).expShift
          (-1)) 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = Real.exp 1 := by
  have hdiss : IsDissipative diagNegOneZeroOp := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro x
    change ⟪diagNegOneZero (x : EuclideanSpace ℝ (Fin 2)), (x : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [diagNegOneZero_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, mul_neg]
    linarith [mul_self_nonneg (x.1.ofLp 0)]
  have hsurj : Function.Surjective fun x : diagNegOneZeroOp.domain ↦
      (1 : ℝ) • (x : EuclideanSpace ℝ (Fin 2)) - diagNegOneZeroOp x := by
    intro y
    refine ⟨⟨WithLp.toLp 2 ![y.ofLp 0 / 2, y.ofLp 1], trivial⟩, ?_⟩
    ext i
    fin_cases i
    · change (1 : ℝ) * (y.ofLp 0 / 2) - (-(y.ofLp 0 / 2)) = y.ofLp 0
      ring
    · change (1 : ℝ) * y.ofLp 1 - 0 = y.ofLp 1
      ring
  have hA : IsMDissipative diagNegOneZeroOp := hdiss.isMDissipative one_pos hsurj
  have hdense : Dense (diagNegOneZeroOp.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [diagNegOneZeroOp]
  have hS_eq : (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup =
      StronglyContinuousSemigroup.ofBounded diagNegOneZero :=
    StronglyContinuousSemigroup.eq_of_generator_eq <| by
      rw [hA.yosidaLimitSemigroup_generator hdense,
        StronglyContinuousSemigroup.ofBounded_generator, diagNegOneZeroOp_def]
  have hS_exp : ∀ t : ℝ≥0,
      hA.yosidaLimitSemigroup hdense t = exp ((t : ℝ) • diagNegOneZero) := fun t ↦ by
    ext x
    rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply, hS_eq,
      StronglyContinuousSemigroup.ofBounded_apply_apply]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_apply : diagNegOneZero e₀ = (-1 : ℝ) • e₀ := by
    ext i
    fin_cases i <;> simp [e₀, diagNegOneZero_def]
  have he₁_apply : diagNegOneZero e₁ = 0 := by
    ext i
    fin_cases i <;> simp [e₁, diagNegOneZero_def]
  have hAne : diagNegOneZeroOp ≠ 0 := by
    intro h0
    have hval := LinearPMap.congr_fun h0
      (show e₀ ∈ diagNegOneZeroOp.domain by rw [diagNegOneZeroOp_def]; trivial)
      (show e₀ ∈ (0 : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2)).domain by
        simp)
    change diagNegOneZero e₀ = 0 at hval
    rw [he₀_apply, neg_one_smul, neg_eq_zero] at hval
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  have hBne0 : projSecondEucTwo ≠ 0 := by
    intro h0
    have hval := congrArg
      (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ f e₁) h0
    have h1 : projSecondEucTwo e₁ = e₁ := by
      ext i; fin_cases i <;> simp [projSecondEucTwo, e₁]
    rw [h1, zero_apply] at hval
    have hnorm : ‖e₁‖ = 1 := by simp [e₁]
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  have hBne1 : projSecondEucTwo ≠ 1 := by
    intro h1
    have hval := congrArg
      (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ f e₀) h1
    have h0' : projSecondEucTwo e₀ = 0 := by
      ext i; fin_cases i <;> simp [projSecondEucTwo, e₀]
    rw [h0', one_apply_eq_self] at hval
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    rw [← hval, norm_zero] at hnorm
    norm_num at hnorm
  have hBcomm : ∀ x : diagNegOneZeroOp.domain,
      ∃ hmem : projSecondEucTwo (x : EuclideanSpace ℝ (Fin 2)) ∈ diagNegOneZeroOp.domain,
        diagNegOneZeroOp ⟨projSecondEucTwo (x : EuclideanSpace ℝ (Fin 2)), hmem⟩ =
          projSecondEucTwo (diagNegOneZeroOp x) := fun x ↦ by
    refine ⟨trivial, ?_⟩
    ext i
    change (diagNegOneZero (projSecondEucTwo x.1)).ofLp i =
      (projSecondEucTwo (diagNegOneZero x.1)).ofLp i
    fin_cases i <;> simp [diagNegOneZero_def, projSecondEucTwo]
  have hinter := (yosidaLimitSemigroup_commutingBounded_intertwine hA hdense hBcomm).1
  have hclosed := (yosidaLimit_fixedPointSubspace_closed hA hdense).1
  have he₁_fix : e₁ ∈ yosidaLimitFixedPointSet diagNegOneZeroOp := by
    intro t ht
    have hev : (hA.yosidaLimitSemigroup hdense) t.toNNReal e₁ = e₁ := by
      rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply, hS_eq,
        StronglyContinuousSemigroup.ofBounded_apply_apply]
      exact ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [he₁_apply])
    have heq := hA.yosidaLimitSemigroup_apply hdense t.toNNReal e₁
    rw [Real.coe_toNNReal t ht] at heq
    exact heq.symm.trans hev
  have he₀_nfix : e₀ ∉ yosidaLimitFixedPointSet diagNegOneZeroOp := by
    intro hmem
    have h1 := hmem 1 zero_le_one
    have hev : (hA.yosidaLimitSemigroup hdense) 1 e₀ = yosidaLimit diagNegOneZeroOp 1 e₀ :=
      hA.yosidaLimitSemigroup_apply hdense 1 e₀
    rw [← hev, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply, hS_eq,
      StronglyContinuousSemigroup.ofBounded_apply_apply, NNReal.coe_one, one_smul] at h1
    have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul diagNegOneZero he₀_apply
    rw [hexp, ← Real.exp_eq_exp_ℝ] at h1
    have hnorm := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos (-1)).le] at hnorm
    have he0norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [he0norm, mul_one] at hnorm
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hres_gb :
      (((hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.rescale 2).expShift
          (-1)).HasGrowthBound 1 1 := by
    have hb0 : (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
      (hA.yosidaLimitSemigroup hdense).hasGrowthBound
    have hb2 : ((hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.rescale
        2).HasGrowthBound 0 1 := by
      simpa only [mul_zero] using hb0.rescale 2
    simpa only [zero_sub, neg_neg] using hb2.expShift (lambda := -1)
  have hstretch :
      ‖(((hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.rescale 2).expShift
          (-1)) 1 e₁‖ = Real.exp 1 := by
    simp only [StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.rescale_apply, hS_eq,
      StronglyContinuousSemigroup.ofBounded_apply_apply]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [he₁_apply]),
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he1norm : ‖e₁‖ = 1 := by simp [e₁]
    simp [he1norm]
  exact ⟨hA, hdense, projSecondEucTwo, hAne, hS_exp, fun _ ↦ rfl, hBne0, hBne1, hinter, hclosed,
    he₁_fix, he₀_nfix, hres_gb, hstretch⟩

end Witness

end Analysis.HilleYosidaGroupCStarInterop

end
