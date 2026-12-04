/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup

import PaperLib.Analysis.FractionalEvolution.KatoPower
import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Orbit.Algebra
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Fractional Powers of Real Nonnegative Self-Adjoint Operators and Analytic Smoothing

Real-Hilbert-space semigroup and fractional-power theory for a nonnegative self-adjoint unbounded
operator `A : H →ₗ.[ℝ] H`, avoiding complexification while establishing self-adjointness,
eigenfunction spectral calculus, closed convex cone invariance, backward-Euler approximation,
analytic smoothing, and a concrete `EuclideanSpace ℝ (Fin 2)` witness.

## Main declarations

* `FractionalEvolution.isDissipative_neg_of_nonneg`, `mem_resolventSet_neg_of_pos`,
  `norm_resolvent_neg_le`, `resolvent_neg_symm`, `isMDissipative_neg_of_nonneg`,
  `realSelfAdjointSemigroup`, `generator_realSelfAdjointSemigroup`,
  `realSelfAdjointSemigroup_symm`, `realSelfAdjointSemigroup_nonneg_inner`,
  `realSelfAdjointSemigroup_eq_of_generator`.
* `FractionalEvolution.realFracSemigroup`, `realFracPower`, `realFracSemigroup_symm`,
  `isSelfAdjoint_realFracPower`, `realFracPower_nonneg`, `realFracSemigroup_one`,
  `realFracPower_one`, `realSelfAdjointSemigroup_realFracPower`.
* `FractionalEvolution.domain_le_realFracPower_domain`, `mem_realFracPower_domain`,
  `realSelfAdjointSemigroup_eigen`, `realFracSemigroup_eigen`,
  `mem_realFracPower_domain_of_eigen`, `realFracPower_eigen`.
* `FractionalEvolution.realSelfAdjointSemigroup_mapsTo_cone`, `realFracSemigroup_mapsTo_cone`,
  `resolvent_realFracPower_mapsTo_cone`, `backwardEuler_realFracPower_mapsTo_cone`,
  `tendsto_backwardEuler_realFracPower`.
* `FractionalEvolution.realSelfAdjointSemigroup_mem_domain`, `realSelfAdjointSemigroup_comm_apply`,
  `mem_domain_realSelfAdjointSemigroup`, `norm_apply_realSelfAdjointSemigroup_le`,
  `mem_domain_apply_realSelfAdjointSemigroup`, `norm_apply_sq_realSelfAdjointSemigroup_le`,
  `applyRealSelfAdjointSemigroup`, `norm_applyRealSelfAdjointSemigroup_le`,
  `hasDerivAt_realSelfAdjointSemigroup_pos`, `hasDerivAt_applyRealSelfAdjointSemigroup_pos`,
  `continuousOn_applyRealSelfAdjointSemigroup`.
* `FractionalEvolution.exists_realFracPower_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory NormedSpace Set TauCeti.Semigroups
open scoped InnerProductSpace LinearPMap NNReal Topology

namespace FractionalEvolution

/-! ### 1. Nonnegative self-adjoint operators and canonical contraction semigroup -/

section DissipativeReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `A : H →ₗ.[ℝ] H` is nonnegative (`0 ≤ ⟪A u, u⟫_ℝ`), then `-A` is dissipative. -/
theorem isDissipative_neg_of_nonneg {A : H →ₗ.[ℝ] H}
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) : IsDissipative (-A) :=
  (isDissipative_iff_real_inner_nonpos (-A)).mpr fun u ↦ by
    simpa only [LinearPMap.neg_apply, inner_neg_left] using neg_nonpos.mpr (hA_nn u)

end DissipativeReal

section SelfAdjointSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem isSelfAdjoint_neg {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) : IsSelfAdjoint (-A) := by
  have hneg : (-1 : ℝ) • A = -A := by rw [LinearPMap.neg_smul, one_smul]
  rw [LinearPMap.isSelfAdjoint_def, ← hneg,
    LinearPMap.adjoint_smul A (by norm_num : (-1 : ℝ) ≠ 0), LinearPMap.isSelfAdjoint_def.mp hA]
  simp [hneg]

private theorem hasSum_exp_yosida_apply (T : H →ₗ.[ℝ] H) (lam t : ℝ) (f : H) :
    HasSum (fun k : ℕ ↦ (Real.exp (-(t * lam)) * (t * lam) ^ k / (k.factorial : ℝ)) •
        ((lam • LinearPMap.resolvent T lam) ^ k) f)
      (exp (t • LinearPMap.yosidaApproximation T lam) f) := by
  rw [exp_yosidaApproximation, NormedSpace.exp_real_smul_one, mul_apply_eq_comp, smul_apply,
    one_apply_eq_self]
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ •
      ((t * lam ^ 2) • LinearPMap.resolvent T lam) ^ k)
      (exp ((t * lam ^ 2) • LinearPMap.resolvent T lam)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t * lam ^ 2) • LinearPMap.resolvent T lam)
  refine (((ContinuousLinearMap.apply ℝ _ f).hasSum hexp).const_smul
    (Real.exp (-(t * lam)))).congr_fun fun k ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_smul]; congr 1
  rw [mul_pow, mul_pow, show (lam ^ 2) ^ k = lam ^ k * lam ^ k by rw [← pow_mul, two_mul, pow_add]]
  ring

/-- Every `lam > 0` lies in the resolvent set of `-A` for nonnegative self-adjoint `A`. -/
theorem mem_resolventSet_neg_of_pos {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ (-A).resolventSet :=
  (isSelfAdjoint_neg hA).mem_resolventSet_of_norm_le hlam
    (isDissipative_neg_of_nonneg hA_nn lam hlam)

/-- Sharp resolvent bound `‖R(lam, -A)‖ ≤ lam⁻¹` for nonnegative self-adjoint `A` and `lam > 0`. -/
theorem norm_resolvent_neg_le {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖LinearPMap.resolvent (-A) lam‖ ≤ lam⁻¹ :=
  (isSelfAdjoint_neg hA).norm_resolvent_le_of_norm_le hlam
    (isDissipative_neg_of_nonneg hA_nn lam hlam)

/-- Symmetry of the positive resolvent `R(lam, -A)` of a nonnegative self-adjoint operator `A`. -/
theorem resolvent_neg_symm {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {lam : ℝ} (hlam : 0 < lam) (x y : H) :
    ⟪LinearPMap.resolvent (-A) lam x, y⟫_ℝ = ⟪x, LinearPMap.resolvent (-A) lam y⟫_ℝ := by
  have hadj : (LinearPMap.resolvent (-A) lam).adjoint = LinearPMap.resolvent (-A) lam := by
    simpa only [RCLike.conj_to_real] using
      (isSelfAdjoint_neg hA).adjoint_resolvent (mem_resolventSet_neg_of_pos hA hA_nn hlam)
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

/-- For a nonnegative self-adjoint operator `A` on a real Hilbert space, `-A` is m-dissipative. -/
theorem isMDissipative_neg_of_nonneg {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) : IsMDissipative (-A) :=
  isMDissipative_of_forall_norm_resolvent_le
    (fun _ hlam ↦ mem_resolventSet_neg_of_pos hA hA_nn hlam)
    (fun _ hlam ↦ norm_resolvent_neg_le hA hA_nn hlam)

/-- Canonical real self-adjoint contraction semigroup generated by `-A` via the Yosida limit. -/
def realSelfAdjointSemigroup (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) : ContractionSemigroup H :=
  IsMDissipative.yosidaLimitSemigroup (isMDissipative_neg_of_nonneg hA hA_nn)
    (by rw [LinearPMap.neg_domain]; exact hA.dense_domain)

/-- Definitional unfolding of `realSelfAdjointSemigroup`. -/
theorem realSelfAdjointSemigroup_def (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) :
    realSelfAdjointSemigroup A hA hA_nn =
      IsMDissipative.yosidaLimitSemigroup (isMDissipative_neg_of_nonneg hA hA_nn)
        (by rw [LinearPMap.neg_domain]; exact hA.dense_domain) := by rfl

/-- The infinitesimal generator of `realSelfAdjointSemigroup A hA hA_nn` is `-A`. -/
@[simp] theorem generator_realSelfAdjointSemigroup (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) :
    (realSelfAdjointSemigroup A hA hA_nn).toStronglyContinuousSemigroup.generator = -A :=
  IsMDissipative.yosidaLimitSemigroup_generator (isMDissipative_neg_of_nonneg hA hA_nn) _

/-- Symmetry of `realSelfAdjointSemigroup A hA hA_nn t` for every `t : ℝ≥0`. -/
theorem realSelfAdjointSemigroup_symm (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) (t : ℝ≥0) (x y : H) :
    ⟪realSelfAdjointSemigroup A hA hA_nn t x, y⟫_ℝ =
      ⟪x, realSelfAdjointSemigroup A hA hA_nn t y⟫_ℝ := by
  have hlim : ∀ z : H, Tendsto
      (fun lam : ℝ ↦ exp ((t : ℝ) • LinearPMap.yosidaApproximation (-A) lam) z)
      atTop (𝓝 (realSelfAdjointSemigroup A hA hA_nn t z)) := fun z ↦
    IsMDissipative.tendsto_yosidaLimitSemigroup (isMDissipative_neg_of_nonneg hA hA_nn)
      (by rw [LinearPMap.neg_domain]; exact hA.dense_domain) t z
  refine tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto _).comp (hlim x))
    ((((continuous_const.inner continuous_id).tendsto _).comp (hlim y)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set R := lam • LinearPMap.resolvent (-A) lam
  have hR : ∀ u v, ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ := fun u v ↦ by
    simp only [R, smul_apply, real_inner_smul_left, real_inner_smul_right,
      resolvent_neg_symm hA hA_nn hlam]
  have hpow : ∀ k u v, ⟪(R ^ k) u, v⟫_ℝ = ⟪u, (R ^ k) v⟫_ℝ := fun k ↦ by
    induction k with
    | zero => intro _ _; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro u v
      rw [pow_succ', mul_apply_eq_comp, hR, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
  refine tendsto_nhds_unique
    ((innerSL ℝ x).hasSum (hasSum_exp_yosida_apply (-A) lam (t : ℝ) y)).tendsto_sum_nat
    ((((innerSL ℝ).flip y).hasSum
      (hasSum_exp_yosida_apply (-A) lam (t : ℝ) x)).tendsto_sum_nat.congr
      fun N ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left,
          real_inner_smul_right]
        exact congrArg (_ * ·) (hpow k x y))

/-- Positive semidefiniteness of `realSelfAdjointSemigroup A hA hA_nn t` for every `t : ℝ≥0`. -/
theorem realSelfAdjointSemigroup_nonneg_inner (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) (t : ℝ≥0) (x : H) :
    0 ≤ ⟪realSelfAdjointSemigroup A hA hA_nn t x, x⟫_ℝ := by
  have hadd := (realSelfAdjointSemigroup A hA hA_nn).toStronglyContinuousSemigroup.map_add_apply
    (t / 2) (t / 2) x
  rw [add_halves] at hadd
  change 0 ≤ ⟪(realSelfAdjointSemigroup A hA hA_nn).toStronglyContinuousSemigroup t x, x⟫_ℝ
  rw [hadd, ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    realSelfAdjointSemigroup_symm A hA hA_nn (t / 2)]
  exact real_inner_self_nonneg

/-- Uniqueness of `realSelfAdjointSemigroup` among contraction semigroups with generator `-A`. -/
theorem realSelfAdjointSemigroup_eq_of_generator (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.generator = -A) :
    S = realSelfAdjointSemigroup A hA hA_nn :=
  ContractionSemigroup.eq_of_generator_eq
    (hS.trans (generator_realSelfAdjointSemigroup A hA hA_nn).symm)

/-! ### 2. Fractional semigroup and fractional power `A^α` (`α ∈ (0, 1]`) -/

/-- Bochner-subordinated fractional contraction semigroup `t ↦ exp (-t A^α)` (`α ∈ Ioc 0 1`). -/
def realFracSemigroup (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ContractionSemigroup H :=
  (realSelfAdjointSemigroup A hA hA_nn).subordinate
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2)

/-- Definitional unfolding of `realFracSemigroup`. -/
theorem realFracSemigroup_def (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    realFracSemigroup A hA hA_nn hα =
      (realSelfAdjointSemigroup A hA hA_nn).subordinate
        (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2) := by rfl

/-- Pointwise Bochner-integral representation of `realFracSemigroup`. -/
@[simp, grind =] theorem realFracSemigroup_apply (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (t : ℝ≥0) (x : H) :
    realFracSemigroup A hA hA_nn hα t x =
      ∫ u : ℝ≥0, realSelfAdjointSemigroup A hA hA_nn u x ∂
        (TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) := by
  rw [realFracSemigroup_def, ContractionSemigroup.subordinate_apply_apply]

/-- Real fractional power `A^α` (`α ∈ Ioc 0 1`), defined as `-generator (realFracSemigroup)`. -/
def realFracPower (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    H →ₗ.[ℝ] H :=
  -(realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.generator

/-- Definitional unfolding of `realFracPower`. -/
theorem realFracPower_def (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    realFracPower A hA hA_nn hα =
      -(realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.generator := by rfl

/-- Negating `realFracPower` recovers the generator of `realFracSemigroup`. -/
@[simp, grind =] theorem neg_realFracPower (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    -(realFracPower A hA hA_nn hα) =
      (realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.generator := by
  rw [realFracPower_def, neg_neg]

/-- Domain equality for `realFracPower`. -/
@[simp, grind =] theorem realFracPower_domain (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (realFracPower A hA hA_nn hα).domain =
      (realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.domain := by
  rw [realFracPower_def, LinearPMap.neg_domain, StronglyContinuousSemigroup.generator_domain]

/-- Evaluation of `realFracPower` in terms of the generator of `realFracSemigroup`. -/
theorem realFracPower_apply (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (u : (realFracPower A hA hA_nn hα).domain) :
    realFracPower A hA hA_nn hα u =
      -(realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.generator
        ⟨(u : H), by
          rw [StronglyContinuousSemigroup.generator_domain, ← realFracPower_domain]; exact u.2⟩ :=
  (LinearPMap.congr_fun (realFracPower_def A hA hA_nn hα) u.2
    ((realFracPower_def A hA hA_nn hα) ▸ u.2)).trans (LinearPMap.neg_apply _ _)

/-- Symmetry of the subordinated fractional semigroup `realFracSemigroup A hA hA_nn hα t`. -/
theorem realFracSemigroup_symm (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (t : ℝ≥0) (x y : H) :
    ⟪realFracSemigroup A hA hA_nn hα t x, y⟫_ℝ =
      ⟪x, realFracSemigroup A hA hA_nn hα t y⟫_ℝ := by
  set S := realSelfAdjointSemigroup A hA hA_nn
  set μ := TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t
  rw [realFracSemigroup_apply, realFracSemigroup_apply,
    show ⟪∫ u : ℝ≥0, S u x ∂μ, y⟫_ℝ = ∫ u : ℝ≥0, ⟪S u x, y⟫_ℝ ∂μ by
      simpa only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
        (((innerSL ℝ).flip y).integral_comp_comm (S.integrable_orbit x μ)).symm,
    show ⟪x, ∫ u : ℝ≥0, S u y ∂μ⟫_ℝ = ∫ u : ℝ≥0, ⟪x, S u y⟫_ℝ ∂μ by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ x).integral_comp_comm (S.integrable_orbit y μ)).symm]
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    realSelfAdjointSemigroup_symm A hA hA_nn u x y)

/-- Self-adjointness of `realFracPower A hA hA_nn hα` for every `α ∈ Set.Ioc 0 1`. -/
theorem isSelfAdjoint_realFracPower (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsSelfAdjoint (realFracPower A hA hA_nn hα) := by
  set Sα := (realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup
  have hsym : (realFracPower A hA hA_nn hα).IsFormalAdjoint (realFracPower A hA hA_nn hα) := by
    intro u v
    have hlim : ∀ w : (realFracPower A hA hA_nn hα).domain,
        Tendsto (fun t : ℝ ↦ (1 / t) • ((w : H) - Sα.realOperator t (w : H)))
          (𝓝[>] 0) (𝓝 (realFracPower A hA hA_nn hα w)) := fun w ↦ by
      rw [realFracPower_apply]
      refine (Sα.generator_tendsto ⟨(w : H), (realFracPower_domain A hA hA_nn hα) ▸ w.2⟩).neg.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t _; rw [← smul_neg, neg_sub])
    refine tendsto_nhds_unique
      (((hlim u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := (v : H)))).congr' ?_)
      ((tendsto_const_nhds (x := (u : H))).inner (𝕜 := ℝ) (hlim v))
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]; congr 2
    simpa only [Sα, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      using realFracSemigroup_symm A hA hA_nn hα t.toNNReal (u : H) (v : H)
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym (μ := -1) fun f ↦ ?_
  have hR := LinearPMap.isResolventAt_resolvent
    ((realFracSemigroup A hA hA_nn hα).mem_resolventSet_generator one_pos)
  set u : H := LinearPMap.resolvent Sα.generator 1 f
  have hu_dom : u ∈ (realFracPower A hA hA_nn hα).domain := by
    rw [realFracPower_domain, ← Sα.generator_domain]; exact hR.mem_domain f
  refine ⟨⟨u, hu_dom⟩, ?_⟩
  change realFracPower A hA hA_nn hα ⟨u, hu_dom⟩ - (-1 : ℝ) • u = f
  have h1 := hR.smul_sub_apply f; rw [one_smul] at h1
  rw [realFracPower_apply, neg_smul, one_smul, sub_neg_eq_add, add_comm]
  simpa only [sub_eq_add_neg] using h1

/-- Nonnegativity `0 ≤ ⟪A^α u, u⟫_ℝ` of `realFracPower A hA hA_nn hα` on its domain. -/
theorem realFracPower_nonneg (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (u : (realFracPower A hA hA_nn hα).domain) :
    0 ≤ ⟪realFracPower A hA hA_nn hα u, (u : H)⟫_ℝ := by
  rw [realFracPower_apply, inner_neg_left]
  exact neg_nonneg.mpr ((realFracSemigroup A hA hA_nn hα).real_inner_generator_nonpos _)

/-- At `α = 1`, `realFracSemigroup` recovers `realSelfAdjointSemigroup`. -/
theorem realFracSemigroup_one (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) :
    realFracSemigroup A hA hA_nn (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) =
      realSelfAdjointSemigroup A hA hA_nn := by
  ext t x
  rw [realFracSemigroup_apply, show (fun s : ℝ ↦ s ^ (1 : ℝ)) = fun s ↦ s from funext Real.rpow_one,
    TauCeti.subordinatorMeasure_id, integral_dirac]

/-- At `α = 1`, `realFracPower` recovers `A`. -/
theorem realFracPower_one (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) :
    realFracPower A hA hA_nn (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) = A := by
  rw [realFracPower_def, realFracSemigroup_one, generator_realSelfAdjointSemigroup, neg_neg]

/-- `realSelfAdjointSemigroup` of `realFracPower A hA hA_nn hα` equals `realFracSemigroup`. -/
theorem realSelfAdjointSemigroup_realFracPower (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    realSelfAdjointSemigroup (realFracPower A hA hA_nn hα)
        (isSelfAdjoint_realFracPower A hA hA_nn hα) (realFracPower_nonneg A hA hA_nn hα) =
      realFracSemigroup A hA hA_nn hα :=
  (realSelfAdjointSemigroup_eq_of_generator _ _ _ (neg_realFracPower A hA hA_nn hα).symm).symm

/-! ### 3. Domain inclusion and eigenfunction transfer -/

/-- Domain inclusion `A.domain ≤ (realFracPower A hA hA_nn hα).domain`. -/
theorem domain_le_realFracPower_domain (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    A.domain ≤ (realFracPower A hA hA_nn hα).domain := fun _ hx ↦ by
  rw [realFracPower_domain, realFracSemigroup_def]
  refine (realSelfAdjointSemigroup A hA hA_nn).mem_subordinate_domain
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2) ?_
  rw [← StronglyContinuousSemigroup.generator_domain, generator_realSelfAdjointSemigroup,
    LinearPMap.neg_domain]; exact hx

/-- Every vector in `A.domain` belongs to `(realFracPower A hA hA_nn hα).domain`. -/
theorem mem_realFracPower_domain (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {φ : H} (hφ : φ ∈ A.domain) : φ ∈ (realFracPower A hA hA_nn hα).domain :=
  domain_le_realFracPower_domain A hA hA_nn hα hφ

/-- Eigenfunction evolution for `realSelfAdjointSemigroup`: `S t φ = exp (-t κ) • φ`. -/
theorem realSelfAdjointSemigroup_eigen (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {φ : H} (hφ : φ ∈ A.domain) {κ : ℝ}
    (hκ : A ⟨φ, hφ⟩ = κ • φ) (t : ℝ≥0) :
    realSelfAdjointSemigroup A hA hA_nn t φ = Real.exp (-(t : ℝ) * κ) • φ := by
  set S := (realSelfAdjointSemigroup A hA hA_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -A := generator_realSelfAdjointSemigroup A hA hA_nn
  have hφ_gen : φ ∈ S.generator.domain := by rw [hgen, LinearPMap.neg_domain]; exact hφ
  have hφ_dom : φ ∈ S.domain := by rw [← S.generator_domain]; exact hφ_gen
  have hSφ : S.generator ⟨φ, hφ_gen⟩ = (-κ) • φ := by
    rw [LinearPMap.congr_fun hgen hφ_gen hφ, LinearPMap.neg_apply, hκ, neg_smul]
  let g : ℝ → H := fun u ↦ Real.exp (u * κ) • S.realOperator u φ
  have hg_cont : ContinuousOn g (Icc 0 (t : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
      (S.continuous_realOperator_apply φ)).continuousOn
  have hg_deriv : ∀ s ∈ Ico (0 : ℝ) (t : ℝ), HasDerivWithinAt g 0 (Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (u * κ)) (κ * Real.exp (s * κ)) (Ici s) s :=
      ((((hasDerivAt_id s).mul_const κ).exp).hasDerivWithinAt (s := Ici s)).congr_deriv
        (by simp [mul_comm])
    have horb : HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u φ)
        ((-κ) • S.realOperator s φ) (Ici s) s := by
      have h := S.realOperator_hasDerivWithinAt_map_generator ⟨φ, hφ_dom⟩ hs.1
      rwa [hSφ, map_smul] at h
    refine (hexp.smul horb).congr_deriv ?_; rw [smul_smul, ← add_smul]; simp [mul_comm]
  have hzero := norm_image_sub_le_of_norm_deriv_right_le_segment (C := 0) hg_cont hg_deriv
    (fun _ _ ↦ by simp) (t : ℝ) (right_mem_Icc.mpr t.coe_nonneg)
  simp only [g, zero_mul, Real.exp_zero, one_smul, S.realOperator_zero_apply,
    S.realOperator_coe] at hzero
  have hres := congrArg (fun v : H ↦ Real.exp (-(t : ℝ) * κ) • v)
    (sub_eq_zero.mp (norm_le_zero_iff.mp hzero))
  rw [smul_smul, ← Real.exp_add, show -(t : ℝ) * κ + (t : ℝ) * κ = 0 by ring, Real.exp_zero,
    one_smul] at hres
  exact hres

/-- Eigenfunction evolution for `realFracSemigroup`: `S_α t φ = exp (-t κ^α) • φ`. -/
theorem realFracSemigroup_eigen (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {φ : H} (hφ : φ ∈ A.domain) {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ : A ⟨φ, hφ⟩ = κ • φ) (t : ℝ≥0) :
    realFracSemigroup A hA hA_nn hα t φ = Real.exp (-(t : ℝ) * κ ^ α) • φ := by
  rw [realFracSemigroup_apply,
    show (∫ u : ℝ≥0, realSelfAdjointSemigroup A hA hA_nn u φ ∂
        TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) =
        (∫ u : ℝ≥0, Real.exp (-(κ * (u : ℝ))) ∂
          TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) • φ by
      rw [← integral_smul_const]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [realSelfAdjointSemigroup_eigen A hA hA_nn hφ hκ u, mul_comm κ (u : ℝ),
        neg_mul],
    ← TauCeti.laplaceTransform_apply,
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2).laplaceTransform_subordinatorMeasure t hκ_nn,
    neg_mul]

private theorem tendsto_realFracSemigroup_quot_eigen (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {φ : H} (hφ : φ ∈ A.domain) {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ : A ⟨φ, hφ⟩ = κ • φ) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
        ((realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup.realOperator t φ - φ))
      (𝓝[>] 0) (𝓝 ((-(κ ^ α)) • φ)) := by
  refine (((Real.tendsto_exp_mul_sub_one_div (-(κ ^ α))).mono_left
    (nhdsGT_le_nhdsNE 0)).smul_const φ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    realFracSemigroup_eigen A hA hA_nn hα hφ hκ_nn hκ t.toNNReal, Real.coe_toNNReal t ht.le,
    show -t * κ ^ α = -(κ ^ α) * t by ring, smul_sub, smul_smul, ← sub_smul]
  congr 1; ring

/-- Every `κ`-eigenvector (`0 ≤ κ`) of `A` lies in `(realFracPower A hA hA_nn hα).domain`. -/
theorem mem_realFracPower_domain_of_eigen (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {φ : H} (hφ : φ ∈ A.domain) {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ : A ⟨φ, hφ⟩ = κ • φ) :
    φ ∈ (realFracPower A hA hA_nn hα).domain := by
  rw [realFracPower_domain, StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  exact ⟨(-(κ ^ α)) • φ, tendsto_realFracSemigroup_quot_eigen A hA hA_nn hα hφ hκ_nn hκ⟩

/-- Eigenfunction transfer to `realFracPower`: `A^α φ = (κ ^ α) • φ` for `0 ≤ κ`. -/
theorem realFracPower_eigen (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {φ : H} (hφ : φ ∈ A.domain) {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ : A ⟨φ, hφ⟩ = κ • φ) :
    realFracPower A hA hA_nn hα ⟨φ, mem_realFracPower_domain A hA hA_nn hα hφ⟩ = (κ ^ α) • φ := by
  set Sα := (realFracSemigroup A hA hA_nn hα).toStronglyContinuousSemigroup
  rw [realFracPower_apply,
    Sα.generator_eq_of_tendsto
      ((realFracPower_domain A hA hA_nn hα) ▸ mem_realFracPower_domain A hA hA_nn hα hφ)
      (tendsto_realFracSemigroup_quot_eigen A hA hA_nn hα hφ hκ_nn hκ),
    neg_smul, neg_neg]

/-! ### 4. Closed convex cone invariance and backward-Euler convergence -/

/-- Positive-resolvent invariance of a closed convex cone `K` implies invariance of
`realSelfAdjointSemigroup A hA hA_nn t` for all `t : ℝ≥0`. -/
theorem realSelfAdjointSemigroup_mapsTo_cone (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {K : ConvexCone ℝ H}
    (hKc : IsClosed (K : Set H))
    (hres : ∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K) :
    ∀ t : ℝ≥0, MapsTo (realSelfAdjointSemigroup A hA hA_nn t) K K := by
  set S := realSelfAdjointSemigroup A hA hA_nn
  have hiff := S.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
    S.hasGrowthBound hKc
  rw [generator_realSelfAdjointSemigroup A hA hA_nn, max_self] at hiff
  exact hiff.mpr fun _ hlam ↦ hres hlam

/-- Positive-resolvent invariance of a closed convex cone `K` implies invariance of
`realFracSemigroup A hA hA_nn hα t` for all `t : ℝ≥0` and `α ∈ Set.Ioc 0 1`. -/
theorem realFracSemigroup_mapsTo_cone (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {K : ConvexCone ℝ H} (hKc : IsClosed (K : Set H))
    (hres : ∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K) :
    ∀ t : ℝ≥0, MapsTo (realFracSemigroup A hA hA_nn hα t) K K := fun t x hx ↦ by
  rw [realFracSemigroup_apply, ← setIntegral_univ]
  exact integral_mem_closed_convexCone ⟨x, hx⟩ hKc
    ((realSelfAdjointSemigroup A hA hA_nn).integrable_orbit x _).integrableOn
    (Eventually.of_forall fun u ↦ realSelfAdjointSemigroup_mapsTo_cone A hA hA_nn hKc hres u hx)

/-- Positive-resolvent invariance of a closed convex cone `K` for `-A` transfers to `-A^α`. -/
theorem resolvent_realFracPower_mapsTo_cone (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {K : ConvexCone ℝ H} (hKc : IsClosed (K : Set H))
    (hres : ∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K)
    {lam : ℝ} (hlam : 0 < lam) :
    MapsTo (LinearPMap.resolvent (-(realFracPower A hA hA_nn hα)) lam) K K := by
  set Sα := realFracSemigroup A hA hA_nn hα
  rw [neg_realFracPower]
  exact Sα.toStronglyContinuousSemigroup.mapsTo_resolvent_convexCone_of_mapsTo Sα.hasGrowthBound
    hKc (realFracSemigroup_mapsTo_cone A hA hA_nn hα hKc hres) hlam

/-- Backward-Euler iterates `(((n / t) • R(n / t, -A^α)) ^ n)` preserve `K` for `0 < t`. -/
theorem backwardEuler_realFracPower_mapsTo_cone (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {K : ConvexCone ℝ H} (hKc : IsClosed (K : Set H))
    (hres : ∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    MapsTo ((((n : ℝ) / t) •
      LinearPMap.resolvent (-(realFracPower A hA hA_nn hα)) ((n : ℝ) / t)) ^ n) K K := by
  have hbridge := (realFracSemigroup A hA hA_nn hα).mapsTo_convexCone_and_tendsto_backwardEuler hKc
    (fun lam hlam ↦ by
      rw [← neg_realFracPower A hA hA_nn hα]
      exact resolvent_realFracPower_mapsTo_cone A hA hA_nn hα hKc hres hlam)
  rw [neg_realFracPower]; exact hbridge.2.1 n ht

/-- Strong Hille backward-Euler convergence to `realFracSemigroup A hA hA_nn hα t.toNNReal x`. -/
theorem tendsto_backwardEuler_realFracPower (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (x : H) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) / t) •
      LinearPMap.resolvent (-(realFracPower A hA hA_nn hα)) ((n : ℝ) / t)) ^ n) x)
      atTop (𝓝 (realFracSemigroup A hA hA_nn hα t.toNNReal x)) := by
  simpa only [neg_realFracPower, Real.coe_toNNReal t ht.le] using
    (realFracSemigroup A hA hA_nn hα).tendsto_backwardEuler_pos (Real.toNNReal_pos.mpr ht) x

/-! ### 5. Analytic smoothing estimates for real nonnegative self-adjoint operators -/

/-- `realSelfAdjointSemigroup B hB hB_nn t` maps `B.domain` into `B.domain`. -/
theorem realSelfAdjointSemigroup_mem_domain (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ≥0) {x : H} (hx : x ∈ B.domain) :
    realSelfAdjointSemigroup B hB hB_nn t x ∈ B.domain := by
  set S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hx' : x ∈ S.domain := by
    rw [← S.generator_domain, generator_realSelfAdjointSemigroup, LinearPMap.neg_domain]; exact hx
  have hmem := S.map_mem_domain t hx'
  rwa [← S.generator_domain, generator_realSelfAdjointSemigroup, LinearPMap.neg_domain] at hmem

/-- `B` commutes with `realSelfAdjointSemigroup B hB hB_nn t` on `B.domain`. -/
theorem realSelfAdjointSemigroup_comm_apply (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ≥0) {x : H} (hx : x ∈ B.domain) :
    B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        realSelfAdjointSemigroup_mem_domain B hB hB_nn t hx⟩ =
      realSelfAdjointSemigroup B hB hB_nn t (B ⟨x, hx⟩) := by
  set S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  have hx_gen : x ∈ S.generator.domain := by rw [hgen, LinearPMap.neg_domain]; exact hx
  have hx_dom : x ∈ S.domain := by rw [← S.generator_domain]; exact hx_gen
  have hcomm := S.generator_map t ⟨x, hx_dom⟩
  have hL : S.generator ⟨S t x, by rw [S.generator_domain]; exact S.map_mem_domain t hx_dom⟩ =
      -B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        realSelfAdjointSemigroup_mem_domain B hB hB_nn t hx⟩ := by
    have hmem : S t x ∈ B.domain := realSelfAdjointSemigroup_mem_domain B hB hB_nn t hx
    rw [LinearPMap.congr_fun hgen _ hmem, LinearPMap.neg_apply]; rfl
  have hR : S.generator ⟨x, hx_gen⟩ = -B ⟨x, hx⟩ := by
    rw [LinearPMap.congr_fun hgen hx_gen hx, LinearPMap.neg_apply]
  rw [hL, hR, map_neg] at hcomm; exact neg_inj.mp hcomm

private theorem norm_apply_realSelfAdjointSemigroup_le_of_mem_domainPow_two
    (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {t : ℝ≥0} (ht : 0 < t) {x : H}
    (hx : x ∈
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.generator.domainPow 2) :
    ∃ hxB : x ∈ B.domain,
      ‖B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        realSelfAdjointSemigroup_mem_domain B hB hB_nn t hxB⟩‖ ≤ (t : ℝ)⁻¹ * ‖x‖ := by
  set S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  obtain ⟨hx_gen, hSx_gen⟩ := LinearPMap.mem_domainPow_succ.mp hx
  rw [LinearPMap.domainPow_one] at hSx_gen
  have hxB : x ∈ B.domain := by rw [← LinearPMap.neg_domain B, ← hgen]; exact hx_gen
  have hx_dom : x ∈ S.domain := by rw [← S.generator_domain]; exact hx_gen
  set y : H := S.generator ⟨x, hx_gen⟩
  have hy_dom : y ∈ S.domain := by rw [← S.generator_domain]; exact hSx_gen
  let u : ℝ → H := fun s ↦ S.realOperator s x
  let v : ℝ → H := fun s ↦ S.realOperator s y
  have hu_mem : ∀ s : ℝ, u s ∈ B.domain := fun s ↦ by
    have hm := S.realOperator_mem_domain (s := s) hx_dom
    rwa [← S.generator_domain, hgen, LinearPMap.neg_domain] at hm
  have hv_mem : ∀ s : ℝ, v s ∈ B.domain := fun s ↦ by
    have hm := S.realOperator_mem_domain (s := s) hy_dom
    rwa [← S.generator_domain, hgen, LinearPMap.neg_domain] at hm
  have hBu_eq : ∀ s : ℝ, B ⟨u s, hu_mem s⟩ = -v s := fun s ↦ by
    have h1 := S.realOperator_generator_map (s := s) ⟨x, hx_dom⟩
    rw [LinearPMap.congr_fun hgen (S.generator_domain.symm ▸ S.realOperator_mem_domain hx_dom)
      (hu_mem s), LinearPMap.neg_apply] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hu_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt u (v s) s := fun {s} hs ↦ by
    have h := (S.realOperator_hasDerivWithinAt_Ici ⟨x, hx_dom⟩ hs.le).hasDerivAt (Ici_mem_nhds hs)
    rwa [S.realOperator_generator_map ⟨x, hx_dom⟩] at h
  have hv_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt v (-B ⟨v s, hv_mem s⟩) s := fun {s} hs ↦ by
    have h := (S.realOperator_hasDerivWithinAt_Ici ⟨y, hy_dom⟩ hs.le).hasDerivAt (Ici_mem_nhds hs)
    rwa [LinearPMap.congr_fun hgen (S.generator_domain.symm ▸ S.realOperator_mem_domain hy_dom)
      (hv_mem s), LinearPMap.neg_apply] at h
  let f : ℝ → ℝ := fun s ↦ ⟪u s, u s⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ -⟪u s, v s⟫_ℝ
  have hf_cont : Continuous f :=
    (S.continuous_realOperator_apply x).inner (S.continuous_realOperator_apply x)
  have hg_cont : Continuous g :=
    ((S.continuous_realOperator_apply x).inner (S.continuous_realOperator_apply y)).neg
  have hf_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt f (-2 * g s) s := fun {s} hs ↦
    ((hu_deriv hs).inner ℝ (hu_deriv hs)).congr_deriv (by
      dsimp only [g]; rw [real_inner_comm (v s) (u s)]; ring)
  have hg_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt g (-2 * ‖v s‖ ^ 2) s := fun {s} hs ↦ by
    refine ((hu_deriv hs).inner ℝ (hv_deriv hs)).neg.congr_deriv ?_
    have hsym_uv : ⟪u s, -B ⟨v s, hv_mem s⟩⟫_ℝ = ⟪v s, v s⟫_ℝ := by
      rw [inner_neg_right, ← hB.isFormalAdjoint ⟨u s, hu_mem s⟩ ⟨v s, hv_mem s⟩, hBu_eq s,
        inner_neg_left, neg_neg]
    rw [hsym_uv, real_inner_self_eq_norm_sq]; ring
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; rw [← inner_neg_right, ← hBu_eq s, real_inner_comm]; exact hB_nn ⟨u s, hu_mem s⟩
  have hv_anti : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → ‖v s₂‖ ≤ ‖v s₁‖ := fun {s₁ s₂} hs₁ hle ↦ by
    have hadd : v s₂ = S.realOperator (s₂ - s₁) (v s₁) := by
      dsimp only [v]
      rw [← S.realOperator_add_apply (s₂ - s₁) s₁ (sub_nonneg.mpr hle) hs₁, sub_add_cancel]
    rw [hadd, S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact (realSelfAdjointSemigroup B hB hB_nn).norm_apply_le _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have ht2_pos : (0 : ℝ) < (t : ℝ) / 2 := half_pos ht_pos
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f (fun s ↦ -2 * g s) ht2_pos
    hf_cont.continuousOn (fun s hs ↦ hf_deriv hs.1)
  obtain ⟨c', -, hgc⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ -2 * ‖v s‖ ^ 2) hc.2
    hg_cont.continuousOn (fun s hs ↦ hg_deriv (hc.1.trans hs.1))
  have hgc_le : g ((t : ℝ) / 2) ≤ g c := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (show (g ((t : ℝ) / 2) - g c) / ((t : ℝ) / 2 - c) ≤ 0 by
        rw [← hgc]; nlinarith [sq_nonneg ‖v c'‖]) (sub_pos.mpr hc.2).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hc.2).ne'] at hmul; linarith
  have hgt2_bound : (t : ℝ) * g ((t : ℝ) / 2) ≤ ‖x‖ ^ 2 := by
    have hf0 : f 0 = ‖x‖ ^ 2 := by
      dsimp only [f, u]; rw [S.realOperator_zero_apply, real_inner_self_eq_norm_sq]
    have hft2_nn : 0 ≤ f ((t : ℝ) / 2) := real_inner_self_nonneg
    have h := congrArg (· * ((t : ℝ) / 2 - 0)) hfc
    rw [sub_zero, div_mul_cancel₀ _ ht2_pos.ne'] at h; nlinarith
  obtain ⟨d, hd, hgd⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ -2 * ‖v s‖ ^ 2)
    (half_lt_self ht_pos) hg_cont.continuousOn (fun s hs ↦ hg_deriv (ht2_pos.trans hs.1))
  have hvt_bound : (t : ℝ) * ‖v (t : ℝ)‖ ^ 2 ≤ g ((t : ℝ) / 2) := by
    have hvd : ‖v (t : ℝ)‖ ^ 2 ≤ ‖v d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hv_anti (ht2_pos.trans hd.1).le hd.2.le) 2
    have h := congrArg (· * ((t : ℝ) - (t : ℝ) / 2)) hgd
    rw [div_mul_cancel₀ _ (sub_pos.mpr (half_lt_self ht_pos)).ne'] at h; nlinarith [hg_nn (t : ℝ)]
  have hsq : ((t : ℝ) * ‖v (t : ℝ)‖) ^ 2 ≤ ‖x‖ ^ 2 :=
    calc ((t : ℝ) * ‖v (t : ℝ)‖) ^ 2 = (t : ℝ) * ((t : ℝ) * ‖v (t : ℝ)‖ ^ 2) := by ring
      _ ≤ (t : ℝ) * g ((t : ℝ) / 2) := mul_le_mul_of_nonneg_left hvt_bound ht_pos.le
      _ ≤ ‖x‖ ^ 2 := hgt2_bound
  have hBt : B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
      realSelfAdjointSemigroup_mem_domain B hB hB_nn t hxB⟩ = -v (t : ℝ) := by
    have hut : u (t : ℝ) = realSelfAdjointSemigroup B hB hB_nn t x := by
      dsimp only [u]; rw [S.realOperator_coe]; rfl
    simpa only [← hBu_eq (t : ℝ)] using congrArg B (Subtype.ext hut.symm)
  refine ⟨hxB, ?_⟩
  rw [hBt, norm_neg, inv_mul_eq_div, le_div_iff₀' ht_pos]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) hsq

private theorem mem_domain_and_norm_apply_realSelfAdjointSemigroup
    (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {t : ℝ≥0} (ht : 0 < t) (x : H) :
    ∃ hmem : realSelfAdjointSemigroup B hB hB_nn t x ∈ B.domain,
      ‖B ⟨realSelfAdjointSemigroup B hB hB_nn t x, hmem⟩‖ ≤ (t : ℝ)⁻¹ * ‖x‖ := by
  set S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  obtain ⟨xs, hxs_mem, hxs_lim⟩ := mem_closure_iff_seq_limit.mp (S.dense_domainPow 2 x)
  have hxsB : ∀ n : ℕ, xs n ∈ B.domain := fun n ↦
    (norm_apply_realSelfAdjointSemigroup_le_of_mem_domainPow_two B hB hB_nn ht (hxs_mem n)).1
  let us : ℕ → H := fun n ↦ realSelfAdjointSemigroup B hB hB_nn t (xs n)
  let ys : ℕ → H := fun n ↦ B ⟨us n, realSelfAdjointSemigroup_mem_domain B hB hB_nn t (hxsB n)⟩
  have hyn_le : ∀ n : ℕ, ‖ys n‖ ≤ (t : ℝ)⁻¹ * ‖xs n‖ := fun n ↦
    (norm_apply_realSelfAdjointSemigroup_le_of_mem_domainPow_two B hB hB_nn ht (hxs_mem n)).2
  have hdiff_le : ∀ m n : ℕ, ‖ys m - ys n‖ ≤ (t : ℝ)⁻¹ * ‖xs m - xs n‖ := fun m n ↦ by
    obtain ⟨hsubB, hbd⟩ := norm_apply_realSelfAdjointSemigroup_le_of_mem_domainPow_two B hB hB_nn ht
      (Submodule.sub_mem _ (hxs_mem m) (hxs_mem n))
    have heq : ys m - ys n = B ⟨realSelfAdjointSemigroup B hB hB_nn t (xs m - xs n),
        realSelfAdjointSemigroup_mem_domain B hB hB_nn t hsubB⟩ := by
      rw [← LinearPMap.map_sub]; congr 1
      apply Subtype.ext; simp only [Submodule.coe_sub, us, map_sub]
    rwa [heq]
  have hy_cauchy : CauchySeq ys := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hxs_lim.cauchySeq (ε * (t : ℝ))
      (mul_pos hε (NNReal.coe_pos.mpr ht))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    calc ‖ys m - ys n‖ ≤ (t : ℝ)⁻¹ * ‖xs m - xs n‖ := hdiff_le m n
      _ < (t : ℝ)⁻¹ * (ε * (t : ℝ)) := by gcongr; simpa only [dist_eq_norm] using hN m hm n hn
      _ = ε := by field_simp
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hu_lim : Tendsto us atTop (𝓝 (realSelfAdjointSemigroup B hB hB_nn t x)) :=
    ((realSelfAdjointSemigroup B hB hB_nn t).continuous.tendsto x).comp hxs_lim
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff B).mp <|
    hB.isClosed.mem_of_tendsto (hu_lim.prodMk_nhds hy_lim)
      (Eventually.of_forall fun n ↦
        B.mem_graph ⟨us n, realSelfAdjointSemigroup_mem_domain B hB hB_nn t (hxsB n)⟩)
  dsimp only at hz1 hz2
  refine ⟨hz1 ▸ z.2, ?_⟩
  rw [(congrArg B (Subtype.ext hz1.symm)).trans hz2]
  exact le_of_tendsto_of_tendsto hy_lim.norm (hxs_lim.norm.const_mul (t : ℝ)⁻¹)
    (Eventually.of_forall hyn_le)

/-- **Analytic smoothing domain membership**: `S t x ∈ B.domain` for all `0 < t` and `x : H`. -/
theorem mem_domain_realSelfAdjointSemigroup (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ≥0} (ht : 0 < t) (x : H) :
    realSelfAdjointSemigroup B hB hB_nn t x ∈ B.domain :=
  (mem_domain_and_norm_apply_realSelfAdjointSemigroup B hB hB_nn ht x).1

/-- **Analytic smoothing estimate**: `‖B (S t x)‖ ≤ t⁻¹ * ‖x‖` for all `0 < t` and `x : H`. -/
theorem norm_apply_realSelfAdjointSemigroup_le (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ≥0} (ht : 0 < t) (x : H) :
    ‖B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn ht x⟩‖ ≤ (t : ℝ)⁻¹ * ‖x‖ :=
  (mem_domain_and_norm_apply_realSelfAdjointSemigroup B hB hB_nn ht x).2

private theorem apply_realSelfAdjointSemigroup_half (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ≥0} (ht : 0 < t) (x : H) :
    B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn ht x⟩ =
      realSelfAdjointSemigroup B hB hB_nn (t / 2)
        (B ⟨realSelfAdjointSemigroup B hB hB_nn (t / 2) x,
          mem_domain_realSelfAdjointSemigroup B hB hB_nn (half_pos ht) x⟩) := by
  have hadd := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.map_add_apply
    (t / 2) (t / 2) x
  rw [add_halves] at hadd
  exact (congrArg B (Subtype.ext hadd)).trans
    (realSelfAdjointSemigroup_comm_apply B hB hB_nn (t / 2)
      (mem_domain_realSelfAdjointSemigroup B hB hB_nn (half_pos ht) x))

/-- **Second-order analytic smoothing domain membership**: `B (S t x) ∈ B.domain` for `0 < t`. -/
theorem mem_domain_apply_realSelfAdjointSemigroup (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ≥0} (ht : 0 < t) (x : H) :
    B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn ht x⟩ ∈ B.domain := by
  rw [apply_realSelfAdjointSemigroup_half B hB hB_nn ht x]
  exact mem_domain_realSelfAdjointSemigroup B hB hB_nn (half_pos ht) _

/-- **Second-order analytic smoothing estimate**: `‖B (B (S t x))‖ ≤ 4 * t⁻¹ ^ 2 * ‖x‖`. -/
theorem norm_apply_sq_realSelfAdjointSemigroup_le (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ≥0} (ht : 0 < t) (x : H) :
    ‖B ⟨B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
          mem_domain_realSelfAdjointSemigroup B hB hB_nn ht x⟩,
        mem_domain_apply_realSelfAdjointSemigroup B hB hB_nn ht x⟩‖ ≤ 4 * (t : ℝ)⁻¹ ^ 2 * ‖x‖ := by
  have hs : (0 : ℝ≥0) < t / 2 := half_pos ht
  set z : H := B ⟨realSelfAdjointSemigroup B hB hB_nn (t / 2) x,
    mem_domain_realSelfAdjointSemigroup B hB hB_nn hs x⟩
  have hsub : (⟨B ⟨realSelfAdjointSemigroup B hB hB_nn t x,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn ht x⟩,
      mem_domain_apply_realSelfAdjointSemigroup B hB hB_nn ht x⟩ : B.domain) =
      ⟨realSelfAdjointSemigroup B hB hB_nn (t / 2) z,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn hs z⟩ :=
    Subtype.ext (apply_realSelfAdjointSemigroup_half B hB hB_nn ht x)
  rw [hsub]
  calc ‖B ⟨realSelfAdjointSemigroup B hB hB_nn (t / 2) z,
          mem_domain_realSelfAdjointSemigroup B hB hB_nn hs z⟩‖
      ≤ ((t / 2 : ℝ≥0) : ℝ)⁻¹ * ‖z‖ := norm_apply_realSelfAdjointSemigroup_le B hB hB_nn hs z
    _ ≤ ((t / 2 : ℝ≥0) : ℝ)⁻¹ * (((t / 2 : ℝ≥0) : ℝ)⁻¹ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_realSelfAdjointSemigroup_le B hB hB_nn hs x)
          (inv_nonneg.mpr (t / 2 : ℝ≥0).coe_nonneg)
    _ = 4 * (t : ℝ)⁻¹ ^ 2 * ‖x‖ := by simp only [NNReal.coe_div, NNReal.coe_ofNat]; ring

/-- Totalized wrapper for `B (S t.toNNReal x)`, taking the value `0` for `t ≤ 0`. -/
def applyRealSelfAdjointSemigroup (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ) (x : H) : H :=
  if ht : 0 < t then
    B ⟨realSelfAdjointSemigroup B hB hB_nn t.toNNReal x,
      mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht) x⟩
  else 0

/-- Definitional unfolding of `applyRealSelfAdjointSemigroup`. -/
theorem applyRealSelfAdjointSemigroup_def (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ) (x : H) :
    applyRealSelfAdjointSemigroup B hB hB_nn t x =
      if ht : 0 < t then
        B ⟨realSelfAdjointSemigroup B hB hB_nn t.toNNReal x,
          mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht) x⟩
      else 0 := by rfl

/-- Evaluation of `applyRealSelfAdjointSemigroup` at positive times. -/
@[simp, grind =] theorem applyRealSelfAdjointSemigroup_of_pos (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ}
    (ht : 0 < t) (x : H) : applyRealSelfAdjointSemigroup B hB hB_nn t x =
      B ⟨realSelfAdjointSemigroup B hB hB_nn t.toNNReal x,
        mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht) x⟩ := by
  rw [applyRealSelfAdjointSemigroup_def, dite_eq_left ht]

/-- Evaluation of `applyRealSelfAdjointSemigroup` at nonpositive times. -/
@[simp, grind =] theorem applyRealSelfAdjointSemigroup_of_nonpos (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {t : ℝ} (ht : t ≤ 0) (x : H) : applyRealSelfAdjointSemigroup B hB hB_nn t x = 0 := by
  rw [applyRealSelfAdjointSemigroup_def, dite_eq_right (not_lt.mpr ht)]

/-- Analytic smoothing bound: `‖applyRealSelfAdjointSemigroup B hB hB_nn t x‖ ≤ t⁻¹ * ‖x‖`. -/
theorem norm_applyRealSelfAdjointSemigroup_le (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ} (ht : 0 < t) (x : H) :
    ‖applyRealSelfAdjointSemigroup B hB hB_nn t x‖ ≤ t⁻¹ * ‖x‖ := by
  rw [applyRealSelfAdjointSemigroup_of_pos B hB hB_nn ht x]
  simpa only [Real.coe_toNNReal t ht.le] using
    norm_apply_realSelfAdjointSemigroup_le B hB hB_nn (Real.toNNReal_pos.mpr ht) x

/-- Differentiability of `s ↦ realSelfAdjointSemigroup B hB hB_nn s.toNNReal x` at `t > 0`. -/
theorem hasDerivAt_realSelfAdjointSemigroup_pos (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ} (ht : 0 < t) (x : H) :
    HasDerivAt (fun s : ℝ ↦ realSelfAdjointSemigroup B hB hB_nn s.toNNReal x)
      (-(applyRealSelfAdjointSemigroup B hB hB_nn t x)) t := by
  set S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  let t₀ : ℝ := t / 2; have ht₀ : 0 < t₀ := half_pos ht
  have ht_sub : 0 < t - t₀ := sub_pos.mpr (half_lt_self ht)
  let y : H := realSelfAdjointSemigroup B hB hB_nn t₀.toNNReal x
  have hy_dom : y ∈ S.domain := by
    rw [← S.generator_domain, hgen, LinearPMap.neg_domain]
    exact mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht₀) x
  have hcomp : HasDerivAt (fun s : ℝ ↦ S.realOperator (s - t₀) y)
      (S.generator ⟨S.realOperator (t - t₀) y,
        S.generator_domain.symm ▸ S.realOperator_mem_domain hy_dom⟩) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      ((S.realOperator_hasDerivWithinAt_Ici ⟨y, hy_dom⟩ ht_sub.le).hasDerivAt
        (Ici_mem_nhds ht_sub)).scomp t ((hasDerivAt_id t).sub_const t₀)
  have heq : (fun s : ℝ ↦ realSelfAdjointSemigroup B hB hB_nn s.toNNReal x) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ S.realOperator (s - t₀) y) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s (hs : t₀ < s)
    have hs_add : (s - t₀).toNNReal + t₀.toNNReal = s.toNNReal := by
      ext; simp only [NNReal.coe_add, Real.coe_toNNReal _ (sub_pos.mpr hs).le,
        Real.coe_toNNReal _ ht₀.le, Real.coe_toNNReal _ (ht₀.trans hs).le, sub_add_cancel]
    rw [S.realOperator_def, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← hs_add, S.map_add_apply]; rfl
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hm : S.realOperator (t - t₀) y ∈ S.generator.domain :=
    S.generator_domain.symm ▸ S.realOperator_mem_domain hy_dom
  have hmB : S.realOperator (t - t₀) y ∈ B.domain := by
    rw [← LinearPMap.neg_domain B, ← hgen]; exact hm
  rw [LinearPMap.congr_fun hgen hm hmB, LinearPMap.neg_apply,
    applyRealSelfAdjointSemigroup_of_pos B hB hB_nn ht x]
  exact congrArg (-B ·) (Subtype.ext heq.eq_of_nhds.symm)

/-- Differentiability of `s ↦ applyRealSelfAdjointSemigroup B hB hB_nn s x` at `t > 0`. -/
theorem hasDerivAt_applyRealSelfAdjointSemigroup_pos (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {t : ℝ} (ht : 0 < t) (x : H) :
    HasDerivAt (fun s : ℝ ↦ applyRealSelfAdjointSemigroup B hB hB_nn s x)
      (-(B ⟨B ⟨realSelfAdjointSemigroup B hB hB_nn t.toNNReal x,
          mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht) x⟩,
        mem_domain_apply_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht) x⟩)) t := by
  let t₀ : ℝ := t / 2; have ht₀ : 0 < t₀ := half_pos ht
  have ht_sub : 0 < t - t₀ := sub_pos.mpr (half_lt_self ht)
  have hmem_t₀ := mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr ht₀) x
  let z : H := B ⟨realSelfAdjointSemigroup B hB hB_nn t₀.toNNReal x, hmem_t₀⟩
  have hcomp : HasDerivAt (fun s : ℝ ↦ realSelfAdjointSemigroup B hB hB_nn (s - t₀).toNNReal z)
      (-(applyRealSelfAdjointSemigroup B hB hB_nn (t - t₀) z)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hasDerivAt_realSelfAdjointSemigroup_pos B hB hB_nn ht_sub z).scomp t
        ((hasDerivAt_id t).sub_const t₀)
  have heq : (fun s : ℝ ↦ applyRealSelfAdjointSemigroup B hB hB_nn s x) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ realSelfAdjointSemigroup B hB hB_nn (s - t₀).toNNReal z) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s (hs : t₀ < s)
    have hs_pos : 0 < s := ht₀.trans hs
    have hs_add : (s - t₀).toNNReal + t₀.toNNReal = s.toNNReal := by
      ext; simp only [NNReal.coe_add, Real.coe_toNNReal _ (sub_pos.mpr hs).le,
        Real.coe_toNNReal _ ht₀.le, Real.coe_toNNReal _ hs_pos.le, sub_add_cancel]
    have hSs : realSelfAdjointSemigroup B hB hB_nn s.toNNReal x =
        realSelfAdjointSemigroup B hB hB_nn (s - t₀).toNNReal
          (realSelfAdjointSemigroup B hB hB_nn t₀.toNNReal x) := by
      rw [← hs_add, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        StronglyContinuousSemigroup.map_add_apply]; rfl
    rw [applyRealSelfAdjointSemigroup_of_pos B hB hB_nn hs_pos x]
    exact (congrArg B (Subtype.ext hSs)).trans
      (realSelfAdjointSemigroup_comm_apply B hB hB_nn (s - t₀).toNNReal hmem_t₀)
  have hval := heq.eq_of_nhds
  rw [applyRealSelfAdjointSemigroup_of_pos B hB hB_nn ht x] at hval
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [applyRealSelfAdjointSemigroup_of_pos B hB hB_nn ht_sub z]
  exact congrArg (-B ·) (Subtype.ext hval.symm)

/-- Continuity of `t ↦ applyRealSelfAdjointSemigroup B hB hB_nn t x` on `Set.Ioi 0`. -/
theorem continuousOn_applyRealSelfAdjointSemigroup (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (x : H) :
    ContinuousOn (fun t : ℝ ↦ applyRealSelfAdjointSemigroup B hB hB_nn t x) (Ioi 0) :=
  fun _ ht ↦
    (hasDerivAt_applyRealSelfAdjointSemigroup_pos B hB hB_nn ht x).continuousAt.continuousWithinAt

end SelfAdjointSemigroup

/-! ### 6. Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: diagonal `(0, 2)` is self-adjoint
and nonnegative, `A^α` has exact eigenvalues `0` and `2 ^ α`, the closed positive-orthant cone `K`
is invariant under `realFracSemigroup` (while `-e₁ ↦ ∉ K`), and the smoothing bound holds. -/
theorem exists_realFracPower_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : IsSelfAdjoint A)
      (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
      (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))),
      IsClosed (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K) ∧
      ∃ (he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ A.domain)
        (he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ A.domain),
        (∀ {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1),
          realFracPower A hA hA_nn hα
              ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
                mem_realFracPower_domain A hA hA_nn hα he₀⟩ = 0 ∧
          realFracPower A hA hA_nn hα
              ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
                mem_realFracPower_domain A hA hA_nn hα he₁⟩ =
            ((2 : ℝ) ^ α) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
          realFracSemigroup A hA hA_nn hα 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ K ∧
          realFracSemigroup A hA hA_nn hα 1 (-(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ∉ K) ∧
        ‖applyRealSelfAdjointSemigroup A hA hA_nn 1
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ≤ 1 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Tlin : E2 →ₗ[ℝ] E2 :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 2 * v i)
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · change (0 : ℝ) = 0 + 0; ring
        · change 2 * (u 1 + v 1) = 2 * u 1 + 2 * v 1; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · change (0 : ℝ) = c * 0; ring
        · change 2 * (c * v 1) = c * (2 * v 1); ring }
  let T : E2 →L[ℝ] E2 := LinearMap.mkContinuous Tlin 2 fun v ↦
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp [Tlin, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0)]
  have hT_inner : ∀ u v : E2, ⟪T u, v⟫_ℝ = 2 * u 1 * v 1 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [T, Tlin, dotProduct, Fin.sum_univ_two]; ring
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hT_inner, real_inner_comm, hT_inner]; ring
  let A : E2 →ₗ.[ℝ] E2 := (T : E2 →ₗ[ℝ] E2).toPMap ⊤
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_toPMap_top hT_sa
  have hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : E2)⟫_ℝ := fun u ↦ by
    change 0 ≤ ⟪T (u : E2), (u : E2)⟫_ℝ; rw [hT_inner]; nlinarith [sq_nonneg ((u : E2) 1)]
  let K : ConvexCone ℝ E2 :=
    { carrier := {v : E2 | ∀ i : Fin 2, 0 ≤ v i}
      smul_mem' := fun _ hc _ hv i ↦ mul_nonneg hc.le (hv i)
      add_mem' := fun _ hu _ hv i ↦ add_nonneg (hu i) (hv i) }
  have hKc : IsClosed (K : Set E2) := by
    rw [show (K : Set E2) = ⋂ i : Fin 2, {v : E2 | (0 : ℝ) ≤ v i} by ext v; simp [K]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hres : ∀ {lam : ℝ}, 0 < lam → MapsTo (LinearPMap.resolvent (-A) lam) K K := by
    intro lam hlam v hv
    let w : E2 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then lam⁻¹ * v 0 else (lam + 2)⁻¹ * v 1
    have hw_eq : lam • w - (-A) ⟨w, trivial⟩ = v := by
      ext i; fin_cases i
      · change lam * (lam⁻¹ * v 0) - (-0) = v 0
        rw [neg_zero, sub_zero, mul_inv_cancel_left₀ hlam.ne']
      · have h2 : lam + 2 ≠ 0 := by linarith
        change lam * ((lam + 2)⁻¹ * v 1) - (-(2 * ((lam + 2)⁻¹ * v 1))) = v 1; field_simp [h2]; ring
    rw [show LinearPMap.resolvent (-A) lam v = w by
      rw [← hw_eq]
      exact LinearPMap.resolvent_smul_sub_apply (mem_resolventSet_neg_of_pos hA hA_nn hlam)
        ⟨w, trivial⟩]
    intro i; fin_cases i
    · change 0 ≤ lam⁻¹ * v 0; exact mul_nonneg (inv_nonneg.mpr hlam.le) (hv 0)
    · change 0 ≤ (lam + 2)⁻¹ * v 1; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (hv 1)
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hAe₀ : A ⟨e₀, trivial⟩ = (0 : ℝ) • e₀ := by ext i; fin_cases i <;> simp [A, T, Tlin, e₀]
  have hAe₁ : A ⟨e₁, trivial⟩ = (2 : ℝ) • e₁ := by
    ext i; fin_cases i
    · change (0 : ℝ) = 2 * e₁ 0; simp [e₁]
    · change 2 * e₁ 1 = 2 * e₁ 1; rfl
  refine ⟨A, hA, hA_nn, K, hKc, hres, trivial, trivial, fun {α} hα ↦ ?_, ?_⟩
  · refine ⟨by
        rw [realFracPower_eigen A hA hA_nn hα trivial le_rfl hAe₀, Real.zero_rpow hα.1.ne',
          zero_smul],
      realFracPower_eigen A hA hA_nn hα trivial (by norm_num) hAe₁,
      realFracSemigroup_mapsTo_cone A hA hA_nn hα hKc hres 1 (fun i ↦ by fin_cases i <;> simp), ?_⟩
    intro hmem
    have h1 : (0 : ℝ) ≤ (realFracSemigroup A hA hA_nn hα 1 (-e₁)) 1 := hmem 1
    rw [map_neg, realFracSemigroup_eigen A hA hA_nn hα trivial (by norm_num) hAe₁ 1] at h1
    have h1' : (0 : ℝ) ≤ -(Real.exp (-(1 : ℝ) * (2 : ℝ) ^ α) * e₁ 1) := h1
    rw [show e₁ 1 = 1 by simp [e₁], mul_one] at h1'
    linarith [Real.exp_pos (-(1 : ℝ) * (2 : ℝ) ^ α)]
  · have hbd := norm_applyRealSelfAdjointSemigroup_le A hA hA_nn zero_lt_one e₁
    rw [inv_one, one_mul,
      show ‖e₁‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]] at hbd
    exact hbd

end Witness

end FractionalEvolution
end
end
