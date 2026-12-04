/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ControlLyapunov.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Penalty Convexification and Gramian Strong Convexity for CLF Policy Optimization

This module establishes the convex-analytic and measure-theoretic theorems underlying
penalty-based learning of Control Lyapunov Function (CLF) controllers:

- Hinge penalty `PaperLib.Optimization.posHingePenalty` (`H(y) = max y 0`), with convexity,
  nonnegativity, positive homogeneity, and Lipschitz continuity.
- Linear-in-parameters policy evaluation `PaperLib.Optimization.policyEval` and empirical $L^2$
  Gramian quadratic form `PaperLib.Optimization.gramianQuadForm` over compact regular-interior
  domains `S`.
- Strict positive definiteness of the empirical Gramian
  (`PaperLib.Optimization.exists_pos_gramian_lower_bound`) and global `StrongConvexOn`
  (`PaperLib.Optimization.strongConvexOn_gramianQuadForm`) whenever the feature functions are
  continuous and linearly independent on `C(S, U)`.
- Global convexity of the expected hinge dissipation penalty
  (`PaperLib.Optimization.convexOn_expectedHingePenalty`), global strong convexity of the penalized
  CLF objective `PaperLib.Optimization.expectedPenaltyLoss` for all `λ ≥ 0`
  (`PaperLib.Optimization.strongConvexOn_expectedPenaltyLoss`), and exact penalty threshold
  existence making a realizable min-norm parameter `θ*` the unique global minimizer for all
  `λ > λ̄` (`PaperLib.Optimization.exists_threshold_unique_globalMin_expectedPenaltyLoss`).

## Main definitions

- `PaperLib.Optimization.posHingePenalty`, `PaperLib.Optimization.policyEval`,
  `PaperLib.Optimization.gramianQuadForm`, `PaperLib.Optimization.expectedHingePenalty`,
  `PaperLib.Optimization.expectedPenaltyLoss`.

## Main results

- `PaperLib.Optimization.posHingePenalty_nonneg`,
  `PaperLib.Optimization.posHingePenalty_eq_zero_iff`,
  `PaperLib.Optimization.convexOn_posHingePenalty`,
  `PaperLib.Optimization.lipschitzWith_posHingePenalty`.
- `PaperLib.Optimization.exists_pos_gramian_lower_bound`,
  `PaperLib.Optimization.strongConvexOn_gramianQuadForm`.
- `PaperLib.Optimization.convexOn_expectedHingePenalty_of_integrable`,
  `PaperLib.Optimization.convexOn_expectedHingePenalty`,
  `PaperLib.Optimization.strongConvexOn_expectedPenaltyLoss`,
  `PaperLib.Optimization.exists_threshold_unique_globalMin_expectedPenaltyLoss_univ`,
  `PaperLib.Optimization.exists_threshold_unique_globalMin_expectedPenaltyLoss`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN: 978-0-521-83378-3, DOI: 10.1017/cbo9780511804441.
- W. M. Haddad and V. Chellaboina, *Nonlinear Dynamical Systems and Control*,
  Princeton University Press, 2008, ISBN: 9781400841042, DOI: 10.1515/9781400841042.
- J.-P. Vial, *Strong convexity of sets and functions*, Journal of Mathematical Economics
  9 (1982), DOI: 10.1016/0304-4068(82)90026-x.
- R. A. Freeman and P. V. Kokotović, *Inverse Optimality in Robust Stabilization*,
  SIAM J. Control Optim. 34 (1996), 1365–1391, DOI: 10.1137/s0363012993258732.
-/

public section

namespace PaperLib.Optimization

open PaperLib.Dynamics Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

section PosHingePenalty

/-- Positive-part hinge penalty function `H(y) = max y 0`. -/
def posHingePenalty (y : ℝ) : ℝ :=
  max y 0

theorem posHingePenalty_def (y : ℝ) : posHingePenalty y = max y 0 := by
  rfl

@[simp]
theorem posHingePenalty_nonneg (y : ℝ) : 0 ≤ posHingePenalty y :=
  le_max_right y 0

@[simp]
theorem posHingePenalty_eq_zero_iff (y : ℝ) : posHingePenalty y = 0 ↔ y ≤ 0 :=
  max_eq_right_iff

theorem posHingePenalty_pos_iff (y : ℝ) : 0 < posHingePenalty y ↔ 0 < y :=
  lt_max_iff.trans (by simp)

@[simp]
theorem posHingePenalty_of_nonneg {y : ℝ} (hy : 0 ≤ y) : posHingePenalty y = y :=
  max_eq_left hy

@[simp]
theorem posHingePenalty_of_nonpos {y : ℝ} (hy : y ≤ 0) : posHingePenalty y = 0 :=
  max_eq_right hy

theorem posHingePenalty_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    posHingePenalty (c * y) = c * posHingePenalty y := by
  rw [posHingePenalty, posHingePenalty, mul_max_of_nonneg _ _ hc, mul_zero]

theorem convexOn_posHingePenalty : ConvexOn ℝ Set.univ posHingePenalty :=
  (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

theorem abs_posHingePenalty_sub_le (y₁ y₂ : ℝ) :
    |posHingePenalty y₁ - posHingePenalty y₂| ≤ |y₁ - y₂| := by
  rw [posHingePenalty, posHingePenalty]
  rcases le_total y₁ 0 with h₁ | h₁ <;> rcases le_total y₂ 0 with h₂ | h₂
  · simp [max_eq_right h₁, max_eq_right h₂]
  · rw [max_eq_right h₁, max_eq_left h₂, zero_sub, abs_neg, abs_of_nonneg h₂]
    exact le_trans (by linarith) (neg_le_abs (y₁ - y₂))
  · rw [max_eq_left h₁, max_eq_right h₂, sub_zero, abs_of_nonneg h₁]
    exact le_trans (by linarith) (le_abs_self (y₁ - y₂))
  · simp [max_eq_left h₁, max_eq_left h₂]

theorem lipschitzWith_posHingePenalty : LipschitzWith 1 posHingePenalty := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simpa [Real.dist_eq] using abs_posHingePenalty_sub_le y₁ y₂

end PosHingePenalty

section GramianStrongConvexity

/-- Evaluation of a linearly parameterized control policy `∑ k, θ k • uBasis k x`. -/
def policyEval {X U : Type*} [AddCommMonoid U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) (θ : EuclideanSpace ℝ (Fin K)) : U :=
  ∑ k : Fin K, θ k • uBasis k x

theorem policyEval_apply {X U : Type*} [AddCommMonoid U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) (θ : EuclideanSpace ℝ (Fin K)) :
    policyEval uBasis x θ = ∑ k : Fin K, θ k • uBasis k x := by
  rfl

@[simp]
theorem policyEval_zero {X U : Type*} [AddCommMonoid U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) :
    policyEval uBasis x 0 = 0 := by
  simp [policyEval]

theorem policyEval_add {X U : Type*} [AddCommMonoid U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    policyEval uBasis x (θ₁ + θ₂) = policyEval uBasis x θ₁ + policyEval uBasis x θ₂ := by
  simp [policyEval, add_smul, Finset.sum_add_distrib]

theorem policyEval_sub {X U : Type*} [AddCommGroup U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    policyEval uBasis x (θ₁ - θ₂) = policyEval uBasis x θ₁ - policyEval uBasis x θ₂ := by
  simp [policyEval, sub_smul, Finset.sum_sub_distrib]

theorem policyEval_smul {X U : Type*} [AddCommMonoid U] [Module ℝ U] {K : ℕ}
    (uBasis : Fin K → X → U) (x : X) (a : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    policyEval uBasis x (a • θ) = a • policyEval uBasis x θ := by
  simp [policyEval, Finset.smul_sum, smul_smul]

theorem continuousOn_policyEval {X U : Type*} [TopologicalSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {S : Set X} {K : ℕ}
    {uBasis : Fin K → X → U} (hu : ∀ k, ContinuousOn (uBasis k) S)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ContinuousOn (fun x ↦ policyEval uBasis x θ) S :=
  continuousOn_finsetSum Finset.univ (f := fun k x ↦ θ k • uBasis k x)
    fun k _ ↦ (hu k).const_smul (θ k)

/-- Unnormalized $L^2$ Gramian quadratic form `∫ x in S, ‖policyEval uBasis x θ‖ ^ 2`. -/
noncomputable def gramianQuadForm {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (S : Set X) {K : ℕ} (uBasis : Fin K → X → U) (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ x in S, ‖policyEval uBasis x θ‖ ^ 2

theorem gramianQuadForm_def {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (S : Set X) {K : ℕ} (uBasis : Fin K → X → U) (θ : EuclideanSpace ℝ (Fin K)) :
    gramianQuadForm S uBasis θ = ∫ x in S, ‖policyEval uBasis x θ‖ ^ 2 := by
  rfl

theorem gramianQuadForm_nonneg {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (S : Set X) {K : ℕ} (uBasis : Fin K → X → U) (θ : EuclideanSpace ℝ (Fin K)) :
    0 ≤ gramianQuadForm S uBasis θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma norm_convexComb_sq {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (v₁ v₂ : U) {α β : ℝ} (hαβ : α + β = 1) :
    ‖α • v₁ + β • v₂‖ ^ 2 = α * ‖v₁‖ ^ 2 + β * ‖v₂‖ ^ 2 - α * β * ‖v₁ - v₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
  obtain rfl := eq_sub_of_add_eq hαβ
  ring

private lemma gramianQuadForm_eq_sum {X U : Type*} [TopologicalSpace X] [T2Space X]
    [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS : IsCompact S) {K : ℕ} {uBasis : Fin K → X → U}
    (hu : ∀ k, ContinuousOn (uBasis k) S) (θ : EuclideanSpace ℝ (Fin K)) :
    gramianQuadForm S uBasis θ =
      ∑ i : Fin K, ∑ j : Fin K, θ i * θ j * ∫ x in S, ⟪uBasis i x, uBasis j x⟫_ℝ := by
  have hpoint : ∀ x, ‖policyEval uBasis x θ‖ ^ 2 =
      ∑ i : Fin K, ∑ j : Fin K, θ i * θ j * ⟪uBasis i x, uBasis j x⟫_ℝ := by
    intro x
    rw [← real_inner_self_eq_norm_sq]
    simp only [policyEval, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [gramianQuadForm, hpoint]
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
    · intro j _
      exact ((ContinuousOn.inner (hu i) (hu j)).const_smul (θ i * θ j)).integrableOn_compact hS
  · intro i _
    exact integrable_finsetSum Finset.univ (μ := volume.restrict S)
      (f := fun j x ↦ θ i * θ j * ⟪uBasis i x, uBasis j x⟫_ℝ) fun j _ ↦
      ((ContinuousOn.inner (hu i) (hu j)).const_smul (θ i * θ j)).integrableOn_compact hS

theorem continuous_gramianQuadForm {X U : Type*} [TopologicalSpace X] [T2Space X]
    [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS : IsCompact S) {K : ℕ} {uBasis : Fin K → X → U}
    (hu : ∀ k, ContinuousOn (uBasis k) S) :
    Continuous (gramianQuadForm S uBasis) := by
  have heq : gramianQuadForm S uBasis = fun θ ↦
      ∑ i : Fin K, ∑ j : Fin K, θ i * θ j * ∫ x in S, ⟪uBasis i x, uBasis j x⟫_ℝ := by
    ext θ
    exact gramianQuadForm_eq_sum hS hu θ
  rw [heq]
  fun_prop

/-- If `S` is compact and equals the closure of its interior, and `uBasis : Fin K → X → U` is
continuous and linearly independent on `C(S, U)`, then the Gramian quadratic form satisfies
`μ * ‖θ‖ ^ 2 ≤ gramianQuadForm S uBasis θ` for some `μ > 0`. -/
theorem exists_pos_gramian_lower_bound
    {X U : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS_compact : IsCompact S) (hS_reg : closure (interior S) = S)
    {K : ℕ} {uBasis : Fin K → X → U} (hu : ∀ k, ContinuousOn (uBasis k) S)
    (hli : LinearIndependent ℝ
      (fun k : Fin K ↦
        (⟨fun x : S ↦ uBasis k x, continuousOn_iff_continuous_domRestrict.1 (hu k)⟩ :
          C(S, U)))) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ θ : EuclideanSpace ℝ (Fin K), μ * ‖θ‖ ^ 2 ≤ gramianQuadForm S uBasis θ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    have hθ0 : θ = 0 := Subsingleton.elim θ 0
    simp [hθ0, gramianQuadForm]
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    set sphereSet : Set (EuclideanSpace ℝ (Fin K)) := {θ | ‖θ‖ = 1}
    have hsphere_compact : IsCompact sphereSet := by
      have heq : sphereSet = Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := by
        ext θ
        simp [sphereSet]
      rw [heq]
      exact isCompact_sphere (0 : EuclideanSpace ℝ (Fin K)) 1
    have hsphere_ne : sphereSet.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hK⟩ 1, ?_⟩
      simp [sphereSet]
    have hcont : ContinuousOn (gramianQuadForm S uBasis) sphereSet :=
      (continuous_gramianQuadForm hS_compact hu).continuousOn
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hsphere_compact.exists_isMinOn hsphere_ne hcont
    have hpos : 0 < gramianQuadForm S uBasis θ₀ := by
      have hnonneg : 0 ≤ gramianQuadForm S uBasis θ₀ :=
        gramianQuadForm_nonneg S uBasis θ₀
      refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
      have huθ_cont : ContinuousOn (fun x ↦ policyEval uBasis x θ₀) S :=
        continuousOn_policyEval hu θ₀
      have hzero_on : ∀ x ∈ S, policyEval uBasis x θ₀ = 0 :=
        eq_zeroOn_of_integral_norm_sq_eq_zero hS_compact hS_reg huθ_cont hzero.symm
      have hcomb : (∑ k : Fin K, θ₀ k •
          (⟨fun x : S ↦ uBasis k x, continuousOn_iff_continuous_domRestrict.1 (hu k)⟩ :
            C(S, U))) = 0 := by
        ext x
        simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.zero_apply,
          Finset.sum_apply, Pi.smul_apply, ← policyEval_apply]
        exact hzero_on x.1 x.2
      have hcoeff : ∀ k : Fin K, θ₀ k = 0 := fun k ↦
        (linearIndependent_iff'.1 hli) Finset.univ (fun k ↦ θ₀ k) hcomb k (Finset.mem_univ k)
      have hθ₀_zero : θ₀ = 0 := by
        ext k
        exact hcoeff k
      simp [sphereSet, hθ₀_zero] at hθ₀_mem
    refine ⟨gramianQuadForm S uBasis θ₀, hpos, fun θ ↦ ?_⟩
    rcases eq_or_ne θ 0 with rfl | hθ
    · simp [gramianQuadForm]
    · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
      set w : EuclideanSpace ℝ (Fin K) := (‖θ‖)⁻¹ • θ
      have hw_mem : w ∈ sphereSet := by
        simp [sphereSet, w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : gramianQuadForm S uBasis θ₀ ≤ gramianQuadForm S uBasis w := hθ₀_min hw_mem
      have hscale : gramianQuadForm S uBasis w = (‖θ‖ ^ 2)⁻¹ * gramianQuadForm S uBasis θ := by
        rw [gramianQuadForm_def, gramianQuadForm_def]
        simp only [w, policyEval_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 hnorm_pos.le), mul_pow, inv_pow, integral_const_mul]
      rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos hnorm_pos), mul_comm] at hle
      exact hle

theorem strongConvexOn_gramianQuadForm
    {X U : Type*} [TopologicalSpace X] [T2Space X]
    [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS : IsCompact S) {K : ℕ} {uBasis : Fin K → X → U}
    (hu : ∀ k, ContinuousOn (uBasis k) S) {μ : ℝ}
    (hbound : ∀ θ : EuclideanSpace ℝ (Fin K), μ * ‖θ‖ ^ 2 ≤ gramianQuadForm S uBasis θ) :
    StrongConvexOn Set.univ (2 * μ) (gramianQuadForm S uBasis) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ α β hα hβ hαβ ↦ ?_⟩
  have hid : gramianQuadForm S uBasis (α • θ₁ + β • θ₂) =
      α * gramianQuadForm S uBasis θ₁ + β * gramianQuadForm S uBasis θ₂ -
        α * β * gramianQuadForm S uBasis (θ₁ - θ₂) := by
    have hpt : ∀ x, ‖policyEval uBasis x (α • θ₁ + β • θ₂)‖ ^ 2 =
        α * ‖policyEval uBasis x θ₁‖ ^ 2 + β * ‖policyEval uBasis x θ₂‖ ^ 2 -
          α * β * ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2 := by
      intro x
      rw [policyEval_add, policyEval_smul, policyEval_smul, policyEval_sub,
        norm_convexComb_sq _ _ hαβ]
    have hi1 : IntegrableOn (fun x ↦ ‖policyEval uBasis x θ₁‖ ^ 2) S volume :=
      ((continuousOn_policyEval hu θ₁).norm.pow 2).integrableOn_compact hS
    have hi2 : IntegrableOn (fun x ↦ ‖policyEval uBasis x θ₂‖ ^ 2) S volume :=
      ((continuousOn_policyEval hu θ₂).norm.pow 2).integrableOn_compact hS
    have hi12_comb : IntegrableOn
        (fun x ↦ α * ‖policyEval uBasis x θ₁‖ ^ 2 + β * ‖policyEval uBasis x θ₂‖ ^ 2) S volume :=
      (hi1.const_mul α).add (hi2.const_mul β)
    have hi12 : IntegrableOn (fun x ↦ ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2) S volume :=
      ((continuousOn_policyEval hu (θ₁ - θ₂)).norm.pow 2).integrableOn_compact hS
    simp_rw [gramianQuadForm, hpt]
    rw [integral_sub hi12_comb (hi12.const_mul (α * β)),
      integral_add (hi1.const_mul α) (hi2.const_mul β),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hid]
  simp only [smul_eq_mul]
  have hab_nonneg : 0 ≤ α * β := mul_nonneg hα hβ
  have hsub : α * β * (μ * ‖θ₁ - θ₂‖ ^ 2) ≤ α * β * gramianQuadForm S uBasis (θ₁ - θ₂) :=
    mul_le_mul_of_nonneg_left (hbound (θ₁ - θ₂)) hab_nonneg
  linarith

end GramianStrongConvexity

section ExpectedPenalty

/-- Expected hinge penalty `∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x θ⟫_ℝ) ∂μ`. -/
noncomputable def expectedHingePenalty {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (a : X → ℝ) (b : X → U) {K : ℕ} (uBasis : Fin K → X → U)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x θ⟫_ℝ) ∂μ

theorem expectedHingePenalty_def {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (a : X → ℝ) (b : X → U) {K : ℕ} (uBasis : Fin K → X → U)
    (θ : EuclideanSpace ℝ (Fin K)) :
    expectedHingePenalty μ a b uBasis θ =
      ∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x θ⟫_ℝ) ∂μ := by
  rfl

theorem expectedHingePenalty_nonneg {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (a : X → ℝ) (b : X → U) {K : ℕ} (uBasis : Fin K → X → U)
    (θ : EuclideanSpace ℝ (Fin K)) :
    0 ≤ expectedHingePenalty μ a b uBasis θ :=
  integral_nonneg fun _ ↦ posHingePenalty_nonneg _

/-- Expected penalized control objective
`∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ + lam * expectedHingePenalty μ a b uBasis θ`. -/
noncomputable def expectedPenaltyLoss {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (a : X → ℝ) (b : X → U) (uNom : X → U) {K : ℕ}
    (uBasis : Fin K → X → U) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ) +
    lam * expectedHingePenalty μ a b uBasis θ

theorem expectedPenaltyLoss_def {X U : Type*} [MeasureSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (μ : Measure X) (a : X → ℝ) (b : X → U) (uNom : X → U) {K : ℕ}
    (uBasis : Fin K → X → U) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    expectedPenaltyLoss μ a b uNom uBasis lam θ =
      (∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ) +
        lam * expectedHingePenalty μ a b uBasis θ := by
  rfl

private lemma integrable_smul_restrict_of_continuousOn {X F : Type*}
    [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup F]
    {S : Set X} (hS : IsCompact S) {c₀ : ℝ≥0∞} (hc₀_top : c₀ ≠ ⊤)
    {f : X → F} (hf : ContinuousOn f S) :
    Integrable f (c₀ • volume.restrict S) :=
  (hf.integrableOn_compact hS).integrable.smul_measure hc₀_top

theorem convexOn_expectedHingePenalty {X U : Type*}
    [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS : IsCompact S) {c₀ : ℝ≥0∞} (hc₀_top : c₀ ≠ ⊤)
    {a : X → ℝ} (ha : ContinuousOn a S) {b : X → U} (hb : ContinuousOn b S)
    {K : ℕ} {uBasis : Fin K → X → U} (hu : ∀ k, ContinuousOn (uBasis k) S) :
    ConvexOn ℝ Set.univ (expectedHingePenalty (c₀ • volume.restrict S) a b uBasis) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ α β hα hβ hαβ ↦ ?_⟩
  set μ : Measure X := c₀ • volume.restrict S
  have hint : ∀ θ,
      Integrable (fun x ↦ posHingePenalty (a x + ⟪b x, policyEval uBasis x θ⟫_ℝ)) μ := by
    intro θ
    refine integrable_smul_restrict_of_continuousOn hS hc₀_top ?_
    exact lipschitzWith_posHingePenalty.continuous.comp_continuousOn
      (ha.add (hb.inner (continuousOn_policyEval hu θ)))
  have hpt : ∀ x,
      posHingePenalty (a x + ⟪b x, policyEval uBasis x (α • θ₁ + β • θ₂)⟫_ℝ) ≤
        α * posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₁⟫_ℝ) +
          β * posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₂⟫_ℝ) := by
    intro x
    have hlin : a x + ⟪b x, policyEval uBasis x (α • θ₁ + β • θ₂)⟫_ℝ =
        α • (a x + ⟪b x, policyEval uBasis x θ₁⟫_ℝ) +
          β • (a x + ⟪b x, policyEval uBasis x θ₂⟫_ℝ) := by
      rw [policyEval_add, policyEval_smul, policyEval_smul, inner_add_right, inner_smul_right,
        inner_smul_right]
      obtain rfl := eq_sub_of_add_eq hαβ
      simp only [smul_eq_mul]
      ring
    rw [hlin]
    exact convexOn_posHingePenalty.2 (mem_univ _) (mem_univ _) hα hβ hαβ
  simp_rw [expectedHingePenalty]
  calc
    ∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x (α • θ₁ + β • θ₂)⟫_ℝ) ∂μ
      ≤ ∫ x, (α * posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₁⟫_ℝ) +
          β * posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₂⟫_ℝ)) ∂μ :=
        integral_mono (hint (α • θ₁ + β • θ₂))
          (((hint θ₁).const_mul α).add ((hint θ₂).const_mul β)) hpt
    _ = α * ∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₁⟫_ℝ) ∂μ +
          β * ∫ x, posHingePenalty (a x + ⟪b x, policyEval uBasis x θ₂⟫_ℝ) ∂μ := by
        rw [integral_add ((hint θ₁).const_mul α) ((hint θ₂).const_mul β),
          integral_const_mul, integral_const_mul]

theorem strongConvexOn_expectedPenaltyLoss
    {X U : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS_compact : IsCompact S) (hS_reg : closure (interior S) = S)
    {c₀ : ℝ≥0∞} (hc₀_zero : c₀ ≠ 0) (hc₀_top : c₀ ≠ ⊤)
    {a : X → ℝ} (ha : ContinuousOn a S) {b : X → U} (hb : ContinuousOn b S)
    {uNom : X → U} (huNom : ContinuousOn uNom S)
    {K : ℕ} {uBasis : Fin K → X → U} (hu : ∀ k, ContinuousOn (uBasis k) S)
    (hli : LinearIndependent ℝ
      (fun k : Fin K ↦
        (⟨fun x : S ↦ uBasis k x, continuousOn_iff_continuous_domRestrict.1 (hu k)⟩ :
          C(S, U))))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ m : ℝ, 0 < m ∧
      StrongConvexOn Set.univ m
        (expectedPenaltyLoss (c₀ • volume.restrict S) a b uNom uBasis lam) := by
  obtain ⟨μG, hμG_pos, hbound⟩ := exists_pos_gramian_lower_bound hS_compact hS_reg hu hli
  have hc₀_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_zero hc₀_top
  refine ⟨2 * c₀.toReal * μG, by positivity, ?_⟩
  set μ : Measure X := c₀ • volume.restrict S
  have hquad : StrongConvexOn Set.univ (2 * c₀.toReal * μG)
      (fun θ ↦ ∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hint : ∀ θ, Integrable (fun x ↦ ‖uNom x + policyEval uBasis x θ‖ ^ 2) μ := fun θ ↦
      integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
        ((huNom.add (continuousOn_policyEval hu θ)).norm.pow 2)
    have hpt : ∀ x,
        ‖uNom x + policyEval uBasis x (α • θ₁ + β • θ₂)‖ ^ 2 =
          α * ‖uNom x + policyEval uBasis x θ₁‖ ^ 2 +
            β * ‖uNom x + policyEval uBasis x θ₂‖ ^ 2 -
            α * β * ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2 := by
      intro x
      set v₁ := uNom x + policyEval uBasis x θ₁
      set v₂ := uNom x + policyEval uBasis x θ₂
      have hv_comb : uNom x + policyEval uBasis x (α • θ₁ + β • θ₂) = α • v₁ + β • v₂ := by
        simp only [v₁, v₂, policyEval_add, policyEval_smul, smul_add]
        have hu0 : uNom x = α • uNom x + β • uNom x := by
          rw [← add_smul, hαβ, one_smul]
        nth_rw 1 [hu0]
        abel
      have hv_sub : v₁ - v₂ = policyEval uBasis x (θ₁ - θ₂) := by
        simp only [v₁, v₂, policyEval_sub]
        abel
      rw [hv_comb, norm_convexComb_sq v₁ v₂ hαβ, hv_sub]
    have hi_comb : Integrable
        (fun x ↦ α * ‖uNom x + policyEval uBasis x θ₁‖ ^ 2 +
          β * ‖uNom x + policyEval uBasis x θ₂‖ ^ 2) μ :=
      ((hint θ₁).const_mul α).add ((hint θ₂).const_mul β)
    have hi_diff : Integrable (fun x ↦ ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2) μ :=
      integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
        ((continuousOn_policyEval hu (θ₁ - θ₂)).norm.pow 2)
    have hid :
        (∫ x, ‖uNom x + policyEval uBasis x (α • θ₁ + β • θ₂)‖ ^ 2 ∂μ) =
          α * (∫ x, ‖uNom x + policyEval uBasis x θ₁‖ ^ 2 ∂μ) +
            β * (∫ x, ‖uNom x + policyEval uBasis x θ₂‖ ^ 2 ∂μ) -
            α * β * (∫ x, ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2 ∂μ) := by
      simp_rw [hpt]
      rw [integral_sub hi_comb (hi_diff.const_mul (α * β)),
        integral_add ((hint θ₁).const_mul α) ((hint θ₂).const_mul β),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hsmul_gram :
        (∫ x, ‖policyEval uBasis x (θ₁ - θ₂)‖ ^ 2 ∂μ) =
          c₀.toReal * gramianQuadForm S uBasis (θ₁ - θ₂) := by
      simp_rw [μ, gramianQuadForm, integral_smul_measure, smul_eq_mul]
    dsimp only
    rw [hid, hsmul_gram]
    simp only [smul_eq_mul]
    have hab_nonneg : 0 ≤ α * β := mul_nonneg hα hβ
    have hlb : α * β * (c₀.toReal * (μG * ‖θ₁ - θ₂‖ ^ 2)) ≤
        α * β * (c₀.toReal * gramianQuadForm S uBasis (θ₁ - θ₂)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound (θ₁ - θ₂)) hc₀_pos.le) hab_nonneg
    linarith
  have hpen : ConvexOn ℝ Set.univ
      (fun θ ↦ lam * expectedHingePenalty μ a b uBasis θ) :=
    (convexOn_expectedHingePenalty hS_compact hc₀_top ha hb hu).smul hlam
  refine ⟨convex_univ, fun θ₁ h₁ θ₂ h₂ α β hα hβ hαβ ↦ ?_⟩
  have hq := hquad.2 h₁ h₂ hα hβ hαβ
  have hp := hpen.2 h₁ h₂ hα hβ hαβ
  simp only [expectedPenaltyLoss, smul_eq_mul] at hq hp ⊢
  linarith

private lemma exists_open_inter_eq_setOf {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → ℝ} (hf : ContinuousOn f S) :
    ∃ U : Set X, IsOpen U ∧ ∀ x : X, x ∈ S ∩ U ↔ x ∈ S ∧ 0 < f x := by
  have hopen_sub : IsOpen (S.domRestrict f ⁻¹' Ioi 0) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isOpen_preimage (Ioi 0) isOpen_Ioi
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.1 hopen_sub
  refine ⟨U, hU_open, fun x ↦ ?_⟩
  constructor
  · rintro ⟨hxS, hxU⟩
    have hx_sub : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' U := hxU
    rw [hU_eq] at hx_sub
    exact ⟨hxS, hx_sub⟩
  · rintro ⟨hxS, hfx⟩
    have hx_sub : (⟨x, hxS⟩ : S) ∈ S.domRestrict f ⁻¹' Ioi 0 := hfx
    rw [← hU_eq] at hx_sub
    exact ⟨hxS, hx_sub⟩

private lemma integral_indicator_pos_of_open_subset {X : Type*}
    [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {S E : Set X} (hS_compact : IsCompact S) (hS_reg : closure (interior S) = S)
    {c₀ : ℝ≥0∞} (hc₀_zero : c₀ ≠ 0) (hc₀_top : c₀ ≠ ⊤)
    {U_E : Set X} (hU_E : IsOpen U_E) (hE_eq : E = S ∩ U_E)
    {g : X → ℝ} (hg_cont : ContinuousOn g S) (hg_nonneg : ∀ x ∈ E, 0 ≤ g x)
    {x₀ : X} (hx₀ : x₀ ∈ E) (hx₀_pos : 0 < g x₀) :
    0 < ∫ x, E.indicator g x ∂(c₀ • volume.restrict S) := by
  set μ : Measure X := c₀ • volume.restrict S
  have hE_sub : E ⊆ S := hE_eq ▸ inter_subset_left
  have hE_meas : MeasurableSet E := hE_eq ▸ hS_compact.measurableSet.inter hU_E.measurableSet
  have hint_S : Integrable g μ :=
    integrable_smul_restrict_of_continuousOn hS_compact hc₀_top hg_cont
  have hint_E : Integrable (E.indicator g) μ := hint_S.indicator hE_meas
  have hnonneg_ae : 0 ≤ᵐ[μ] E.indicator g := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hxE : x ∈ E
    · simpa [hxE] using hg_nonneg x hxE
    · simp [hxE]
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg_ae hint_E]
  obtain ⟨U_g, hU_g, hU_g_iff⟩ := exists_open_inter_eq_setOf hg_cont
  have hx₀_S : x₀ ∈ S := hE_sub hx₀
  have hx₀_U_E : x₀ ∈ U_E := (hE_eq ▸ hx₀).2
  have hx₀_U_g : x₀ ∈ U_g := ((hU_g_iff x₀).2 ⟨hx₀_S, hx₀_pos⟩).2
  set W : Set X := (U_E ∩ U_g) ∩ interior S
  have hW_open : IsOpen W := (hU_E.inter hU_g).inter isOpen_interior
  have hW_ne : W.Nonempty := by
    have hx₀_cl : x₀ ∈ closure (interior S) := hS_reg.symm ▸ hx₀_S
    rw [mem_closure_iff_nhds] at hx₀_cl
    obtain ⟨y, hyW, hy_int⟩ := hx₀_cl (U_E ∩ U_g) ((hU_E.inter hU_g).mem_nhds ⟨hx₀_U_E, hx₀_U_g⟩)
    exact ⟨y, hyW, hy_int⟩
  have hW_sub_S : W ⊆ S := inter_subset_right.trans interior_subset
  have hW_sub_supp : W ⊆ Function.support (E.indicator g) := by
    rintro x ⟨⟨hx_UE, hx_Ug⟩, hx_int⟩
    have hxS : x ∈ S := interior_subset hx_int
    have hxE : x ∈ E := hE_eq ▸ ⟨hxS, hx_UE⟩
    have hgx_pos : 0 < g x := ((hU_g_iff x).1 ⟨hxS, hx_Ug⟩).2
    rw [Function.mem_support, indicator_of_mem hxE]
    exact hgx_pos.ne'
  have hW_pos : 0 < μ W := by
    have hvol_pos : 0 < volume W := hW_open.measure_pos volume hW_ne
    have hrestrict_pos : 0 < (volume.restrict S) W := by
      rw [Measure.restrict_apply hW_open.measurableSet, inter_eq_left.2 hW_sub_S]
      exact hvol_pos
    simp only [μ, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hc₀_zero hrestrict_pos.ne'
  exact hW_pos.trans_le (measure_mono hW_sub_supp)

/-- Under linear parameterization `uNom x + policyEval uBasis x θ` with linearly independent
continuous features `uBasis` on a compact regular-interior domain `S`, if `θStar ∈ Θ` achieves the
pointwise half-space minimum-norm control `halfSpaceMinNorm (a₀ x) (b x)` on `S`, then there
exists a threshold `λ̄ ≥ 0` such that for every `λ > λ̄`, `θStar` is the unique global minimizer
of `expectedPenaltyLoss (c₀ • volume.restrict S) (fun x ↦ a₀ x + ⟪b x, uNom x⟫_ℝ) b uNom uBasis λ`
over `Θ`. -/
theorem exists_threshold_unique_globalMin_expectedPenaltyLoss
    {X U : Type*} [NormedAddCommGroup X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : Set X} (hS_compact : IsCompact S) (hS_reg : closure (interior S) = S)
    {c₀ : ℝ≥0∞} (hc₀_zero : c₀ ≠ 0) (hc₀_top : c₀ ≠ ⊤)
    {a₀ : X → ℝ} (ha₀ : ContinuousOn a₀ S) {b : X → U} (hb : ContinuousOn b S)
    {uNom : X → U} (huNom : ContinuousOn uNom S)
    {K : ℕ} {uBasis : Fin K → X → U} (hu : ∀ k, ContinuousOn (uBasis k) S)
    (hli : LinearIndependent ℝ
      (fun k : Fin K ↦
        (⟨fun x : S ↦ uBasis k x, continuousOn_iff_continuous_domRestrict.1 (hu k)⟩ :
          C(S, U))))
    (Θ : Set (EuclideanSpace ℝ (Fin K))) (θStar : EuclideanSpace ℝ (Fin K))
    (hfeas : ∀ x ∈ S, 0 < a₀ x → b x ≠ 0)
    (hminNorm : ∀ x ∈ S, uNom x + policyEval uBasis x θStar = halfSpaceMinNorm (a₀ x) (b x)) :
    ∃ lamBar : ℝ, 0 ≤ lamBar ∧ ∀ lam : ℝ, lamBar < lam →
      ∀ θ ∈ Θ, θ ≠ θStar →
        expectedPenaltyLoss (c₀ • volume.restrict S)
          (fun x ↦ a₀ x + ⟪b x, uNom x⟫_ℝ) b uNom uBasis lam θStar <
        expectedPenaltyLoss (c₀ • volume.restrict S)
          (fun x ↦ a₀ x + ⟪b x, uNom x⟫_ℝ) b uNom uBasis lam θ := by
  set μ : Measure X := c₀ • volume.restrict S
  set a : X → ℝ := fun x ↦ a₀ x + ⟪b x, uNom x⟫_ℝ
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, le_rfl, fun _ _ θ _ hne ↦ absurd (Subsingleton.elim θ θStar) hne⟩
  · obtain ⟨μG, hμG_pos, hbound⟩ := exists_pos_gramian_lower_bound hS_compact hS_reg hu hli
    have hc₀_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_zero hc₀_top
    set uStar : X → U := fun x ↦ uNom x + policyEval uBasis x θStar
    have huStar_cont : ContinuousOn uStar S := huNom.add (continuousOn_policyEval hu θStar)
    obtain ⟨U_pos, hU_pos_open, hU_pos_iff⟩ := exists_open_inter_eq_setOf ha₀
    set A_pos : Set X := S ∩ U_pos
    have hA_pos_meas : MeasurableSet A_pos :=
      hS_compact.measurableSet.inter hU_pos_open.measurableSet
    have hA_pos_sub : A_pos ⊆ S := inter_subset_left
    have hA_pos_iff : ∀ x, x ∈ A_pos ↔ x ∈ S ∧ 0 < a₀ x := hU_pos_iff
    have hpen_star : expectedHingePenalty μ a b uBasis θStar = 0 := by
      have hzero_ae :
          (fun x ↦ posHingePenalty (a x + ⟪b x, policyEval uBasis x θStar⟫_ℝ)) =ᵐ[μ] 0 := by
        rw [EventuallyEq, ae_iff]
        simp only [Pi.zero_apply, μ, smul_apply, Measure.restrict_apply'
          hS_compact.measurableSet]
        have hsub :
            {x | ¬posHingePenalty (a x + ⟪b x, policyEval uBasis x θStar⟫_ℝ) = 0} ∩ S = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, posHingePenalty_eq_zero_iff, not_le,
            mem_empty_iff_false, iff_false, not_and]
          intro hpos hxS
          have hu_eq : uNom x + policyEval uBasis x θStar = halfSpaceMinNorm (a₀ x) (b x) :=
            hminNorm x hxS
          have hres_eq : a x + ⟪b x, policyEval uBasis x θStar⟫_ℝ =
              a₀ x + ⟪b x, uNom x + policyEval uBasis x θStar⟫_ℝ := by
            simp only [a, inner_add_right]
            ring
          rw [hres_eq, hu_eq] at hpos
          rcases le_or_gt (a₀ x) 0 with ha0 | ha0
          · rw [halfSpaceMinNorm_of_nonpos ha0, inner_zero_right, add_zero] at hpos
            linarith
          · have hb_sq : ‖b x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 (hfeas x hxS ha0))).ne'
            rw [halfSpaceMinNorm_of_pos ha0, neg_smul, inner_neg_right, inner_smul_right,
              real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb_sq, add_neg_cancel] at hpos
            exact lt_irrefl 0 hpos
        rw [hsub, measure_empty, smul_zero]
      rw [expectedHingePenalty, integral_eq_zero_of_ae hzero_ae]
    let φLin : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ 2 * ∫ x, ⟪uStar x, policyEval uBasis x v⟫_ℝ ∂μ
        map_add' := by
          intro v₁ v₂
          have hi1 : Integrable (fun x ↦ ⟪uStar x, policyEval uBasis x v₁⟫_ℝ) μ :=
            integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
              (huStar_cont.inner (continuousOn_policyEval hu v₁))
          have hi2 : Integrable (fun x ↦ ⟪uStar x, policyEval uBasis x v₂⟫_ℝ) μ :=
            integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
              (huStar_cont.inner (continuousOn_policyEval hu v₂))
          have hpt : ∀ x, ⟪uStar x, policyEval uBasis x (v₁ + v₂)⟫_ℝ =
              ⟪uStar x, policyEval uBasis x v₁⟫_ℝ + ⟪uStar x, policyEval uBasis x v₂⟫_ℝ := by
            intro x
            rw [policyEval_add, inner_add_right]
          simp_rw [hpt]
          rw [integral_add hi1 hi2, mul_add]
        map_smul' := by
          intro r v
          have hpt : ∀ x, ⟪uStar x, policyEval uBasis x (r • v)⟫_ℝ =
              r * ⟪uStar x, policyEval uBasis x v⟫_ℝ := by
            intro x
            rw [policyEval_smul, inner_smul_right]
          simp_rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul]
          ring }
    have hφ_cont : Continuous φLin := LinearMap.continuous_of_finiteDimensional φLin
    set ψ : EuclideanSpace ℝ (Fin K) → ℝ := fun v ↦
      ∫ x, A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v⟫_ℝ) x ∂μ
    have hψ_nonneg : ∀ v, 0 ≤ ψ v := fun v ↦
      integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ posHingePenalty_nonneg _) x
    have hψ_int : ∀ v,
        Integrable (A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v⟫_ℝ)) μ :=
      fun v ↦ (integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
        (lipschitzWith_posHingePenalty.continuous.comp_continuousOn
          (hb.inner (continuousOn_policyEval hu v)))).indicator hA_pos_meas
    have hψ_cont : Continuous ψ := by
      have hdom_cont : ContinuousOn (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖) S :=
        continuousOn_finsetSum Finset.univ fun k _ ↦ hb.norm.mul (hu k).norm
      have hdom_int : Integrable (S.indicator (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖)) μ :=
        (integrable_smul_restrict_of_continuousOn hS_compact hc₀_top hdom_cont).indicator
          hS_compact.measurableSet
      set C : ℝ := max 0 (∫ x, S.indicator (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖) x ∂μ)
      have hC_nonneg : 0 ≤ C := le_max_left 0 _
      refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC_nonneg⟩) fun v₁ v₂ ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]
      have hpt : ∀ x,
          ‖A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₁⟫_ℝ) x -
            A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₂⟫_ℝ) x‖ ≤
            ‖v₁ - v₂‖ * S.indicator (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖) x := by
        intro x
        by_cases hxA : x ∈ A_pos
        · have hxS : x ∈ S := hA_pos_sub hxA
          rw [indicator_of_mem hxA, indicator_of_mem hxA, indicator_of_mem hxS, Real.norm_eq_abs]
          have h1 : |posHingePenalty ⟪b x, policyEval uBasis x v₁⟫_ℝ -
              posHingePenalty ⟪b x, policyEval uBasis x v₂⟫_ℝ| ≤
              |⟪b x, policyEval uBasis x (v₁ - v₂)⟫_ℝ| := by
            rw [policyEval_sub, inner_sub_right]
            exact abs_posHingePenalty_sub_le _ _
          have h2 : |⟪b x, policyEval uBasis x (v₁ - v₂)⟫_ℝ| ≤
              ‖b x‖ * ‖policyEval uBasis x (v₁ - v₂)‖ :=
            abs_real_inner_le_norm _ _
          have h3 : ‖policyEval uBasis x (v₁ - v₂)‖ ≤
              ∑ k : Fin K, ‖v₁ - v₂‖ * ‖uBasis k x‖ := by
            rw [policyEval_apply]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v₁ - v₂) k) (norm_nonneg _)
          have h4 : ‖b x‖ * (∑ k : Fin K, ‖v₁ - v₂‖ * ‖uBasis k x‖) =
              ‖v₁ - v₂‖ * ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq h4))
        · simp only [indicator_of_notMem hxA, sub_self, norm_zero]
          refine mul_nonneg (norm_nonneg _) (indicator_nonneg (fun y _ ↦ ?_) x)
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc
        |ψ v₁ - ψ v₂|
          = ‖∫ x, (A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₁⟫_ℝ) x -
              A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₂⟫_ℝ) x) ∂μ‖ := by
            rw [← integral_sub (hψ_int v₁) (hψ_int v₂), Real.norm_eq_abs]
        _ ≤ ∫ x, ‖A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₁⟫_ℝ) x -
              A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x v₂⟫_ℝ) x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖v₁ - v₂‖ * S.indicator (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖) x ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hdom_int.const_mul ‖v₁ - v₂‖) (Eventually.of_forall hpt)
        _ = ‖v₁ - v₂‖ * ∫ x, S.indicator (fun x ↦ ∑ k : Fin K, ‖b x‖ * ‖uBasis k x‖) x ∂μ :=
            integral_const_mul _ _
        _ ≤ C * ‖v₁ - v₂‖ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_max_right 0 _) (norm_nonneg _)
    let N : Submodule ℝ (EuclideanSpace ℝ (Fin K)) :=
      { carrier := {v | ∀ x ∈ S, 0 < a₀ x → ⟪b x, policyEval uBasis x v⟫_ℝ = 0}
        add_mem' := by
          intro v₁ v₂ hv₁ hv₂ x hx ha0
          rw [policyEval_add, inner_add_right, hv₁ x hx ha0, hv₂ x hx ha0, add_zero]
        zero_mem' := by
          intro x _ _
          simp
        smul_mem' := by
          intro r v hv x hx ha0
          rw [policyEval_smul, inner_smul_right, hv x hx ha0, mul_zero] }
    have hN_φ : ∀ v₀ ∈ N, φLin v₀ = 0 := by
      intro v₀ hv₀
      have hzero_on : ∀ x ∈ S, ⟪uStar x, policyEval uBasis x v₀⟫_ℝ = 0 := by
        intro x hxS
        have hu_eq : uStar x = halfSpaceMinNorm (a₀ x) (b x) := hminNorm x hxS
        rcases le_or_gt (a₀ x) 0 with ha0 | ha0
        · rw [hu_eq, halfSpaceMinNorm_of_nonpos ha0, inner_zero_left]
        · rw [hu_eq, halfSpaceMinNorm_of_pos ha0, neg_smul, inner_neg_left, inner_smul_left,
            starRingEnd_apply, star_trivial, hv₀ x hxS ha0, mul_zero, neg_zero]
      have hae : (fun x ↦ ⟪uStar x, policyEval uBasis x v₀⟫_ℝ) =ᵐ[μ] 0 := by
        rw [EventuallyEq, ae_iff]
        simp only [Pi.zero_apply, μ, smul_apply, Measure.restrict_apply'
          hS_compact.measurableSet]
        have hsub : {x | ¬⟪uStar x, policyEval uBasis x v₀⟫_ℝ = 0} ∩ S = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun hne hxS ↦ absurd (hzero_on x hxS) hne
        rw [hsub, measure_empty, smul_zero]
      simp [φLin, integral_eq_zero_of_ae hae]
    have hN_pen_lb : ∀ (w : EuclideanSpace ℝ (Fin K)) {t : ℝ} (ht : 0 ≤ t)
        {v₀ : EuclideanSpace ℝ (Fin K)} (hv₀ : v₀ ∈ N),
        t * ψ w ≤ expectedHingePenalty μ a b uBasis (θStar + (t • w + v₀)) := by
      intro w t ht v₀ hv₀
      have hpt : ∀ x,
          t * A_pos.indicator (fun x ↦ posHingePenalty ⟪b x, policyEval uBasis x w⟫_ℝ) x ≤
            posHingePenalty (a x + ⟪b x, policyEval uBasis x (θStar + (t • w + v₀))⟫_ℝ) := by
        intro x
        by_cases hxA : x ∈ A_pos
        · obtain ⟨hxS, ha0⟩ := (hA_pos_iff x).1 hxA
          rw [indicator_of_mem hxA]
          have hb_sq : ‖b x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 (hfeas x hxS ha0))).ne'
          have hu_eq : uNom x + policyEval uBasis x θStar =
              -(a₀ x / ‖b x‖ ^ 2) • b x := by
            rw [hminNorm x hxS, halfSpaceMinNorm_of_pos ha0]
          have hu_in : ⟪b x, uNom x⟫_ℝ + ⟪b x, policyEval uBasis x θStar⟫_ℝ = -a₀ x := by
            rw [← inner_add_right, hu_eq, neg_smul, inner_neg_right, inner_smul_right,
              real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb_sq]
          have hres : a x + ⟪b x, policyEval uBasis x (θStar + (t • w + v₀))⟫_ℝ =
              t * ⟪b x, policyEval uBasis x w⟫_ℝ := by
            simp only [a, policyEval_add, policyEval_smul, inner_add_right, inner_smul_right,
              hv₀ x hxS ha0]
            linarith
          rw [hres, posHingePenalty_smul_of_nonneg ht]
        · rw [indicator_of_notMem hxA, mul_zero]
          exact posHingePenalty_nonneg _
      have hint_pen : Integrable
          (fun x ↦ posHingePenalty (a x + ⟪b x, policyEval uBasis x (θStar + (t • w + v₀))⟫_ℝ))
          μ :=
        integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
          (lipschitzWith_posHingePenalty.continuous.comp_continuousOn
            ((ha₀.add (hb.inner huNom)).add
              (hb.inner (continuousOn_policyEval hu (θStar + (t • w + v₀))))))
      rw [expectedHingePenalty, ← integral_const_mul]
      exact integral_mono ((hψ_int w).const_mul t) hint_pen hpt
    have horth_pos : ∀ w ∈ Nᗮ, ‖w‖ = 1 → φLin w ≤ 0 → 0 < ψ w := by
      intro w hw_orth hw_norm hw_φ
      refine lt_of_le_of_ne (hψ_nonneg w) (fun hψ_zero ↦ ?_)
      have hle_on : ∀ x ∈ A_pos, ⟪b x, policyEval uBasis x w⟫_ℝ ≤ 0 := by
        intro x hxA
        by_contra! hpos
        have hstrict : 0 < ψ w :=
          integral_indicator_pos_of_open_subset hS_compact hS_reg hc₀_zero hc₀_top hU_pos_open
            rfl (lipschitzWith_posHingePenalty.continuous.comp_continuousOn
              (hb.inner (continuousOn_policyEval hu w)))
            (fun _ _ ↦ posHingePenalty_nonneg _) hxA ((posHingePenalty_pos_iff _).2 hpos)
        linarith [hψ_zero.symm]
      have hw_mem_N : w ∈ N := by
        intro x hxS ha0
        have hxA : x ∈ A_pos := (hA_pos_iff x).2 ⟨hxS, ha0⟩
        refine le_antisymm (hle_on x hxA) ?_
        by_contra! hneg
        have hu_nonneg : ∀ y ∈ S, 0 ≤ ⟪uStar y, policyEval uBasis y w⟫_ℝ := by
          intro y hyS
          have hu_eq : uStar y = halfSpaceMinNorm (a₀ y) (b y) := hminNorm y hyS
          rcases le_or_gt (a₀ y) 0 with hay | hay
          · rw [hu_eq, halfSpaceMinNorm_of_nonpos hay, inner_zero_left]
          · rw [hu_eq, halfSpaceMinNorm_of_pos hay, neg_smul, inner_neg_left, inner_smul_left,
              starRingEnd_apply, star_trivial, neg_mul_eq_mul_neg]
            exact mul_nonneg (div_nonneg hay.le (sq_nonneg _))
              (neg_nonneg.2 (hle_on y ((hA_pos_iff y).2 ⟨hyS, hay⟩)))
        have hu_pos_x : 0 < ⟪uStar x, policyEval uBasis x w⟫_ℝ := by
          have hu_eq : uStar x = halfSpaceMinNorm (a₀ x) (b x) := hminNorm x hxS
          rw [hu_eq, halfSpaceMinNorm_of_pos ha0, neg_smul, inner_neg_left, inner_smul_left,
            starRingEnd_apply, star_trivial, neg_mul_eq_mul_neg]
          exact mul_pos (div_pos ha0 (sq_pos_of_pos (norm_pos_iff.2 (hfeas x hxS ha0))))
            (neg_pos.2 hneg)
        have hS_int_pos : 0 < ∫ y, S.indicator (fun y ↦ ⟪uStar y, policyEval uBasis y w⟫_ℝ) y ∂μ :=
          integral_indicator_pos_of_open_subset hS_compact hS_reg hc₀_zero hc₀_top isOpen_univ
            (inter_univ S).symm (huStar_cont.inner (continuousOn_policyEval hu w))
            hu_nonneg hxS hu_pos_x
        have hμ_eq : μ = c₀ • volume.restrict S := rfl
        have hμ_restr : μ.restrict S = μ := by
          rw [hμ_eq, Measure.restrict_smul, Measure.restrict_restrict hS_compact.measurableSet,
            inter_self]
        have hind_eq : ∫ y, ⟪uStar y, policyEval uBasis y w⟫_ℝ ∂μ =
            ∫ y, S.indicator (fun y ↦ ⟪uStar y, policyEval uBasis y w⟫_ℝ) y ∂μ := by
          rw [integral_indicator hS_compact.measurableSet, hμ_restr]
        have hφ_pos : 0 < φLin w := by
          change 0 < 2 * ∫ y, ⟪uStar y, policyEval uBasis y w⟫_ℝ ∂μ
          rw [hind_eq]
          linarith
        linarith
      have hw_zero : w = 0 :=
        inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hw_mem_N hw_orth)
      have h1 : (0 : ℝ) = 1 := by simp [hw_zero] at hw_norm
      norm_num at h1
    set Kminus : Set (EuclideanSpace ℝ (Fin K)) := {w | w ∈ Nᗮ ∧ ‖w‖ = 1 ∧ φLin w ≤ 0}
    have hKminus_compact : IsCompact Kminus := by
      have heq : Kminus = ((Nᗮ : Set (EuclideanSpace ℝ (Fin K))) ∩ Metric.sphere 0 1) ∩
          {w | φLin w ≤ 0} := by
        ext w
        simp [Kminus, and_assoc]
      rw [heq]
      exact ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin K)) 1).inter_left
        Nᗮ.isClosed_of_finiteDimensional).inter_right (isClosed_le hφ_cont continuous_const)
    have hthreshold : ∃ lamBar : ℝ, 0 ≤ lamBar ∧
        ∀ w ∈ Nᗮ, ‖w‖ = 1 → ∀ lam : ℝ, lamBar < lam → 0 ≤ φLin w + lam * ψ w := by
      by_cases hKne : Kminus.Nonempty
      · obtain ⟨wMin, hwMin_mem, hwMin_isMin⟩ :=
          hKminus_compact.exists_isMinOn hKne hψ_cont.continuousOn
        obtain ⟨wMax, hwMax_mem, hwMax_isMax⟩ :=
          hKminus_compact.exists_isMaxOn hKne hφ_cont.neg.continuousOn
        have hη_pos : 0 < ψ wMin := horth_pos wMin hwMin_mem.1 hwMin_mem.2.1 hwMin_mem.2.2
        refine ⟨max 0 (-φLin wMax / ψ wMin), le_max_left 0 _, fun w hw_orth hw_norm lam hlam ↦ ?_⟩
        by_cases hw_φ : φLin w ≤ 0
        · have hw_mem : w ∈ Kminus := ⟨hw_orth, hw_norm, hw_φ⟩
          have h1 : -φLin w ≤ -φLin wMax := hwMax_isMax hw_mem
          have h2 : ψ wMin ≤ ψ w := hwMin_isMin hw_mem
          have h3 : -φLin wMax / ψ wMin < lam := (le_max_right 0 _).trans_lt hlam
          have h4 : -φLin wMax < lam * ψ wMin := (div_lt_iff₀ hη_pos).1 h3
          have h5 : lam * ψ wMin ≤ lam * ψ w :=
            mul_le_mul_of_nonneg_left h2 ((le_max_left 0 _).trans_lt hlam).le
          linarith
        · have hlam_nonneg : 0 ≤ lam := ((le_max_left 0 _).trans_lt hlam).le
          linarith [not_le.1 hw_φ, mul_nonneg hlam_nonneg (hψ_nonneg w)]
      · rw [not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, le_rfl, fun w hw_orth hw_norm lam hlam ↦ ?_⟩
        have hφ_pos : 0 < φLin w := by
          by_contra! hle
          have hmem : w ∈ Kminus := ⟨hw_orth, hw_norm, hle⟩
          rw [hKne] at hmem
          exact hmem
        exact add_nonneg hφ_pos.le (mul_nonneg hlam.le (hψ_nonneg w))
    obtain ⟨lamBar, hlamBar_nonneg, hlamBar_spec⟩ := hthreshold
    refine ⟨lamBar, hlamBar_nonneg, fun lam hlam θ _ hθ_ne ↦ ?_⟩
    have hlam_pos : 0 < lam := hlamBar_nonneg.trans_lt hlam
    set v : EuclideanSpace ℝ (Fin K) := θ - θStar
    have hv_ne : v ≠ 0 := sub_ne_zero.2 hθ_ne
    obtain ⟨v₀, hv₀, w, hw, hvw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N) v
    have hv_eq : θ = θStar + (w + v₀) := by
      calc
        θ = θStar + (θ - θStar) := (add_sub_cancel θStar θ).symm
        _ = θStar + v := rfl
        _ = θStar + (v₀ + w) := by rw [hvw]
        _ = θStar + (w + v₀) := by rw [add_comm v₀ w]
    have hquad_id :
        (∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ) =
          (∫ x, ‖uStar x‖ ^ 2 ∂μ) + φLin v +
            ∫ x, ‖policyEval uBasis x v‖ ^ 2 ∂μ := by
      have hpt : ∀ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 =
          ‖uStar x‖ ^ 2 + 2 * ⟪uStar x, policyEval uBasis x v⟫_ℝ +
            ‖policyEval uBasis x v‖ ^ 2 := by
        intro x
        have hsum : uNom x + policyEval uBasis x θ = uStar x + policyEval uBasis x v := by
          simp only [uStar, v, policyEval_sub]
          abel
        rw [hsum, norm_add_sq_real]
      have hi1 : Integrable (fun x ↦ ‖uStar x‖ ^ 2) μ :=
        integrable_smul_restrict_of_continuousOn hS_compact hc₀_top (huStar_cont.norm.pow 2)
      have hi2 : Integrable (fun x ↦ 2 * ⟪uStar x, policyEval uBasis x v⟫_ℝ) μ :=
        (integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
          (huStar_cont.inner (continuousOn_policyEval hu v))).const_mul 2
      have hi12 : Integrable (fun x ↦ ‖uStar x‖ ^ 2 + 2 * ⟪uStar x, policyEval uBasis x v⟫_ℝ) μ :=
        hi1.add hi2
      have hi3 : Integrable (fun x ↦ ‖policyEval uBasis x v‖ ^ 2) μ :=
        integrable_smul_restrict_of_continuousOn hS_compact hc₀_top
          ((continuousOn_policyEval hu v).norm.pow 2)
      simp_rw [hpt]
      rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
      rfl
    have hquad_pos : 0 < ∫ x, ‖policyEval uBasis x v‖ ^ 2 ∂μ := by
      have hsmul : (∫ x, ‖policyEval uBasis x v‖ ^ 2 ∂μ) =
          c₀.toReal * gramianQuadForm S uBasis v := by
        simp_rw [μ, gramianQuadForm, integral_smul_measure, smul_eq_mul]
      rw [hsmul]
      exact mul_pos hc₀_pos (lt_of_lt_of_le (mul_pos hμG_pos (sq_pos_of_pos (norm_pos_iff.2 hv_ne)))
        (hbound v))
    have hpen_lb : 0 ≤ φLin v + lam * expectedHingePenalty μ a b uBasis θ := by
      have hφ_eq : φLin v = φLin w := by
        rw [hvw, map_add, hN_φ v₀ hv₀, zero_add]
      rw [hφ_eq, hv_eq]
      rcases eq_or_ne w 0 with rfl | hw_ne
      · simp only [map_zero, zero_add]
        exact mul_nonneg hlam_pos.le (expectedHingePenalty_nonneg μ a b uBasis _)
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
        set wHat : EuclideanSpace ℝ (Fin K) := (‖w‖)⁻¹ • w
        have hwHat_orth : wHat ∈ Nᗮ := Nᗮ.smul_mem _ hw
        have hwHat_norm : ‖wHat‖ = 1 := by
          simp [wHat, norm_smul, inv_mul_cancel₀ hw_pos.ne']
        have hw_eq : w = ‖w‖ • wHat := by
          simp [wHat, smul_smul, mul_inv_cancel₀ hw_pos.ne']
        have hpen1 : ‖w‖ * ψ wHat ≤
            expectedHingePenalty μ a b uBasis (θStar + (‖w‖ • wHat + v₀)) :=
          hN_pen_lb wHat hw_pos.le hv₀
        rw [← hw_eq] at hpen1
        have hφ_scale : φLin w = ‖w‖ * φLin wHat := by
          conv_lhs => rw [hw_eq]
          simp [smul_eq_mul]
        have hcomb_nonneg : 0 ≤ φLin wHat + lam * ψ wHat :=
          hlamBar_spec wHat hwHat_orth hwHat_norm lam hlam
        have h2 : ‖w‖ * (φLin wHat + lam * ψ wHat) ≤
            φLin w + lam * expectedHingePenalty μ a b uBasis (θStar + (w + v₀)) := by
          rw [mul_add, ← hφ_scale]
          have hmul_pen : ‖w‖ * (lam * ψ wHat) ≤
              lam * expectedHingePenalty μ a b uBasis (θStar + (w + v₀)) := by
            calc
              ‖w‖ * (lam * ψ wHat) = lam * (‖w‖ * ψ wHat) := by ring
              _ ≤ lam * expectedHingePenalty μ a b uBasis (θStar + (w + v₀)) :=
                  mul_le_mul_of_nonneg_left hpen1 hlam_pos.le
          linarith
        exact (mul_nonneg hw_pos.le hcomb_nonneg).trans h2
    rw [expectedPenaltyLoss, expectedPenaltyLoss, hpen_star, mul_zero, add_zero]
    change (∫ x, ‖uStar x‖ ^ 2 ∂μ) <
      (∫ x, ‖uNom x + policyEval uBasis x θ‖ ^ 2 ∂μ) + lam * expectedHingePenalty μ a b uBasis θ
    rw [hquad_id]
    linarith

end ExpectedPenalty

end PaperLib.Optimization
