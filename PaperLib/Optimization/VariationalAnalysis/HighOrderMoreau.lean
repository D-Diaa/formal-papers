/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Sequences

/-!
# High-Order Moreau Envelope, High-Order Proximal Operator, and Reference Points

Nonconvex variational theory of the high-order Moreau envelope (`HOME`) and high-order proximal
operator (`HOPE`) for exponent $p > 1$ and smoothing parameter $\gamma > 0$: `C¹` smoothness and
injectivity of the $p$-th power norm dual-gradient map, HOME/HOPE definitions and high-order
prox-boundedness, local uniform level boundedness, existence/compactness of HOPE, local
Lipschitzness and joint continuity of HOME, outer semicontinuity with value convergence,
Mordukhovich nonemptiness of `limitingSubdiff` for locally Lipschitz functions on finite-dimensional
real inner product spaces, HOPE Fermat optimality, Kecis–Thibault Fréchet and limiting
subdifferential calculus for HOME, the five-set reference-point chain, and `[Nontrivial]` /
strict-inclusion witnesses.

## Main declarations

- `VariationalAnalysis.hasFDerivAt_rpow_norm_div`, `VariationalAnalysis.contDiff_one_rpow_norm_div`,
  `VariationalAnalysis.hasFDerivAt_rpow_norm_sub_div_left`,
  `VariationalAnalysis.hasFDerivAt_rpow_norm_sub_div_right`,
  `VariationalAnalysis.norm_smul_innerSL_rpow`, `VariationalAnalysis.smul_innerSL_rpow_injective`,
  `VariationalAnalysis.continuous_smul_innerSL_rpow`.
- `VariationalAnalysis.highOrderProxObj`, `VariationalAnalysis.highOrderMoreauEnv`,
  `VariationalAnalysis.highOrderProxOp`, `VariationalAnalysis.IsHighOrderProxBounded`,
  `VariationalAnalysis.highOrderProxThreshold`,
  `VariationalAnalysis.IsLevelBoundedLocallyUniformly`,
  `VariationalAnalysis.isHighOrderProxBounded_iff_exists_rpow_lower_bound`.
- `VariationalAnalysis.isLevelBoundedLocallyUniformly_highOrderProxObj`,
  `VariationalAnalysis.lowerSemicontinuous_highOrderProxObj`,
  `VariationalAnalysis.nonempty_highOrderProxOp`, `VariationalAnalysis.isCompact_highOrderProxOp`,
  `VariationalAnalysis.exists_lipschitzOnWith_toReal_highOrderMoreauEnv_of_isBounded`,
  `VariationalAnalysis.locallyLipschitz_toReal_highOrderMoreauEnv`,
  `VariationalAnalysis.continuous_toReal_highOrderMoreauEnv`,
  `VariationalAnalysis.highOrderProxOp_outer_semicontinuous`.
- `VariationalAnalysis.nonempty_limitingSubdiff_of_lipschitzOnWith`,
  `VariationalAnalysis.nonempty_limitingSubdiff_of_locallyLipschitz`,
  `VariationalAnalysis.mem_frechetSubdiff_of_mem_highOrderProxOp`,
  `VariationalAnalysis.eq_smul_innerSL_of_mem_frechetSubdiff_highOrderMoreauEnv`,
  `VariationalAnalysis.limitingSubdiff_highOrderMoreauEnv_subset`,
  `VariationalAnalysis.limitingSubdiff_highOrderMoreauEnv_eq_singleton`,
  `VariationalAnalysis.frechetCritSet`, `VariationalAnalysis.limitingCritSet`,
  `VariationalAnalysis.proxFixedSet`, `VariationalAnalysis.iInf_highOrderMoreauEnv`,
  `VariationalAnalysis.setOf_isMinOn_highOrderMoreauEnv`,
  `VariationalAnalysis.referencePoint_chain_highOrderMoreauEnv`,
  `VariationalAnalysis.proxFixedSet_not_subset_isMinOn_cos`,
  `VariationalAnalysis.frechetCritSet_not_subset_proxFixedSet_quartic`.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### `C¹` Smoothness of the `p`-th Power Norm Potential -/

section NormPotentialSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space, `z ↦ ‖z‖ ^ p / p` (`1 < p`) has Fréchet derivative
`‖x‖ ^ (p - 2) • innerSL ℝ x` at every `x : E`. -/
theorem hasFDerivAt_rpow_norm_div (x : E) {p : ℝ} (hp : 1 < p) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ p / p) ((‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  convert (hasFDerivAt_norm_rpow x hp).const_mul p⁻¹ using 1
  · ext z; rw [div_eq_inv_mul]
  · ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hp0]

/-- On any real inner product space, `z ↦ ‖z‖ ^ p / p` is `C¹` for `1 < p`. -/
theorem contDiff_one_rpow_norm_div {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun z : E ↦ ‖z‖ ^ p / p) :=
  (contDiff_norm_rpow hp).div_const p

/-- Exact Fréchet derivative of `u ↦ ‖u - y‖ ^ p / (p * γ)` (`1 < p`, `0 < γ`) at `x`. -/
theorem hasFDerivAt_rpow_norm_sub_div_left (x y : E) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    HasFDerivAt (fun u : E ↦ ‖u - y‖ ^ p / (p * γ))
      (((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)) x := by
  convert ((hasFDerivAt_rpow_norm_div (x - y) hp).comp x
    ((hasFDerivAt_id x).sub_const y)).const_mul (1 / γ) using 1
  · ext u; dsimp only [Function.comp_apply, id_eq]; field_simp [hγ.ne', (zero_lt_one.trans hp).ne']
  · ext v; simp only [smul_apply, ContinuousLinearMap.comp_id, smul_eq_mul]; ring

/-- Exact Fréchet derivative of `v ↦ ‖x - v‖ ^ p / (p * γ)` (`1 < p`, `0 < γ`) at `y`. -/
theorem hasFDerivAt_rpow_norm_sub_div_right (x y : E) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    HasFDerivAt (fun v : E ↦ ‖x - v‖ ^ p / (p * γ))
      (-(((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y))) y := by
  have hsub : HasFDerivAt (fun v : E ↦ x - v) (-(ContinuousLinearMap.id ℝ E)) y := by
    simpa [sub_eq_add_neg] using (hasFDerivAt_id y).neg.const_add x
  convert ((hasFDerivAt_rpow_norm_div (x - y) hp).comp y hsub).const_mul (1 / γ) using 1
  · ext v; dsimp only [Function.comp_apply]; field_simp [hγ.ne', (zero_lt_one.trans hp).ne']
  · ext w; simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]; ring

/-- The shifted potential `u ↦ ‖u - y‖ ^ p / (p * γ)` is `C¹` for `1 < p`. -/
theorem contDiff_one_rpow_norm_sub_div_left (y : E) {p γ : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun u : E ↦ ‖u - y‖ ^ p / (p * γ)) :=
  ((contDiff_norm_rpow hp).comp (contDiff_id.sub contDiff_const)).div_const (p * γ)

/-- The shifted potential `v ↦ ‖x - v‖ ^ p / (p * γ)` is `C¹` for `1 < p`. -/
theorem contDiff_one_rpow_norm_sub_div_right (x : E) {p γ : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun v : E ↦ ‖x - v‖ ^ p / (p * γ)) :=
  ((contDiff_norm_rpow hp).comp (contDiff_const.sub contDiff_id)).div_const (p * γ)

/-- Operator norm of `((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z`. -/
theorem norm_smul_innerSL_rpow (z : E) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    ‖((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z‖ = (1 / γ) * ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (sub_pos.2 hp).ne']
  · rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← Real.rpow_add_one (norm_pos_iff.2 hz).ne']; ring_nf

/-- For `1 < p` and `0 < γ`, `((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z = 0` iff `z = 0`. -/
theorem smul_innerSL_rpow_eq_zero_iff (z : E) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    ((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_smul_innerSL_rpow z hp hγ, mul_eq_zero,
    or_iff_right (one_div_pos.2 hγ).ne', Real.rpow_eq_zero (norm_nonneg z) (sub_pos.2 hp).ne',
    norm_eq_zero]

/-- For `1 < p` and `0 < γ`, `z ↦ ((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z` is injective. -/
theorem smul_innerSL_rpow_injective {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    Function.Injective (fun z : E ↦ ((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z) := by
  intro z₁ z₂ h; dsimp only at h
  have hnorm : (1 / γ) * ‖z₁‖ ^ (p - 1) = (1 / γ) * ‖z₂‖ ^ (p - 1) := by
    rw [← norm_smul_innerSL_rpow z₁ hp hγ, ← norm_smul_innerSL_rpow z₂ hp hγ, h]
  have hneq : ‖z₁‖ = ‖z₂‖ :=
    (Real.rpow_left_inj (norm_nonneg z₁) (norm_nonneg z₂) (sub_pos.2 hp).ne').1
      (mul_left_cancel₀ (one_div_pos.2 hγ).ne' hnorm)
  by_cases hz₁ : z₁ = 0
  · subst hz₁; rw [norm_zero, eq_comm, norm_eq_zero] at hneq; exact hneq.symm
  · have hc_pos : 0 < (1 / γ) * ‖z₁‖ ^ (p - 2) := by
      have : 0 < ‖z₁‖ := norm_pos_iff.2 hz₁; positivity
    rw [← hneq] at h
    have hself := congrArg (fun f : E →L[ℝ] ℝ ↦ f (z₁ - z₂)) (smul_right_injective _ hc_pos.ne' h)
    simp only [innerSL_apply_apply] at hself
    have hsq : ‖z₁ - z₂‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hself, sub_self]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-- For `1 < p` and `0 < γ`, `z ↦ ((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z` is continuous. -/
theorem continuous_smul_innerSL_rpow {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    Continuous (fun z : E ↦ ((1 / γ) * ‖z‖ ^ (p - 2)) • innerSL ℝ z) :=
  ((contDiff_one_rpow_norm_sub_div_left (0 : E) (γ := γ) hp).continuous_fderiv
    one_ne_zero).congr fun z ↦ by
      simpa only [sub_zero] using (hasFDerivAt_rpow_norm_sub_div_left z 0 hp hγ).fderiv

end NormPotentialSmoothness

/-! ### High-Order Moreau Envelope, Proximal Operator, and Prox-Boundedness -/

section HomeHopeDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The penalized auxiliary objective `y ↦ φ y + ‖x - y‖ ^ p / (p * γ)`. -/
noncomputable def highOrderProxObj (φ : E → EReal) (p γ : ℝ) (x y : E) : EReal :=
  φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.highOrderProxObj`. -/
theorem highOrderProxObj_def (φ : E → EReal) (p γ : ℝ) :
    highOrderProxObj φ p γ = fun x y ↦ φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem highOrderProxObj_apply (φ : E → EReal) (p γ : ℝ) (x y : E) :
    highOrderProxObj φ p γ x y = φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal) := rfl

/-- The *high-order Moreau envelope* (`HOME`) `φ_γ^p(x) := ⨅ y, (φ y + ‖x - y‖ ^ p / (p * γ))`. -/
noncomputable def highOrderMoreauEnv (φ : E → EReal) (p γ : ℝ) (x : E) : EReal :=
  ⨅ y : E, highOrderProxObj φ p γ x y

/-- Definitional unfolding of `VariationalAnalysis.highOrderMoreauEnv`. -/
theorem highOrderMoreauEnv_def (φ : E → EReal) (p γ : ℝ) :
    highOrderMoreauEnv φ p γ = fun x ↦ ⨅ y : E, highOrderProxObj φ p γ x y := rfl

theorem highOrderMoreauEnv_eq_iInf (φ : E → EReal) (p γ : ℝ) (x : E) :
    highOrderMoreauEnv φ p γ x = ⨅ y : E, highOrderProxObj φ p γ x y := rfl

theorem highOrderMoreauEnv_le (φ : E → EReal) (p γ : ℝ) (x y : E) :
    highOrderMoreauEnv φ p γ x ≤ highOrderProxObj φ p γ x y :=
  iInf_le (highOrderProxObj φ p γ x) y

theorem le_highOrderMoreauEnv_iff {φ : E → EReal} {p γ : ℝ} {x : E} {c : EReal} :
    c ≤ highOrderMoreauEnv φ p γ x ↔ ∀ y : E, c ≤ highOrderProxObj φ p γ x y :=
  le_iInf_iff

/-- Majorizer inequality: for `0 < p`, `highOrderMoreauEnv φ p γ x ≤ φ x`. -/
theorem highOrderMoreauEnv_le_self (φ : E → EReal) {p γ : ℝ} (hp : 0 < p) (x : E) :
    highOrderMoreauEnv φ p γ x ≤ φ x := by
  simpa [highOrderProxObj_apply, Real.zero_rpow hp.ne'] using highOrderMoreauEnv_le φ p γ x x

/-- For a proper potential `φ`, `highOrderMoreauEnv φ p γ x ≠ ⊤` everywhere. -/
theorem highOrderMoreauEnv_ne_top {φ : E → EReal} (hφ : IsProperPotential φ)
    (p γ : ℝ) (x : E) : highOrderMoreauEnv φ p γ x ≠ ⊤ :=
  let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  ne_top_of_le_ne_top (EReal.add_ne_top hz₀ (EReal.coe_ne_top _)) (highOrderMoreauEnv_le φ p γ x z₀)

/-- Antitonicity of `highOrderMoreauEnv` in `γ > 0` for `0 < p`. -/
theorem highOrderMoreauEnv_antitone_gamma (φ : E → EReal) {p γ₁ γ₂ : ℝ}
    (hp : 0 < p) (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) (x : E) :
    highOrderMoreauEnv φ p γ₂ x ≤ highOrderMoreauEnv φ p γ₁ x :=
  iInf_mono fun y ↦ add_le_add_right (EReal.coe_le_coe_iff.2 <|
    div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p) (mul_pos hp hγ₁)
      (mul_le_mul_of_nonneg_left hle hp.le)) (φ y)

/-- The *high-order proximal operator* (`HOPE`) `prox_{γ φ}^p(x)`: the set of minimizers `y`
attaining the finite value `highOrderMoreauEnv φ p γ x` (empty when the envelope is infinite). -/
def highOrderProxOp (φ : E → EReal) (p γ : ℝ) (x : E) : Set E :=
  {y : E | highOrderMoreauEnv φ p γ x ≠ ⊥ ∧ highOrderMoreauEnv φ p γ x ≠ ⊤ ∧
    highOrderProxObj φ p γ x y = highOrderMoreauEnv φ p γ x}

/-- Definitional unfolding of `VariationalAnalysis.highOrderProxOp`. -/
theorem highOrderProxOp_def (φ : E → EReal) (p γ : ℝ) (x : E) :
    highOrderProxOp φ p γ x =
      {y : E | highOrderMoreauEnv φ p γ x ≠ ⊥ ∧ highOrderMoreauEnv φ p γ x ≠ ⊤ ∧
        highOrderProxObj φ p γ x y = highOrderMoreauEnv φ p γ x} := rfl

@[simp, grind =]
theorem mem_highOrderProxOp_iff {φ : E → EReal} {p γ : ℝ} {x y : E} :
    y ∈ highOrderProxOp φ p γ x ↔
      highOrderMoreauEnv φ p γ x ≠ ⊥ ∧ highOrderMoreauEnv φ p γ x ≠ ⊤ ∧
        highOrderProxObj φ p γ x y = highOrderMoreauEnv φ p γ x := Iff.rfl

theorem highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) : highOrderMoreauEnv φ p γ x ≠ ⊥ := hy.1

theorem highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) : highOrderMoreauEnv φ p γ x ≠ ⊤ := hy.2.1

theorem apply_ne_bot_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) : φ y ≠ ⊥ := fun hbot ↦ by
  have h := hy.2.2; rw [highOrderProxObj_apply, hbot, EReal.bot_add] at h; exact hy.1 h.symm

theorem apply_ne_top_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) : φ y ≠ ⊤ := fun htop ↦ by
  have h := hy.2.2
  rw [highOrderProxObj_apply, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact hy.2.1 h.symm

/-- Every `y ∈ highOrderProxOp φ p γ x` globally minimizes `highOrderProxObj φ p γ x`. -/
theorem isMinOn_highOrderProxObj_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) : IsMinOn (highOrderProxObj φ p γ x) Set.univ y :=
  isMinOn_univ_iff.2 fun z ↦ hy.2.2.le.trans (highOrderMoreauEnv_le φ p γ x z)

/-- A global minimizer of `highOrderProxObj φ p γ x` with finite value lies in
`highOrderProxOp φ p γ x`. -/
theorem mem_highOrderProxOp_of_isMinOn {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hbot : highOrderProxObj φ p γ x y ≠ ⊥) (htop : highOrderProxObj φ p γ x y ≠ ⊤)
    (hmin : IsMinOn (highOrderProxObj φ p γ x) Set.univ y) : y ∈ highOrderProxOp φ p γ x := by
  have heq : highOrderProxObj φ p γ x y = highOrderMoreauEnv φ p γ x :=
    le_antisymm (le_iInf fun z ↦ isMinOn_univ_iff.1 hmin z) (highOrderMoreauEnv_le φ p γ x y)
  exact ⟨heq ▸ hbot, heq ▸ htop, heq⟩

/-- Real-valued attainment identity for `y ∈ highOrderProxOp φ p γ x`. -/
theorem toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ} {x y : E}
    (hy : y ∈ highOrderProxOp φ p γ x) :
    (highOrderMoreauEnv φ p γ x).toReal = (φ y).toReal + ‖x - y‖ ^ p / (p * γ) := by
  conv_lhs =>
    rw [← hy.2.2, highOrderProxObj_apply,
      ← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hy)
        (apply_ne_bot_of_mem_highOrderProxOp hy), ← EReal.coe_add]
  exact EReal.toReal_coe _

/-- A functional `φ : E → EReal` is *high-order prox-bounded of order `p`* if there exist `γ > 0`
and `x : E` such that `highOrderMoreauEnv φ p γ x > ⊥`. -/
def IsHighOrderProxBounded (φ : E → EReal) (p : ℝ) : Prop :=
  ∃ γ > (0 : ℝ), ∃ x : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ x

/-- Definitional unfolding of `VariationalAnalysis.IsHighOrderProxBounded`. -/
theorem isHighOrderProxBounded_def (φ : E → EReal) (p : ℝ) :
    IsHighOrderProxBounded φ p =
      (∃ γ > (0 : ℝ), ∃ x : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ x) := rfl

@[simp, grind =]
theorem isHighOrderProxBounded_iff {φ : E → EReal} {p : ℝ} :
    IsHighOrderProxBounded φ p ↔
      ∃ γ > (0 : ℝ), ∃ x : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ x := Iff.rfl

/-- The *threshold of high-order prox-boundedness* `γ^{φ, p} ∈ [0, ∞]`. -/
noncomputable def highOrderProxThreshold (φ : E → EReal) (p : ℝ) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ t = ENNReal.ofReal γ ∧
    ∃ x : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ x}

/-- Definitional unfolding of `VariationalAnalysis.highOrderProxThreshold`. -/
theorem highOrderProxThreshold_def (φ : E → EReal) (p : ℝ) :
    highOrderProxThreshold φ p =
      sSup {t : ℝ≥0∞ | ∃ γ : ℝ, 0 < γ ∧ t = ENNReal.ofReal γ ∧
        ∃ x : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ x} := rfl

/-- `φ` is high-order prox-bounded of order `p` iff `0 < highOrderProxThreshold φ p`. -/
theorem isHighOrderProxBounded_iff_pos_threshold {φ : E → EReal} {p : ℝ} :
    IsHighOrderProxBounded φ p ↔ 0 < highOrderProxThreshold φ p := by
  rw [highOrderProxThreshold_def, lt_sSup_iff]
  exact ⟨fun ⟨γ, hγ, x, hx⟩ ↦ ⟨ENNReal.ofReal γ, ⟨γ, hγ, rfl, x, hx⟩, ENNReal.ofReal_pos.2 hγ⟩,
    fun ⟨_, ⟨γ, hγ, rfl, x, hx⟩, _⟩ ↦ ⟨γ, hγ, x, hx⟩⟩

/-- For any `γ` below `highOrderProxThreshold φ p`, there exists `γ' > γ` witnessing finiteness
from below at some `x'`. -/
theorem exists_gt_of_lt_highOrderProxThreshold {φ : E → EReal} {p γ : ℝ}
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    ∃ γ' : ℝ, γ < γ' ∧ 0 < γ' ∧ ∃ x' : E, (⊥ : EReal) < highOrderMoreauEnv φ p γ' x' := by
  rw [highOrderProxThreshold_def, lt_sSup_iff] at hγ_lt
  rcases hγ_lt with ⟨_, ⟨γ', hγ'_pos, rfl, x', hx'⟩, hlt⟩
  exact ⟨γ', (ENNReal.ofReal_lt_ofReal_iff hγ'_pos).1 hlt, hγ'_pos, x', hx'⟩

/-- Every functional bounded below by a real constant has `highOrderProxThreshold φ p = ⊤`
for every `p > 0`. -/
theorem highOrderProxThreshold_eq_top_of_bddBelow {φ : E → EReal} {p c : ℝ}
    (hp : 0 < p) (hc : ∀ y : E, (c : EReal) ≤ φ y) : highOrderProxThreshold φ p = ⊤ := by
  rw [highOrderProxThreshold_def, sSup_eq_top]; intro b hb
  have hbr : b < ENNReal.ofReal (b.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  refine ⟨ENNReal.ofReal (b.toReal + 1), ⟨b.toReal + 1, by positivity, rfl, 0, ?_⟩, hbr⟩
  exact (EReal.bot_lt_coe c).trans_le <| le_highOrderMoreauEnv_iff.2 fun y ↦
    (hc y).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring,
    Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at hconv
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2p.le
  have hlhs : 2 ^ p * ((a + b) ^ p / 2 ^ p) = (a + b) ^ p := by field_simp [h2p.ne']
  have hrhs : 2 ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  linarith

private lemma exists_coe_le_of_bot_lt {z : EReal} (hz : (⊥ : EReal) < z) :
    ∃ ℓ : ℝ, (ℓ : EReal) ≤ z := by
  rcases eq_or_ne z ⊤ with rfl | htop
  · exact ⟨0, le_top⟩
  · exact ⟨z.toReal, (EReal.coe_toReal htop hz.ne').le⟩

/-- Characterization of high-order prox-boundedness for `1 < p`: `φ` is high-order prox-bounded of
order `p` iff it admits a minorant `y ↦ b - c * ‖y‖ ^ p` with `c ≥ 0`. -/
theorem isHighOrderProxBounded_iff_exists_rpow_lower_bound {φ : E → EReal} {p : ℝ} (hp : 1 < p) :
    IsHighOrderProxBounded φ p ↔
      ∃ c ≥ (0 : ℝ), ∃ b : ℝ, ∀ y : E, ((b - c * ‖y‖ ^ p : ℝ) : EReal) ≤ φ y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · rintro ⟨γ, hγ, x₀, hx₀⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_coe_le_of_bot_lt hx₀
    let c : ℝ := 2 ^ (p - 1) / (p * γ)
    refine ⟨c, by positivity, ℓ₀ - c * ‖x₀‖ ^ p, fun y ↦ ?_⟩
    have hle := hℓ₀.trans (highOrderMoreauEnv_le φ p γ x₀ y); rw [highOrderProxObj_apply] at hle
    have hnorm := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x₀ y) hp0.le).trans
      (add_rpow_le_two_rpow_mul (norm_nonneg x₀) (norm_nonneg y) hp.le)
    have hdiv : ‖x₀ - y‖ ^ p / (p * γ) ≤ c * ‖x₀‖ ^ p + c * ‖y‖ ^ p := by
      have h1 := div_le_div_of_nonneg_right hnorm (mul_pos hp0 hγ).le
      dsimp only [c]; linarith [show 2 ^ (p - 1) * (‖x₀‖ ^ p + ‖y‖ ^ p) / (p * γ) =
        2 ^ (p - 1) / (p * γ) * ‖x₀‖ ^ p + 2 ^ (p - 1) / (p * γ) * ‖y‖ ^ p by ring]
    generalize hφy : φ y = z at hle ⊢
    induction z with
    | bot => rw [EReal.bot_add] at hle; exact False.elim (EReal.coe_ne_bot ℓ₀ (le_bot_iff.1 hle))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle; rw [EReal.coe_le_coe_iff]; linarith
  · rintro ⟨c, hc, b, hmin⟩
    let γ : ℝ := 1 / (p * (c + 1))
    refine ⟨γ, by positivity, 0,
      (EReal.bot_lt_coe b).trans_le (le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)⟩
    refine (?_ : (b : EReal) ≤ ((b - c * ‖y‖ ^ p : ℝ) : EReal) +
      ((‖0 - y‖ ^ p / (p * γ) : ℝ) : EReal)).trans (add_le_add_left (hmin y) _)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, zero_sub, norm_neg,
      show ‖y‖ ^ p / (p * γ) = (c + 1) * ‖y‖ ^ p by
        dsimp only [γ]; field_simp [hp0.ne', (by linarith : (0 : ℝ) < c + 1).ne']]
    nlinarith [Real.rpow_nonneg (norm_nonneg y) p]

/-- Rockafellar–Wets local uniform level boundedness of `f : X × F → EReal` in the second variable
locally uniformly in the first. -/
def IsLevelBoundedLocallyUniformly {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F]
    (f : X × F → EReal) : Prop :=
  ∀ (x₀ : X) (α : ℝ), ∃ V ∈ 𝓝 x₀, ∃ B : Set F, Bornology.IsBounded B ∧
    ∀ x ∈ V, ∀ y : F, f (x, y) ≤ (α : EReal) → y ∈ B

/-- Definitional unfolding of `VariationalAnalysis.IsLevelBoundedLocallyUniformly`. -/
theorem isLevelBoundedLocallyUniformly_def {X F : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] (f : X × F → EReal) :
    IsLevelBoundedLocallyUniformly f =
      (∀ (x₀ : X) (α : ℝ), ∃ V ∈ 𝓝 x₀, ∃ B : Set F, Bornology.IsBounded B ∧
        ∀ x ∈ V, ∀ y : F, f (x, y) ≤ (α : EReal) → y ∈ B) := rfl

@[simp, grind =]
theorem isLevelBoundedLocallyUniformly_iff {X F : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] {f : X × F → EReal} :
    IsLevelBoundedLocallyUniformly f ↔
      ∀ (x₀ : X) (α : ℝ), ∃ V ∈ 𝓝 x₀, ∃ B : Set F, Bornology.IsBounded B ∧
        ∀ x ∈ V, ∀ y : F, f (x, y) ≤ (α : EReal) → y ∈ B := Iff.rfl

/-- Norm-radius characterization of `VariationalAnalysis.IsLevelBoundedLocallyUniformly`. -/
theorem isLevelBoundedLocallyUniformly_iff_exists_norm_le {X F : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] {f : X × F → EReal} :
    IsLevelBoundedLocallyUniformly f ↔
      ∀ (x₀ : X) (α : ℝ), ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
        ∀ x ∈ V, ∀ y : F, f (x, y) ≤ (α : EReal) → ‖y‖ ≤ R := by
  refine ⟨fun h x₀ α ↦ ?_, fun h x₀ α ↦ ?_⟩
  · obtain ⟨V, hV, B, hB, hsub⟩ := h x₀ α; obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : F)
    exact ⟨V, hV, R, fun x hx y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsub x hx y hy)⟩
  · obtain ⟨V, hV, R, hR⟩ := h x₀ α
    exact ⟨V, hV, Metric.closedBall (0 : F) R, Metric.isBounded_closedBall, fun x hx y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx y hy⟩

end HomeHopeDefs

/-! ### Uniform Level Boundedness, Existence, Local Lipschitzness, and Outer Semicontinuity -/

section HomeHopeRegularity

private lemma lowerSemicontinuousAt_add_coe {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {g : α → ℝ} {z₀ : α}
    (hf : LowerSemicontinuousAt f z₀) (hg : ContinuousAt g z₀) :
    LowerSemicontinuousAt (fun z ↦ f z + (g z : EReal)) z₀ := by
  intro c hc; change c < f z₀ + (g z₀ : EReal) at hc
  generalize hfz : f z₀ = w at hc
  induction w with
  | bot => rw [EReal.bot_add] at hc; exact False.elim (not_lt_bot hc)
  | top =>
    obtain ⟨r, hcr⟩ : ∃ r : ℝ, c < (r : EReal) := by
      induction c with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => simp [EReal.top_add_of_ne_bot] at hc
      | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have h1 := (tendsto_order.1 hg.tendsto).1 (g z₀ - 1) (by linarith)
    have h2 := hf _ (by
      change ((r - g z₀ + 1 : ℝ) : EReal) < f z₀; rw [hfz]; exact EReal.coe_lt_top _)
    filter_upwards [h1, h2] with z hz1 hz2
    refine hcr.trans_le ((?_ : (r : EReal) ≤ ((r - g z₀ + 1 : ℝ) : EReal) + (g z : EReal)).trans
      (add_le_add_left hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  | coe s =>
    rw [← EReal.coe_add] at hc
    obtain ⟨a, hca, ha_lt⟩ : ∃ a : ℝ, c < (a : EReal) ∧ a < s + g z₀ := by
      induction c with
      | bot => exact ⟨s + g z₀ - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt hc)
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hc
        exact ⟨(r + (s + g z₀)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let δ : ℝ := (s + g z₀ - a) / 2
    have h1 : ∀ᶠ z in 𝓝 z₀, g z₀ - δ < g z :=
      (tendsto_order.1 hg.tendsto).1 (g z₀ - δ) (by dsimp only [δ]; linarith)
    have h2 : ∀ᶠ z in 𝓝 z₀, ((s - δ : ℝ) : EReal) < f z :=
      hf _ (by change ((s - δ : ℝ) : EReal) < f z₀; rw [hfz, EReal.coe_lt_coe_iff]
               dsimp only [δ]; linarith)
    filter_upwards [h1, h2] with z hz1 hz2
    refine hca.trans_le ((?_ : (a : EReal) ≤ ((s - δ : ℝ) : EReal) + (g z : EReal)).trans
      (add_le_add_left hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [δ] at hz1 ⊢; linarith

private lemma exists_joint_level_bound_highOrderProxObj {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {p γ₀ : ℝ} (hp : 1 < p) (hγ₀ : 0 < γ₀)
    (hγ₀_lt : ENNReal.ofReal γ₀ < highOrderProxThreshold φ p) (x₀ : E) (α : ℝ) :
    ∃ γ_hi : ℝ, γ₀ < γ_hi ∧ ENNReal.ofReal γ_hi < highOrderProxThreshold φ p ∧ ∃ R : ℝ, 0 ≤ R ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ γ ∈ Set.Ioo (γ₀ / 2) γ_hi, ∀ y : E,
        highOrderProxObj φ p γ x y ≤ (α : EReal) → ‖y‖ ≤ R := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨γ₁, hγ₀γ₁, hγ₁_pos, x₁, hx₁⟩ := exists_gt_of_lt_highOrderProxThreshold hγ₀_lt
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_coe_le_of_bot_lt hx₁
  let γ_hi : ℝ := (γ₀ + γ₁) / 2
  have hγ₀_hi : γ₀ < γ_hi := by dsimp only [γ_hi]; linarith
  have hγ_hi_pos : 0 < γ_hi := hγ₀.trans hγ₀_hi
  have hγ_hi_lt : γ_hi < γ₁ := by dsimp only [γ_hi]; linarith
  have hγ_hi_thresh : ENNReal.ofReal γ_hi < highOrderProxThreshold φ p :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hγ₁_pos).2 hγ_hi_lt)
      (by rw [highOrderProxThreshold_def]; exact le_sSup ⟨γ₁, hγ₁_pos, rfl, x₁, hx₁⟩)
  let M : ℝ := max (‖x₀‖ + 1) ‖x₁‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg x₁) (le_max_right _ _)
  have hL_pos : 0 < 1 / (p * γ_hi) - 1 / (p * γ₁) := sub_pos.2
    (one_div_lt_one_div_of_lt (mul_pos hp0 hγ_hi_pos) (mul_lt_mul_of_pos_left hγ_hi_lt hp0))
  have hlim_sub : Tendsto (fun t : ℝ ↦ (1 - M / t) ^ p / (p * γ_hi)) atTop
      (𝓝 (1 / (p * γ_hi))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - M / t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id (a := M))
    simpa [Real.one_rpow] using (h1.rpow_const (Or.inl one_ne_zero)).div_const (p * γ_hi)
  have hlim_add : Tendsto (fun t : ℝ ↦ (1 + M / t) ^ p / (p * γ₁)) atTop (𝓝 (1 / (p * γ₁))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + M / t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id (a := M))
    simpa [Real.one_rpow] using (h1.rpow_const (Or.inl one_ne_zero)).div_const (p * γ₁)
  have hlim : Tendsto (fun t : ℝ ↦
      (1 - M / t) ^ p / (p * γ_hi) - (1 + M / t) ^ p / (p * γ₁) - (α - ℓ₂) / t ^ p)
      atTop (𝓝 (1 / (p * γ_hi) - 1 / (p * γ₁))) := by
    simpa only [sub_zero] using
      (hlim_sub.sub hlim_add).sub (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp0))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 0 hL_pos)
  refine ⟨γ_hi, hγ₀_hi, hγ_hi_thresh, max (max R₀ (M + 1)) 0, le_max_right _ _,
    fun x hx γ hγ y hy ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hy_gt_M : M < ‖y‖ := lt_of_lt_of_le (by linarith : M < M + 1)
    ((le_max_right R₀ (M + 1)).trans ((le_max_left _ 0).trans hgt.le))
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hM_nonneg hy_gt_M
  have hpos_expr := hR₀ ‖y‖ ((le_max_left R₀ (M + 1)).trans ((le_max_left _ 0).trans hgt.le))
  have hle₁ := hℓ₂.trans (highOrderMoreauEnv_le φ p γ₁ x₁ y)
  have hφy_bot : φ y ≠ ⊥ := fun hbot ↦ by
    rw [highOrderProxObj_apply, hbot, EReal.bot_add] at hle₁
    exact EReal.coe_ne_bot ℓ₂ (le_bot_iff.1 hle₁)
  have hφy_top : φ y ≠ ⊤ := fun htop ↦ by
    rw [highOrderProxObj_apply, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hy
    exact EReal.coe_ne_top α (top_le_iff.1 hy)
  rw [highOrderProxObj_apply, ← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hy hle₁
  have hdiff : ‖x - y‖ ^ p / (p * γ_hi) - ‖x₁ - y‖ ^ p / (p * γ₁) ≤ α - ℓ₂ := by
    have hγ_le := div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg (x - y)) p)
      (mul_pos hp0 (lt_trans (half_pos hγ₀) hγ.1)) (mul_le_mul_of_nonneg_left hγ.2.le hp0.le)
    linarith
  have hx_norm : ‖x‖ ≤ M := by
    have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact ((norm_sub_norm_le x x₀ |> fun h ↦ by linarith) : ‖x‖ ≤ ‖x₀‖ + 1).trans (le_max_left _ _)
  have hlb : ‖y‖ - M ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le y x; rw [norm_sub_rev y x] at h; linarith
  have hub : ‖x₁ - y‖ ≤ ‖y‖ + M :=
    (norm_sub_le x₁ y).trans (by linarith [le_max_right (‖x₀‖ + 1) ‖x₁‖])
  have hcomb : (‖y‖ - M) ^ p / (p * γ_hi) - (‖y‖ + M) ^ p / (p * γ₁) ≤ α - ℓ₂ := by
    have h1 := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.2 hy_gt_M.le) hlb hp0.le) (mul_pos hp0 hγ_hi_pos).le
    have h2 := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hub hp0.le) (mul_pos hp0 hγ₁_pos).le
    linarith
  have hdiv_all := div_le_div_of_nonneg_right hcomb (Real.rpow_pos_of_pos hy_pos p).le
  have hrew₁ : (‖y‖ - M) ^ p / (p * γ_hi) / ‖y‖ ^ p = (1 - M / ‖y‖) ^ p / (p * γ_hi) := by
    rw [div_right_comm, ← Real.div_rpow (sub_nonneg.2 hy_gt_M.le) hy_pos.le, sub_div,
      div_self hy_pos.ne']
  have hrew₂ : (‖y‖ + M) ^ p / (p * γ₁) / ‖y‖ ^ p = (1 + M / ‖y‖) ^ p / (p * γ₁) := by
    rw [div_right_comm, ← Real.div_rpow (add_nonneg hy_pos.le hM_nonneg) hy_pos.le, add_div,
      div_self hy_pos.ne']
  rw [sub_div, hrew₁, hrew₂] at hdiv_all; linarith

/-- **Local uniform level boundedness of the high-order proximal objective** (`1 < p`,
`0 < γ < highOrderProxThreshold φ p`). -/
theorem isLevelBoundedLocallyUniformly_highOrderProxObj {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    IsLevelBoundedLocallyUniformly (fun q : E × E ↦ highOrderProxObj φ p γ q.1 q.2) :=
  isLevelBoundedLocallyUniformly_iff_exists_norm_le.2 fun x₀ α ↦ by
    obtain ⟨γ_hi, hγ_hi, _, R, _, hbound⟩ :=
      exists_joint_level_bound_highOrderProxObj hp hγ hγ_lt x₀ α
    exact ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, R,
      fun x hx y hy ↦ hbound x hx γ ⟨half_lt_self hγ, hγ_hi⟩ y hy⟩

/-- Joint lower semicontinuity of `(x, y) ↦ highOrderProxObj φ p γ x y` for lsc `φ` and `0 < p`. -/
theorem lowerSemicontinuous_highOrderProxObj {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} (hlsc : LowerSemicontinuous φ) {p : ℝ} (hp : 0 < p) (γ : ℝ) :
    LowerSemicontinuous (fun q : E × E ↦ highOrderProxObj φ p γ q.1 q.2) := fun q₀ ↦
  lowerSemicontinuousAt_add_coe ((hlsc.comp continuous_snd) q₀)
    ((((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hp.le).div_const
      (p * γ)).continuousAt)

private lemma lowerSemicontinuousAt_joint_highOrderProxObj {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} (hlsc : LowerSemicontinuous φ) {p : ℝ} (hp : 0 < p) {x y : E} {γ : ℝ}
    (hγ : 0 < γ) :
    LowerSemicontinuousAt (fun q : (E × ℝ) × E ↦ highOrderProxObj φ p q.1.2 q.1.1 q.2)
      ((x, γ), y) := by
  refine lowerSemicontinuousAt_add_coe ((hlsc.comp continuous_snd) ((x, γ), y)) ?_
  have hnum : ContinuousAt (fun q : (E × ℝ) × E ↦ ‖q.1.1 - q.2‖ ^ p) ((x, γ), y) :=
    ((continuous_fst.fst'.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hp.le).continuousAt
  exact hnum.div ((continuous_const.mul (continuous_snd.comp continuous_fst)).continuousAt)
    (mul_pos hp hγ).ne'

section FiniteDimensionalHome

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence of high-order proximal points**: `highOrderProxOp φ p γ x` is nonempty for every
`x : E`. -/
theorem nonempty_highOrderProxOp {φ : E → EReal} (hφ : IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) (x : E) :
    (highOrderProxOp φ p γ x).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  let α : ℝ := (φ z₀).toReal + ‖x - z₀‖ ^ p / (p * γ)
  have hz₀_val : highOrderProxObj φ p γ x z₀ = (α : EReal) := by
    rw [highOrderProxObj_apply, ← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_add]
  obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1
    (isLevelBoundedLocallyUniformly_highOrderProxObj hp hγ hγ_lt)) x α
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : E) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR x (mem_of_mem_nhds hV) z₀ hz₀_val.le
  have hlsc_y : LowerSemicontinuous (highOrderProxObj φ p γ x) :=
    (lowerSemicontinuous_highOrderProxObj hlsc (zero_lt_one.trans hp) γ).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨y, _, hy_min⟩ :=
    (hlsc_y.lowerSemicontinuousOn (Metric.closedBall (0 : E) R)).exists_isMinOn
      ⟨z₀, hz₀_mem⟩ (isCompact_closedBall (0 : E) R)
  have hglobal : IsMinOn (highOrderProxObj φ p γ x) Set.univ y := isMinOn_univ_iff.2 fun z ↦ by
    by_cases hz : highOrderProxObj φ p γ x z ≤ (α : EReal)
    · refine hy_min ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x (mem_of_mem_nhds hV) z hz
    · push Not at hz; exact (hy_min hz₀_mem).trans (hz₀_val.le.trans hz.le)
  have hy_bot : highOrderProxObj φ p γ x y ≠ ⊥ := by
    rw [highOrderProxObj_apply]; exact EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot y, EReal.coe_ne_bot _⟩
  exact ⟨y, mem_highOrderProxOp_of_isMinOn hy_bot
    (ne_top_of_le_ne_top (EReal.coe_ne_top α) ((hy_min hz₀_mem).trans hz₀_val.le)) hglobal⟩

/-- Finiteness from below of `highOrderMoreauEnv`. -/
theorem highOrderMoreauEnv_ne_bot {φ : E → EReal} (hφ : IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) (x : E) :
    highOrderMoreauEnv φ p γ x ≠ ⊥ :=
  let ⟨_, hy⟩ := nonempty_highOrderProxOp hφ hlsc hp hγ hγ_lt x
  highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hy

/-- Compactness of `highOrderProxOp φ p γ x` for every `x : E`. -/
theorem isCompact_highOrderProxOp {φ : E → EReal} (hφ : IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) (x : E) :
    IsCompact (highOrderProxOp φ p γ x) := by
  have hbot := highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x
  have htop := highOrderMoreauEnv_ne_top hφ p γ x
  set α : ℝ := (highOrderMoreauEnv φ p γ x).toReal
  have hα : (α : EReal) = highOrderMoreauEnv φ p γ x := EReal.coe_toReal htop hbot
  obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1
    (isLevelBoundedLocallyUniformly_highOrderProxObj hp hγ hγ_lt)) x α
  have hsub : highOrderProxOp φ p γ x ⊆ Metric.closedBall (0 : E) R := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR x (mem_of_mem_nhds hV) y (hy.2.2.trans hα.symm).le
  have hlsc_y : LowerSemicontinuous (highOrderProxObj φ p γ x) :=
    (lowerSemicontinuous_highOrderProxObj hlsc (zero_lt_one.trans hp) γ).comp
      (continuous_const.prodMk continuous_id)
  have heq : highOrderProxOp φ p γ x =
      highOrderProxObj φ p γ x ⁻¹' Set.Iic (highOrderMoreauEnv φ p γ x) := by
    ext y; simp only [mem_highOrderProxOp_iff, Set.mem_preimage, Set.mem_Iic, hbot, htop, ne_eq,
      not_false_eq_true, true_and]
    exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (highOrderMoreauEnv_le φ p γ x y)⟩
  rw [heq]
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (hlsc_y.isClosed_preimage _) (heq ▸ hsub)

/-- Uniform boundedness of `⋃ x ∈ B, highOrderProxOp φ p γ x` on every bounded set `B : Set E`. -/
theorem isBounded_iUnion_highOrderProxOp_of_isBounded {φ : E → EReal}
    (hφ : IsProperPotential φ) {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) {B : Set E}
    (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (⋃ x ∈ B, highOrderProxOp φ p γ x) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top; obtain ⟨M, hM⟩ := hB.subset_closedBall (0 : E)
  let M' : ℝ := max M 0; let α : ℝ := (φ z₀).toReal + (M' + ‖z₀‖) ^ p / (p * γ)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hle_α : ∀ x ∈ B, highOrderMoreauEnv φ p γ x ≤ (α : EReal) := fun x hx ↦ by
    have hxM : ‖x‖ ≤ M' := by
      have := hM hx; simp only [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    refine (highOrderMoreauEnv_le φ p γ x z₀).trans ?_
    rw [highOrderProxObj_apply, ← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hpow : ‖x - z₀‖ ^ p ≤ (M' + ‖z₀‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le x z₀).trans (by linarith)) hp0.le
    dsimp only [α]; gcongr
  have hopen : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ R : ℝ,
      ∀ u ∈ U, ∀ y : E, highOrderProxObj φ p γ u y ≤ (α : EReal) → ‖y‖ ≤ R := fun x ↦ by
    obtain ⟨V, hV, R, hR⟩ := (isLevelBoundedLocallyUniformly_iff_exists_norm_le.1
      (isLevelBoundedLocallyUniformly_highOrderProxObj hp hγ hγ_lt)) x α
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU_open, hxU, R, fun u hu y hy ↦ hR u (hUV hu) y hy⟩
  choose U hU_open hxU R hR using hopen
  have hcomp : IsCompact (closure B) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hB.closure⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  have hs_ne : s.Nonempty := let ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hx₀)); ⟨u, hu⟩
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := s.sup' hs_ne R)).subset fun y hy ↦ ?_
  obtain ⟨x, hxB, hyx⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨u, hus, hxu⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hxB))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR u x hxu y (hyx.2.2.trans_le (hle_α x hxB))).trans (Finset.le_sup' R hus)

private lemma abs_rpow_sub_rpow_le {a b D p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ≤ D) (hbD : b ≤ D) (hp : 1 < p) :
    |a ^ p - b ^ p| ≤ p * D ^ (p - 1) * |a - b| := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.2 hp.le
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ D →
      v ^ p - u ^ p ≤ p * D ^ (p - 1) * (v - u) := fun u v hu huv hvD ↦ by
    by_cases hlt : u < v
    · obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hlt
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans_lt ht.1).ne'))
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hu.trans hcIoo.1.le) (hcIoo.2.le.trans hvD) hp0)
          (zero_lt_one.trans hp).le) (sub_pos.2 hlt).le
      rwa [hc_eq, div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul
    · obtain rfl : u = v := le_antisymm huv (not_lt.1 hlt); simp
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha hab (zero_lt_one.trans hp).le)),
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact hmono a b ha hab hbD
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hba (zero_lt_one.trans hp).le)),
      abs_of_nonneg (sub_nonneg.2 hba)]
    exact hmono b a hb hba haD

/-- **Local Lipschitz continuity on bounded sets**: `x ↦ (highOrderMoreauEnv φ p γ x).toReal` is
Lipschitz on every bounded set `B : Set E`. -/
theorem exists_lipschitzOnWith_toReal_highOrderMoreauEnv_of_isBounded {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) {B : Set E}
    (hB : Bornology.IsBounded B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ (highOrderMoreauEnv φ p γ x).toReal) B := by
  obtain ⟨M₁, hM₁⟩ := hB.subset_closedBall (0 : E)
  obtain ⟨M₂, hM₂⟩ :=
    (isBounded_iUnion_highOrderProxOp_of_isBounded hφ hp hγ hγ_lt hB).subset_closedBall (0 : E)
  let D : ℝ := max M₁ 0 + max M₂ 0
  have hD : 0 ≤ D := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let K : ℝ≥0 := ⟨D ^ (p - 1) / γ, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hstep : ∀ u ∈ B, ∀ v ∈ B,
      (highOrderMoreauEnv φ p γ v).toReal - (highOrderMoreauEnv φ p γ u).toReal ≤
        (K : ℝ) * dist u v := fun u hu v hv ↦ by
    obtain ⟨y, hy⟩ := nonempty_highOrderProxOp hφ hlsc hp hγ hγ_lt u
    have hy_norm : ‖y‖ ≤ max M₂ 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₂ (Set.mem_iUnion₂.2 ⟨u, hu, hy⟩) :
        ‖y‖ ≤ M₂).trans (le_max_left _ _)
    have hu_norm : ‖u‖ ≤ max M₁ 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ hu : ‖u‖ ≤ M₁).trans
        (le_max_left _ _)
    have hv_norm : ‖v‖ ≤ max M₁ 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ hv : ‖v‖ ≤ M₁).trans
        (le_max_left _ _)
    have hle_v : (highOrderMoreauEnv φ p γ v).toReal ≤ (φ y).toReal + ‖v - y‖ ^ p / (p * γ) := by
      have h1 := highOrderMoreauEnv_le φ p γ v y
      rw [highOrderProxObj_apply, ← EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hy)
        (apply_ne_bot_of_mem_highOrderProxOp hy), ← EReal.coe_add] at h1
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h1
        (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt v) (EReal.coe_ne_top _)
    have hdiff : (highOrderMoreauEnv φ p γ v).toReal - (highOrderMoreauEnv φ p γ u).toReal ≤
        (‖v - y‖ ^ p - ‖u - y‖ ^ p) / (p * γ) := by
      rw [sub_div]; linarith [toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy]
    have hsub_le : ‖v - y‖ ^ p - ‖u - y‖ ^ p ≤ p * D ^ (p - 1) * ‖u - v‖ :=
      (le_abs_self _).trans <|
        (abs_rpow_sub_rpow_le (norm_nonneg _) (norm_nonneg _)
          ((norm_sub_le v y).trans (by dsimp only [D]; linarith))
          ((norm_sub_le u y).trans (by dsimp only [D]; linarith)) hp).trans <|
        mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right, norm_sub_rev]))
          (by positivity)
    calc (highOrderMoreauEnv φ p γ v).toReal - (highOrderMoreauEnv φ p γ u).toReal
        ≤ (‖v - y‖ ^ p - ‖u - y‖ ^ p) / (p * γ) := hdiff
      _ ≤ (p * D ^ (p - 1) * ‖u - v‖) / (p * γ) :=
          div_le_div_of_nonneg_right hsub_le (mul_pos (zero_lt_one.trans hp) hγ).le
      _ = (K : ℝ) * dist u v := by
          rw [dist_eq_norm, show (K : ℝ) = D ^ (p - 1) / γ from rfl]
          field_simp [(zero_lt_one.trans hp).ne', hγ.ne']
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by simpa [dist_comm] using hstep x₂ hx₂ x₁ hx₁, hstep x₁ hx₁ x₂ hx₂⟩

/-- **Local Lipschitz continuity of HOME** on `E`. -/
theorem locallyLipschitz_toReal_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    LocallyLipschitz (fun x ↦ (highOrderMoreauEnv φ p γ x).toReal) := fun x ↦ by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_toReal_highOrderMoreauEnv_of_isBounded
    hφ hlsc hp hγ hγ_lt (Metric.isBounded_ball (x := x) (r := 1))
  exact ⟨K, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hK⟩

/-- Continuity of `x ↦ (highOrderMoreauEnv φ p γ x).toReal` on `E`. -/
theorem continuous_toReal_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    Continuous (fun x ↦ (highOrderMoreauEnv φ p γ x).toReal) :=
  (locallyLipschitz_toReal_highOrderMoreauEnv hφ hlsc hp hγ hγ_lt).continuous

/-- Continuity of `highOrderMoreauEnv φ p γ : E → EReal` on `E`. -/
theorem continuous_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    Continuous (highOrderMoreauEnv φ p γ) :=
  (continuous_coe_real_ereal.comp
    (continuous_toReal_highOrderMoreauEnv hφ hlsc hp hγ hγ_lt)).congr fun x ↦
    EReal.coe_toReal (highOrderMoreauEnv_ne_top hφ p γ x)
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x)

/-- Joint sequential continuity of `(x, γ) ↦ (highOrderMoreauEnv φ p γ x).toReal` at `(x, γ)`
with `0 < γ < highOrderProxThreshold φ p`. -/
theorem tendsto_toReal_highOrderMoreauEnv_of_tendsto {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x : E} {u : ℕ → E} {g : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 γ)) :
    Tendsto (fun k ↦ (highOrderMoreauEnv φ p (g k) (u k)).toReal) atTop
      (𝓝 (highOrderMoreauEnv φ p γ x).toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set m : ℝ := (highOrderMoreauEnv φ p γ x).toReal
  have hm_eq : (m : EReal) = highOrderMoreauEnv φ p γ x :=
    EReal.coe_toReal (highOrderMoreauEnv_ne_top hφ p γ x)
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x)
  obtain ⟨y₀, hy₀⟩ := nonempty_highOrderProxOp hφ hlsc hp hγ hγ_lt x
  have hupper_tend : Tendsto (fun k ↦ (φ y₀).toReal + ‖u k - y₀‖ ^ p / (p * g k)) atTop (𝓝 m) := by
    rw [show m = (φ y₀).toReal + ‖x - y₀‖ ^ p / (p * γ) from
      toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy₀]
    exact tendsto_const_nhds.add
      (((hu.sub tendsto_const_nhds).norm.rpow_const (Or.inr hp0.le)).div
        (tendsto_const_nhds.mul hg) (mul_pos hp0 hγ).ne')
  obtain ⟨γ_hi, hγ_hi, hγ_hi_lt, R, _, hbound⟩ :=
    exists_joint_level_bound_highOrderProxObj hp hγ hγ_lt x (m + 1)
  have hev_u := hu.eventually (Metric.ball_mem_nhds x zero_lt_one)
  have hev_g := hg.eventually (Ioo_mem_nhds (half_lt_self hγ) hγ_hi)
  have hev_prox : ∀ᶠ k in atTop, (highOrderProxOp φ p (g k) (u k)).Nonempty :=
    hev_g.mono fun k hgk ↦ nonempty_highOrderProxOp hφ hlsc hp ((half_pos hγ).trans hgk.1)
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hgk.2.le) hγ_hi_lt) (u k)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hev_upper : ∀ᶠ k in atTop, (highOrderMoreauEnv φ p (g k) (u k)).toReal < m + ε := by
    filter_upwards [hev_prox, (tendsto_order.1 hupper_tend).2 (m + ε) (by linarith)] with k
      ⟨_, hyk⟩ hk_lt
    have hle : highOrderMoreauEnv φ p (g k) (u k) ≤
        (((φ y₀).toReal + ‖u k - y₀‖ ^ p / (p * g k) : ℝ) : EReal) :=
      (highOrderMoreauEnv_le φ p (g k) (u k) y₀).trans_eq <| by
        rw [highOrderProxObj_apply, EReal.coe_add,
          EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hy₀)
            (apply_ne_bot_of_mem_highOrderProxOp hy₀)]
    have hto := EReal.toReal_le_toReal hle (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hyk)
      (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hto; linarith
  have hev_lower : ∀ᶠ k in atTop, m - ε < (highOrderMoreauEnv φ p (g k) (u k)).toReal := by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    have hfreq_all : ∃ᶠ k in atTop,
        u k ∈ Metric.ball x 1 ∧ g k ∈ Set.Ioo (γ / 2) γ_hi ∧
          (highOrderProxOp φ p (g k) (u k)).Nonempty ∧
          (highOrderMoreauEnv φ p (g k) (u k)).toReal ≤ m - ε :=
      ((hnot.mono fun _ h ↦ not_lt.1 h).and_eventually (hev_u.and (hev_g.and hev_prox))).mono
        fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h3, h4, h1⟩
    obtain ⟨σ, hσ_mono, hσ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_all
    choose y hy_mem using fun k ↦ (hσ_prop k).2.2.1
    have hy_bdd : ∀ k, y k ∈ Metric.closedBall (0 : E) R := fun k ↦ by
      have hle_m : highOrderProxObj φ p (g (σ k)) (u (σ k)) (y k) ≤ ((m + 1 : ℝ) : EReal) := by
        rw [(hy_mem k).2.2, ← EReal.coe_toReal
          (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp (hy_mem k))
          (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp (hy_mem k)), EReal.coe_le_coe_iff]
        linarith [(hσ_prop k).2.2.2]
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hbound (u (σ k)) (hσ_prop k).1 (g (σ k)) (hσ_prop k).2.1 (y k) hle_m
    obtain ⟨y_lim, _, τ, hτ_mono, hy_lim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hy_bdd
    have hlt_lim : ((m - ε / 2 : ℝ) : EReal) < highOrderProxObj φ p γ x y_lim :=
      lt_of_lt_of_le (by rw [← hm_eq, EReal.coe_lt_coe_iff]; linarith)
        (highOrderMoreauEnv_le φ p γ x y_lim)
    have htend : Tendsto (fun k ↦ ((u (σ (τ k)), g (σ (τ k))), y (τ k))) atTop
        (𝓝 ((x, γ), y_lim)) :=
      ((hu.comp (hσ_mono.comp hτ_mono).tendsto_atTop).prodMk_nhds
        (hg.comp (hσ_mono.comp hτ_mono).tendsto_atTop)).prodMk_nhds hy_lim
    obtain ⟨k, hk⟩ :=
      (htend.eventually (lowerSemicontinuousAt_joint_highOrderProxObj hlsc hp0 hγ _ hlt_lim)).exists
    dsimp only at hk
    rw [gt_iff_lt, (hy_mem (τ k)).2.2, ← EReal.coe_toReal
      (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp (hy_mem (τ k)))
      (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp (hy_mem (τ k))),
      EReal.coe_lt_coe_iff] at hk
    linarith [(hσ_prop (τ k)).2.2.2]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_upper.and hev_lower)
  exact ⟨N, fun k hk ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN k hk).2], by linarith [(hN k hk).1]⟩⟩

/-- **Outer semicontinuity of HOPE**: if `u k → x`, `g k → γ ∈ (0, highOrderProxThreshold φ p)`,
and `y k ∈ highOrderProxOp φ p (g k) (u k)`, then `{y k}` is bounded, and every convergent
subsequence `y (σ k) → y_lim` satisfies `y_lim ∈ highOrderProxOp φ p γ x` and
`(φ (y (σ k))).toReal → (φ y_lim).toReal`. -/
theorem highOrderProxOp_outer_semicontinuous {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x : E} {u : ℕ → E} {g : ℕ → ℝ} {y : ℕ → E}
    (hu : Tendsto u atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 γ))
    (hy : ∀ k, y k ∈ highOrderProxOp φ p (g k) (u k)) :
    Bornology.IsBounded (Set.range y) ∧
      (∀ (σ : ℕ → ℕ) (y_lim : E), StrictMono σ → Tendsto (y ∘ σ) atTop (𝓝 y_lim) →
        y_lim ∈ highOrderProxOp φ p γ x ∧
          Tendsto (fun k ↦ (φ (y (σ k))).toReal) atTop (𝓝 (φ y_lim).toReal)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont := tendsto_toReal_highOrderMoreauEnv_of_tendsto hφ hlsc hp hγ hγ_lt hu hg
  set m : ℝ := (highOrderMoreauEnv φ p γ x).toReal
  have hm_eq : (m : EReal) = highOrderMoreauEnv φ p γ x :=
    EReal.coe_toReal (highOrderMoreauEnv_ne_top hφ p γ x)
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x)
  obtain ⟨γ_hi, hγ_hi, _, R, _, hbound⟩ :=
    exists_joint_level_bound_highOrderProxObj hp hγ hγ_lt x (m + 1)
  have hev_bdd : ∀ᶠ k in atTop, ‖y k‖ ≤ R := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds x zero_lt_one),
      hg.eventually (Ioo_mem_nhds (half_lt_self hγ) hγ_hi),
      (tendsto_order.1 hcont).2 (m + 1) (by linarith)] with k hku hkg hk_lt
    refine hbound (u k) hku (g k) hkg (y k) ?_
    rw [(hy k).2.2, ← EReal.coe_toReal (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp (hy k))
      (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp (hy k)), EReal.coe_le_coe_iff]
    exact hk_lt.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_bdd
  have hrange_bdd : Bornology.IsBounded (Set.range y) := by
    refine ((Set.finite_lt_nat N).image y |>.isBounded.union
      (Metric.isBounded_closedBall (x := (0 : E)) (r := R))).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (by simpa [Metric.mem_closedBall, dist_zero_right] using hN k (not_lt.1 hk))
  refine ⟨hrange_bdd, fun σ y_lim hσ_mono hy_lim ↦ ?_⟩
  have hle_lim : highOrderProxObj φ p γ x y_lim ≤ highOrderMoreauEnv φ p γ x := by
    by_contra hgt; push Not at hgt
    obtain ⟨r, hmr, hr_lt⟩ : ∃ r : ℝ, m < r ∧ (r : EReal) < highOrderProxObj φ p γ x y_lim := by
      generalize highOrderProxObj φ p γ x y_lim = w at hgt ⊢
      induction w with
      | bot => exact False.elim (not_lt_bot hgt)
      | top => exact ⟨m + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [← hm_eq, EReal.coe_lt_coe_iff] at hgt
        exact ⟨(m + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have htend : Tendsto (fun k ↦ ((u (σ k), g (σ k)), y (σ k))) atTop (𝓝 ((x, γ), y_lim)) :=
      ((hu.comp hσ_mono.tendsto_atTop).prodMk_nhds
        (hg.comp hσ_mono.tendsto_atTop)).prodMk_nhds hy_lim
    have hev_gt : ∀ᶠ k in atTop, r < (highOrderMoreauEnv φ p (g (σ k)) (u (σ k))).toReal := by
      filter_upwards [htend.eventually (lowerSemicontinuousAt_joint_highOrderProxObj hlsc hp0 hγ _
        hr_lt)] with k hk
      rwa [gt_iff_lt, (hy (σ k)).2.2, ← EReal.coe_toReal
        (highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp (hy (σ k)))
        (highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp (hy (σ k))),
        EReal.coe_lt_coe_iff] at hk
    linarith [ge_of_tendsto (hcont.comp hσ_mono.tendsto_atTop) (hev_gt.mono fun _ h ↦ h.le)]
  have hy_lim_mem : y_lim ∈ highOrderProxOp φ p γ x :=
    ⟨highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x, highOrderMoreauEnv_ne_top hφ p γ x,
      le_antisymm hle_lim (highOrderMoreauEnv_le φ p γ x y_lim)⟩
  refine ⟨hy_lim_mem, ?_⟩
  have hsub_tend := (hcont.comp hσ_mono.tendsto_atTop).sub
    ((((hu.comp hσ_mono.tendsto_atTop).sub hy_lim).norm.rpow_const (Or.inr hp0.le)).div
      (tendsto_const_nhds.mul (hg.comp hσ_mono.tendsto_atTop)) (mul_pos hp0 hγ).ne')
  rw [show m - ‖x - y_lim‖ ^ p / (p * γ) = (φ y_lim).toReal by
    linarith [toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy_lim_mem]] at hsub_tend
  exact hsub_tend.congr fun k ↦ by
    dsimp only [Function.comp_apply, Pi.div_apply]
    linarith [toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp (hy (σ k))]

end FiniteDimensionalHome

end HomeHopeRegularity

/-! ### Mordukhovich Nonemptiness, Subdifferential Calculus of HOME, and Reference Points -/

section SubdiffAndReferencePoints

section MordukhovichNonemptiness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Mordukhovich nonemptiness of `limitingSubdiff` for locally Lipschitz functions**: if
`f : E → ℝ` is `L`-Lipschitz on `Metric.closedBall x₀ r` (`r > 0`) on a finite-dimensional real
inner product space, then `limitingSubdiff (fun x ↦ (f x : EReal)) x₀` is nonempty. -/
theorem nonempty_limitingSubdiff_of_lipschitzOnWith {f : E → ℝ} {x₀ : E} {r : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hlip : LipschitzOnWith L f (Metric.closedBall x₀ r)) :
    (limitingSubdiff (fun x ↦ (f x : EReal)) x₀).Nonempty := by
  let M : ℕ → ℝ := fun k ↦ 4 * ((L : ℝ) + 1) * ((k : ℝ) + 1) / r
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by dsimp only [M]; positivity
  have hex : ∀ k : ℕ, ∃ z ∈ Metric.closedBall x₀ r,
      IsMinOn (fun w : E ↦ f w + (M k / 2) * ‖w - x₀‖ ^ 2) (Metric.closedBall x₀ r) z := fun k ↦
    (isCompact_closedBall x₀ r).exists_isMinOn ⟨x₀, Metric.mem_closedBall_self hr.le⟩ <|
      hlip.continuousOn.add
        (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  choose z hz_mem hz_min using hex
  have hz_bound : ∀ k, ‖z k - x₀‖ ≤ 2 * (L : ℝ) / M k := fun k ↦ by
    have hle := isMinOn_iff.1 (hz_min k) x₀ (Metric.mem_closedBall_self hr.le)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    have hfl : f x₀ - f (z k) ≤ (L : ℝ) * ‖z k - x₀‖ := by
      have hd := hlip.dist_le_mul x₀ (Metric.mem_closedBall_self hr.le) (z k) (hz_mem k)
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd; exact (le_abs_self _).trans hd
    by_cases h0 : ‖z k - x₀‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖z k - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : (M k / 2) * ‖z k - x₀‖ ≤ (L : ℝ) := by nlinarith [sq (‖z k - x₀‖)]
      rw [le_div_iff₀ (hM_pos k)]; linarith
  have hz_lt_r : ∀ k, ‖z k - x₀‖ < r / (2 * ((k : ℝ) + 1)) := fun k ↦ by
    refine (hz_bound k).trans_lt ?_; dsimp only [M]
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith
  have hz_ball : ∀ k, z k ∈ Metric.ball x₀ r := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hz_lt_r k).trans_le (div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hz_tend : Tendsto z atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (r / (2 * ε)); refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]; refine (hz_lt_r k).trans ?_; rw [div_lt_iff₀ (by positivity)]
    have hK_le : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast le_trans hk (Nat.le_succ k)
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 (hK.trans_le hK_le)]
  let η : ℕ → E →L[ℝ] ℝ := fun k ↦ -(M k • innerSL ℝ (z k - x₀))
  have hη_mem : ∀ k, η k ∈ frechetSubdiff (fun w ↦ (f w : EReal)) (z k) := fun k ↦ by
    have hnhds : Metric.closedBall x₀ r ∈ 𝓝 (z k) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hz_ball k)) Metric.ball_subset_closedBall
    have hmin' : IsMinOn (fun w : E ↦ ((f w : EReal) + (((M k / 2) * ‖w - x₀‖ ^ 2 : ℝ) : EReal)))
        (Metric.closedBall x₀ r) (z k) := isMinOn_iff.2 fun w hw ↦ by
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact isMinOn_iff.1 (hz_min k) w hw
    have h0 := zero_mem_frechetSubdiff_of_isLocalMin
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_top _) (hmin'.isLocalMin hnhds)
    have hfd : HasFDerivAt (fun w : E ↦ (M k / 2) * ‖w - x₀‖ ^ 2)
        (M k • innerSL ℝ (z k - x₀)) (z k) := by
      convert ((hasFDerivAt_id (z k)).sub_const x₀).norm_sq.const_mul (M k / 2) using 1
      · ext w; rfl
      · ext v
        simp only [smul_apply, ContinuousLinearMap.comp_id, id_eq, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
    simpa [η] using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd).1 h0
  have hη_bdd : ∀ k, η k ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) (2 * (L : ℝ)) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [η]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (hM_pos k).le, innerSL_apply_norm]
    have hmul := mul_le_mul_of_nonneg_left (hz_bound k) (hM_pos k).le
    rwa [mul_div_cancel₀ _ (hM_pos k).ne'] at hmul
  obtain ⟨ξ, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) (2 * (L : ℝ))).tendsto_subseq hη_bdd
  have hf_lim : Tendsto (fun k ↦ ((f (z (σ k)) : EReal)).toReal) atTop
      (𝓝 ((f x₀ : EReal)).toReal) := by
    simp only [EReal.toReal_coe]
    have hcont_at : ContinuousAt f x₀ := hlip.continuousOn.continuousAt
      (Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hr) Metric.ball_subset_closedBall)
    exact hcont_at.tendsto.comp (hz_tend.comp hσ_mono.tendsto_atTop)
  exact ⟨ξ, EReal.coe_ne_bot _, EReal.coe_ne_top _, z ∘ σ, η ∘ σ,
    fun k ↦ hη_mem (σ k), hz_tend.comp hσ_mono.tendsto_atTop, hf_lim, hσ_lim⟩

/-- Every locally Lipschitz real function on a finite-dimensional real inner product space has
nonempty `limitingSubdiff` at every point. -/
theorem nonempty_limitingSubdiff_of_locallyLipschitz {f : E → ℝ}
    (hf : LocallyLipschitz f) (x₀ : E) :
    (limitingSubdiff (fun x ↦ (f x : EReal)) x₀).Nonempty := by
  obtain ⟨_, t, ht, hlip⟩ := hf x₀; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  exact nonempty_limitingSubdiff_of_lipschitzOnWith (half_pos hr)
    (hlip.mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball))

/-- Under properness, lower semicontinuity, `1 < p`, and `0 < γ < highOrderProxThreshold φ p`,
`limitingSubdiff (highOrderMoreauEnv φ p γ) x` is nonempty at every `x : E`. -/
theorem nonempty_limitingSubdiff_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) (x : E) :
    (limitingSubdiff (highOrderMoreauEnv φ p γ) x).Nonempty := by
  have heq : highOrderMoreauEnv φ p γ = fun z ↦ ((highOrderMoreauEnv φ p γ z).toReal : EReal) :=
    funext fun z ↦ (EReal.coe_toReal (highOrderMoreauEnv_ne_top hφ p γ z)
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt z)).symm
  rw [heq]
  exact nonempty_limitingSubdiff_of_locallyLipschitz
    (locallyLipschitz_toReal_highOrderMoreauEnv hφ hlsc hp hγ hγ_lt) x

end MordukhovichNonemptiness

section SubdiffCalculusHome

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fermat optimality rule for HOPE**: if `y ∈ highOrderProxOp φ p γ x` (`1 < p`, `0 < γ`), then
`((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) ∈ frechetSubdiff φ y`. -/
theorem mem_frechetSubdiff_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) {x y : E} (hy : y ∈ highOrderProxOp φ p γ x) :
    ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) ∈ frechetSubdiff φ y := by
  have h0 : (0 : E →L[ℝ] ℝ) ∈ frechetSubdiff (highOrderProxObj φ p γ x) y :=
    zero_mem_frechetSubdiff_of_isLocalMin (hy.2.2.symm ▸ hy.1) (hy.2.2.symm ▸ hy.2.1)
      ((isMinOn_highOrderProxObj_of_mem_highOrderProxOp hy).isLocalMin Filter.univ_mem)
  simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (hasFDerivAt_rpow_norm_sub_div_right x y hp hγ)).1 h0

/-- Limiting-subdifferential Fermat rule for HOPE. -/
theorem mem_limitingSubdiff_of_mem_highOrderProxOp {φ : E → EReal} {p γ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) {x y : E} (hy : y ∈ highOrderProxOp φ p γ x) :
    ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) ∈ limitingSubdiff φ y :=
  frechetSubdiff_subset_limitingSubdiff φ y (mem_frechetSubdiff_of_mem_highOrderProxOp hp hγ hy)

private lemma eq_of_mem_frechetSubdiff_coe_of_hasFDerivAt {g : E → ℝ} {g' ξ : E →L[ℝ] ℝ} {x : E}
    (hg : HasFDerivAt g g' x) (hξ : ξ ∈ frechetSubdiff (fun u ↦ (g u : EReal)) x) : ξ = g' := by
  have hfun : (fun u ↦ (g u : EReal)) = fun u ↦ (0 : EReal) + (g u : EReal) := by ext u; simp
  rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg] at hξ
  have hle : ∀ v : E, (ξ - g') v ≤ 0 := fun v ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨r, hr, hball⟩ :=
      (mem_frechetSubdiff_iff_exists_pos.1 hξ).2.2 (δ / (‖v‖ + 1)) (div_pos hδ (by positivity))
    let t : ℝ := r / (2 * (‖v‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
    have hlt : ‖(x + t • v) - x‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
        _ = r / 2 := by dsimp only [t]; field_simp
        _ < r := half_lt_self hr
    have hi := hball (x + t • v) hlt
    rw [add_sub_cancel_left, EReal.toReal_zero, zero_add, ContinuousLinearMap.map_smul,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hi
    have hdiv : (ξ - g') v ≤ (δ / (‖v‖ + 1)) * ‖v‖ := (mul_le_mul_iff_right₀ ht).1 (by linarith)
    have hbd : (δ / (‖v‖ + 1)) * ‖v‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
    linarith
  apply sub_eq_zero.1; ext v; change (ξ - g') v = 0
  exact le_antisymm (hle v) (by have := hle (-v); rw [map_neg] at this; linarith)

/-- **Kecis–Thibault Fréchet subdifferential lemma for HOME**: every Fréchet subgradient `ξ` of
`highOrderMoreauEnv φ p γ` at `x` equals `((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)` for
every proximal point `y ∈ highOrderProxOp φ p γ x`. -/
theorem eq_smul_innerSL_of_mem_frechetSubdiff_highOrderMoreauEnv {φ : E → EReal} {p γ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) {x y : E} {ξ : E →L[ℝ] ℝ}
    (hy : y ∈ highOrderProxOp φ p γ x)
    (hξ : ξ ∈ frechetSubdiff (highOrderMoreauEnv φ p γ) x) :
    ξ = ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) := by
  let g : E → ℝ := fun u ↦ (φ y).toReal + ‖u - y‖ ^ p / (p * γ)
  have hle_g : ∀ u : E, highOrderMoreauEnv φ p γ u ≤ (g u : EReal) := fun u ↦
    (highOrderMoreauEnv_le φ p γ u y).trans_eq <| by
      rw [highOrderProxObj_apply, EReal.coe_add,
        EReal.coe_toReal (apply_ne_top_of_mem_highOrderProxOp hy)
          (apply_ne_bot_of_mem_highOrderProxOp hy)]
  have hξ_g : ξ ∈ frechetSubdiff (fun u ↦ (g u : EReal)) x :=
    mem_frechetSubdiff_coe_iff.2 fun ε hε ↦ (hξ.2.2 ε hε).mono fun u hu ↦ by
      rw [← EReal.coe_le_coe_iff,
        show g x = (highOrderMoreauEnv φ p γ x).toReal from
          (toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy).symm]
      exact hu.trans (hle_g u)
  exact eq_of_mem_frechetSubdiff_coe_of_hasFDerivAt
    ((hasFDerivAt_rpow_norm_sub_div_left x y hp hγ).const_add (φ y).toReal) hξ_g

/-- Whenever `frechetSubdiff (highOrderMoreauEnv φ p γ) x` is nonempty, `highOrderProxOp φ p γ x`
is a subsingleton. -/
theorem subsingleton_highOrderProxOp_of_nonempty_frechetSubdiff {φ : E → EReal} {p γ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) {x : E}
    (hne : (frechetSubdiff (highOrderMoreauEnv φ p γ) x).Nonempty) :
    (highOrderProxOp φ p γ x).Subsingleton := by
  rcases hne with ⟨ξ, hξ⟩; intro y₁ hy₁ y₂ hy₂
  have h1 := eq_smul_innerSL_of_mem_frechetSubdiff_highOrderMoreauEnv hp hγ hy₁ hξ
  have h2 := eq_smul_innerSL_of_mem_frechetSubdiff_highOrderMoreauEnv hp hγ hy₂ hξ
  exact sub_right_inj.1 (smul_innerSL_rpow_injective hp hγ (h1.symm.trans h2))

/-- **Limiting subdifferential inclusion for HOME**: every
`ξ ∈ limitingSubdiff (highOrderMoreauEnv φ p γ) x` equals
`((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)` for some `y ∈ highOrderProxOp φ p γ x`. -/
theorem limitingSubdiff_highOrderMoreauEnv_subset [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff (highOrderMoreauEnv φ p γ) x) :
    ∃ y ∈ highOrderProxOp φ p γ x,
      ξ = ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y) := by
  rcases hξ with ⟨_, _, u, η, hmem, hu, _, hη⟩
  choose y hy using fun k ↦ nonempty_highOrderProxOp hφ hlsc hp hγ hγ_lt (u k)
  have hη_eq : ∀ k, η k = ((1 / γ) * ‖u k - y k‖ ^ (p - 2)) • innerSL ℝ (u k - y k) := fun k ↦
    eq_smul_innerSL_of_mem_frechetSubdiff_highOrderMoreauEnv hp hγ (hy k) (hmem k)
  obtain ⟨hbdd, hosc⟩ := highOrderProxOp_outer_semicontinuous hφ hlsc hp hγ hγ_lt hu
    (tendsto_const_nhds (x := γ)) hy
  obtain ⟨y_lim, _, σ, hσ_mono, hy_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  obtain ⟨hy_mem, _⟩ := hosc σ y_lim hσ_mono hy_lim
  have hlim_rhs : Tendsto (η ∘ σ) atTop
      (𝓝 (((1 / γ) * ‖x - y_lim‖ ^ (p - 2)) • innerSL ℝ (x - y_lim))) :=
    (((continuous_smul_innerSL_rpow (E := E) hp hγ).tendsto (x - y_lim)).comp
      ((hu.comp hσ_mono.tendsto_atTop).sub hy_lim)).congr fun k ↦ (hη_eq (σ k)).symm
  exact ⟨y_lim, hy_mem, tendsto_nhds_unique (hη.comp hσ_mono.tendsto_atTop) hlim_rhs⟩

/-- **Singleton-prox exactness of `limitingSubdiff` for HOME**. -/
theorem limitingSubdiff_highOrderMoreauEnv_eq_singleton [FiniteDimensional ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) {x y : E}
    (hprox : highOrderProxOp φ p γ x = {y}) :
    limitingSubdiff (highOrderMoreauEnv φ p γ) x =
      {((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)} := by
  have hsub : limitingSubdiff (highOrderMoreauEnv φ p γ) x ⊆
      {((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)} := fun ξ hξ ↦ by
    obtain ⟨z, hz, rfl⟩ := limitingSubdiff_highOrderMoreauEnv_subset hφ hlsc hp hγ hγ_lt hξ
    rw [hprox, Set.mem_singleton_iff] at hz; subst hz; exact Set.mem_singleton _
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_limitingSubdiff_highOrderMoreauEnv hφ hlsc hp hγ hγ_lt x
  exact Set.Subset.antisymm hsub
    (Set.singleton_subset_iff.2 ((Set.mem_singleton_iff.1 (hsub hξ₀)) ▸ hξ₀))

end SubdiffCalculusHome

section ReferencePointSets

/-- The *Fréchet critical point set* `Fcrit(φ) := {x | 0 ∈ frechetSubdiff φ x}`. -/
def frechetCritSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) : Set E :=
  {x : E | (0 : E →L[ℝ] ℝ) ∈ frechetSubdiff φ x}

/-- Definitional unfolding of `VariationalAnalysis.frechetCritSet`. -/
theorem frechetCritSet_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) : frechetCritSet φ = {x : E | (0 : E →L[ℝ] ℝ) ∈ frechetSubdiff φ x} := rfl

@[simp, grind =]
theorem mem_frechetCritSet_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E} :
    x ∈ frechetCritSet φ ↔ (0 : E →L[ℝ] ℝ) ∈ frechetSubdiff φ x := Iff.rfl

/-- The *Mordukhovich (limiting) critical point set* `Mcrit(φ) := {x | 0 ∈ limitingSubdiff φ x}`. -/
def limitingCritSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) : Set E :=
  {x : E | (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x}

/-- Definitional unfolding of `VariationalAnalysis.limitingCritSet`. -/
theorem limitingCritSet_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) : limitingCritSet φ = {x : E | (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x} := rfl

@[simp, grind =]
theorem mem_limitingCritSet_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x : E} :
    x ∈ limitingCritSet φ ↔ (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x := Iff.rfl

/-- The *high-order proximal fixed-point set* `{x | x ∈ highOrderProxOp φ p γ x}`. -/
def proxFixedSet {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (p γ : ℝ) : Set E :=
  {x : E | x ∈ highOrderProxOp φ p γ x}

/-- Definitional unfolding of `VariationalAnalysis.proxFixedSet`. -/
theorem proxFixedSet_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → EReal) (p γ : ℝ) :
    proxFixedSet φ p γ = {x : E | x ∈ highOrderProxOp φ p γ x} := rfl

@[simp, grind =]
theorem mem_proxFixedSet_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {p γ : ℝ} {x : E} :
    x ∈ proxFixedSet φ p γ ↔ x ∈ highOrderProxOp φ p γ x := Iff.rfl

/-- **Global infimum preservation**: `⨅ x, highOrderMoreauEnv φ p γ x = ⨅ x, φ x`. -/
theorem iInf_highOrderMoreauEnv {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) :
    (⨅ x : E, highOrderMoreauEnv φ p γ x) = ⨅ x : E, φ x :=
  le_antisymm (iInf_mono fun x ↦ highOrderMoreauEnv_le_self φ hp x)
    (le_iInf fun _ ↦ le_iInf fun y ↦
      (iInf_le φ y).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))))

/-- **Global minimizer preservation**: when `highOrderProxOp φ p γ` is everywhere nonempty
(`0 < p`, `0 < γ`), global minimizers of `highOrderMoreauEnv φ p γ` coincide with those of `φ`. -/
theorem isMinOn_highOrderMoreauEnv_iff {E : Type*} [NormedAddCommGroup E]
    {φ : E → EReal} {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hprox : ∀ x : E, (highOrderProxOp φ p γ x).Nonempty) {x : E} :
    IsMinOn (highOrderMoreauEnv φ p γ) Set.univ x ↔ IsMinOn φ Set.univ x := by
  constructor
  · intro hmin; obtain ⟨y, hy⟩ := hprox x
    have hinf_eq : highOrderMoreauEnv φ p γ x = ⨅ z : E, φ z := by
      rw [← iInf_highOrderMoreauEnv φ hp hγ]
      exact le_antisymm (le_iInf fun z ↦ isMinOn_univ_iff.1 hmin z) (iInf_le _ x)
    have hchain : φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal) ≤ φ y :=
      hy.2.2.trans_le (hinf_eq.le.trans (iInf_le φ y))
    have hpen_le : ‖x - y‖ ^ p / (p * γ) ≤ 0 := by
      have hbot := apply_ne_bot_of_mem_highOrderProxOp hy
      have htop := apply_ne_top_of_mem_highOrderProxOp hy
      conv_lhs at hchain => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
      conv_rhs at hchain => rw [← EReal.coe_toReal htop hbot]
      rw [EReal.coe_le_coe_iff] at hchain; linarith
    have hxy : x = y := by
      have h0 : ‖x - y‖ ^ p / (p * γ) = 0 := le_antisymm hpen_le (by positivity)
      rwa [div_eq_zero_iff, or_iff_left (mul_pos hp hγ).ne',
        Real.rpow_eq_zero (norm_nonneg _) hp.ne', norm_eq_zero, sub_eq_zero] at h0
    subst hxy; refine isMinOn_univ_iff.2 fun z ↦ ?_
    have hφx : φ x = ⨅ w : E, φ w := by
      have h := hy.2.2
      simp only [highOrderProxObj_apply, sub_self, norm_zero, Real.zero_rpow hp.ne', zero_div,
        EReal.coe_zero, add_zero] at h
      exact h.trans hinf_eq
    rw [hφx]; exact iInf_le φ z
  · intro hmin; refine isMinOn_univ_iff.2 fun z ↦ ?_
    have hφx : φ x = ⨅ w : E, φ w :=
      le_antisymm (le_iInf fun w ↦ isMinOn_univ_iff.1 hmin w) (iInf_le φ x)
    calc highOrderMoreauEnv φ p γ x ≤ φ x := highOrderMoreauEnv_le_self φ hp x
      _ = ⨅ w : E, φ w := hφx
      _ = ⨅ w : E, highOrderMoreauEnv φ p γ w := (iInf_highOrderMoreauEnv φ hp hγ).symm
      _ ≤ highOrderMoreauEnv φ p γ z := iInf_le _ z

/-- Equality of global minimizer sets: `argmin (highOrderMoreauEnv φ p γ) = argmin φ`. -/
theorem setOf_isMinOn_highOrderMoreauEnv {E : Type*} [NormedAddCommGroup E]
    {φ : E → EReal} {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hprox : ∀ x : E, (highOrderProxOp φ p γ x).Nonempty) :
    {x : E | IsMinOn (highOrderMoreauEnv φ p γ) Set.univ x} =
      {x : E | IsMinOn φ Set.univ x} :=
  Set.ext fun _ ↦ isMinOn_highOrderMoreauEnv_iff hp hγ hprox

/-- Every global minimizer of a proper `φ` lies in `frechetCritSet (highOrderMoreauEnv φ p γ)`. -/
theorem setOf_isMinOn_subset_frechetCritSet_highOrderMoreauEnv {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) :
    {x : E | IsMinOn φ Set.univ x} ⊆ frechetCritSet (highOrderMoreauEnv φ p γ) := by
  intro x hmin
  have hφx : φ x = ⨅ w : E, φ w :=
    le_antisymm (le_iInf fun w ↦ isMinOn_univ_iff.1 hmin w) (iInf_le φ x)
  have hval : highOrderMoreauEnv φ p γ x = φ x := le_antisymm (highOrderMoreauEnv_le_self φ hp x)
    (by rw [hφx, ← iInf_highOrderMoreauEnv φ hp hγ]; exact iInf_le _ x)
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have htop : φ x ≠ ⊤ := ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.1 hmin z₀)
  have hmin_env : IsMinOn (highOrderMoreauEnv φ p γ) Set.univ x := isMinOn_univ_iff.2 fun z ↦ by
    rw [hval, hφx, ← iInf_highOrderMoreauEnv φ hp hγ]; exact iInf_le _ z
  exact zero_mem_frechetSubdiff_of_isLocalMin (hval ▸ hφ.ne_bot x) (hval ▸ htop)
    (hmin_env.isLocalMin Filter.univ_mem)

/-- Every Fréchet critical point is a Mordukhovich critical point. -/
theorem frechetCritSet_subset_limitingCritSet {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E → EReal) : frechetCritSet φ ⊆ limitingCritSet φ :=
  fun x hx ↦ frechetSubdiff_subset_limitingSubdiff φ x hx

/-- Every Mordukhovich critical point of `highOrderMoreauEnv φ p γ` is a proximal fixed point. -/
theorem limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    limitingCritSet (highOrderMoreauEnv φ p γ) ⊆ proxFixedSet φ p γ := by
  intro x hx
  obtain ⟨y, hy, h0⟩ := limitingSubdiff_highOrderMoreauEnv_subset hφ hlsc hp hγ hγ_lt hx
  have hxy : x = y := sub_eq_zero.1 ((smul_innerSL_rpow_eq_zero_iff (x - y) hp hγ).1 h0.symm)
  rw [mem_proxFixedSet_iff, hxy]; rwa [hxy] at hy

/-- Every proximal fixed point of `highOrderProxOp φ p γ` (`1 < p`, `0 < γ`) is a Fréchet
critical point of `φ`. -/
theorem proxFixedSet_subset_frechetCritSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → EReal}
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) : proxFixedSet φ p γ ⊆ frechetCritSet φ := by
  intro x hx
  have h := mem_frechetSubdiff_of_mem_highOrderProxOp hp hγ (mem_proxFixedSet_iff.1 hx)
  rw [sub_self, map_zero, smul_zero] at h
  exact mem_frechetCritSet_iff.2 h

/-- **Five-set reference-point inclusion chain for HOME and HOPE**:
`argmin φ ⊆ Fcrit(φ_γ^p) ⊆ Mcrit(φ_γ^p) ⊆ Fix(prox_{γ φ}^p) ⊆ Fcrit(φ) ⊆ Mcrit(φ)`. -/
theorem referencePoint_chain_highOrderMoreauEnv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p) :
    {x : E | IsMinOn φ Set.univ x} ⊆ frechetCritSet (highOrderMoreauEnv φ p γ) ∧
      frechetCritSet (highOrderMoreauEnv φ p γ) ⊆ limitingCritSet (highOrderMoreauEnv φ p γ) ∧
      limitingCritSet (highOrderMoreauEnv φ p γ) ⊆ proxFixedSet φ p γ ∧
      proxFixedSet φ p γ ⊆ frechetCritSet φ ∧
      frechetCritSet φ ⊆ limitingCritSet φ :=
  ⟨setOf_isMinOn_subset_frechetCritSet_highOrderMoreauEnv hφ (zero_lt_one.trans hp) hγ,
    frechetCritSet_subset_limitingCritSet (highOrderMoreauEnv φ p γ),
    limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet hφ hlsc hp hγ hγ_lt,
    proxFixedSet_subset_frechetCritSet hp hγ,
    frechetCritSet_subset_limitingCritSet φ⟩

end ReferencePointSets

end SubdiffAndReferencePoints

/-! ### Non-Vacuity and Strict-Inclusion Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `IsHighOrderProxBounded`. -/
theorem exists_nontrivial_isHighOrderProxBounded :
    ∃ φ : ℝ → EReal, IsProperPotential φ ∧ IsHighOrderProxBounded φ 2 ∧
      highOrderProxThreshold φ 2 = ⊤ := by
  have htop := highOrderProxThreshold_eq_top_of_bddBelow (φ := fun _ : ℝ ↦ (0 : EReal))
    (p := 2) (c := 0) two_pos (fun _ ↦ le_rfl)
  exact ⟨fun _ ↦ (0 : EReal), ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩,
    isHighOrderProxBounded_iff_pos_threshold.2 (htop ▸ ENNReal.zero_lt_top), htop⟩

/-- `[Nontrivial]` negative witness for `IsHighOrderProxBounded`: `x ↦ -|x| ^ 3` on `ℝ`. -/
theorem exists_nontrivial_not_isHighOrderProxBounded :
    ∃ φ : ℝ → EReal, IsProperPotential φ ∧ ¬ IsHighOrderProxBounded φ 2 := by
  refine ⟨fun x : ℝ ↦ (-(|x| ^ 3 : ℝ) : EReal),
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_⟩
  rw [isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two]
  rintro ⟨c, hc, b, hmin⟩
  let y : ℝ := max (max c |b|) 0 + 2
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_ge_c : c + 2 ≤ y := by
    dsimp only [y]; linarith [le_max_left c |b|, le_max_left (max c |b|) 0]
  have hy_ge_b : |b| + 2 ≤ y := by
    dsimp only [y]; linarith [le_max_right c |b|, le_max_left (max c |b|) 0]
  have h := hmin y
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff, Real.norm_eq_abs, abs_of_pos hy_pos,
    Real.rpow_two] at h
  have h1 : y ^ 3 ≥ (c + 2) * y ^ 2 := by nlinarith
  have h2 : 2 * y ^ 2 > -b := by nlinarith [neg_le_abs b]
  nlinarith

/-- `[Nontrivial]` positive witness for `IsLevelBoundedLocallyUniformly`. -/
theorem exists_nontrivial_isLevelBoundedLocallyUniformly :
    ∃ f : ℝ × ℝ → EReal, IsLevelBoundedLocallyUniformly f := by
  have htop := highOrderProxThreshold_eq_top_of_bddBelow (φ := fun _ : ℝ ↦ (0 : EReal))
    (p := 2) (c := 0) two_pos (fun _ ↦ le_rfl)
  exact ⟨fun q : ℝ × ℝ ↦ highOrderProxObj (fun _ ↦ (0 : EReal)) 2 1 q.1 q.2,
    isLevelBoundedLocallyUniformly_highOrderProxObj one_lt_two zero_lt_one
      (htop ▸ ENNReal.ofReal_lt_top)⟩

/-- `[Nontrivial]` negative witness for `IsLevelBoundedLocallyUniformly`. -/
theorem exists_nontrivial_not_isLevelBoundedLocallyUniformly :
    ∃ f : ℝ × ℝ → EReal, ¬ IsLevelBoundedLocallyUniformly f := by
  refine ⟨fun _ : ℝ × ℝ ↦ (0 : EReal), ?_⟩
  rw [isLevelBoundedLocallyUniformly_iff_exists_norm_le]; push Not
  refine ⟨0, 0, fun V hV R ↦ ⟨0, mem_of_mem_nhds hV, max R 0 + 1, le_rfl, ?_⟩⟩
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [le_max_left R 0]

/-- **Strict inclusion `Fix(prox_{γ φ}^p) ⊈ argmin φ`**: for `φ(x) = cos x`, `p = 2`, `γ = 1 / 2`
on `ℝ`, `0` is a proximal fixed point yet not a global minimizer. -/
theorem proxFixedSet_not_subset_isMinOn_cos :
    let φ : ℝ → EReal := fun x ↦ (Real.cos x : EReal)
    IsProperPotential φ ∧ LowerSemicontinuous φ ∧ highOrderProxThreshold φ 2 = ⊤ ∧
      (0 : ℝ) ∈ proxFixedSet φ 2 (1 / 2) ∧ ¬ IsMinOn φ Set.univ (0 : ℝ) := by
  let φ : ℝ → EReal := fun x ↦ (Real.cos x : EReal)
  have hmin0 : IsMinOn (highOrderProxObj φ 2 (1 / 2) 0) Set.univ (0 : ℝ) :=
    isMinOn_univ_iff.2 fun y ↦ by
      simp only [φ, highOrderProxObj_apply, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs,
        Real.rpow_two, sq_abs, Real.cos_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero,
        add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y), sq_nonneg y]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp Real.continuous_cos).lowerSemicontinuous,
    highOrderProxThreshold_eq_top_of_bddBelow (c := -1) two_pos
      (fun y ↦ EReal.coe_le_coe_iff.2 (Real.neg_one_le_cos y)),
    mem_proxFixedSet_iff.2 (mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _) hmin0),
    fun h ↦ by
      have hpi := isMinOn_univ_iff.1 h Real.pi
      simp only [Real.cos_zero, Real.cos_pi, EReal.coe_le_coe_iff] at hpi; linarith⟩

/-- **Strict inclusion `Fcrit(φ) ⊈ Fix(prox_{γ φ}^p)`**: for `φ(x) = x ^ 4 - 2 * x ^ 2`, `p = 2`,
`γ = 1` on `ℝ`, `0` is a Fréchet critical point of `φ` yet not a proximal fixed point. -/
theorem frechetCritSet_not_subset_proxFixedSet_quartic :
    let φ : ℝ → EReal := fun x ↦ ((x ^ 4 - 2 * x ^ 2 : ℝ) : EReal)
    IsProperPotential φ ∧ LowerSemicontinuous φ ∧ highOrderProxThreshold φ 2 = ⊤ ∧
      (0 : ℝ) ∈ frechetCritSet φ ∧ (0 : ℝ) ∉ proxFixedSet φ 2 1 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 4 - 2 * x ^ 2
  let φ : ℝ → EReal := fun x ↦ (g x : EReal)
  have hcrit : (0 : ℝ) ∈ frechetCritSet φ := by
    rw [mem_frechetCritSet_iff]
    have hd : HasDerivAt g 0 0 := by
      simpa [g] using (hasDerivAt_pow 4 (0 : ℝ)).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
    have hfun : φ = fun u ↦ (0 : EReal) + (g u : EReal) := by ext u; simp [φ]
    rw [hfun, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (by simpa using hd.hasFDerivAt),
      sub_zero]
    exact zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
      isLocalMin_const
  have hnotfix : (0 : ℝ) ∉ proxFixedSet φ 2 1 := fun h ↦ by
    have h1 := isMinOn_univ_iff.1
      (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (mem_proxFixedSet_iff.1 h)) (1 : ℝ)
    have h0 : highOrderProxObj φ 2 1 0 0 = (0 : EReal) := by simp [φ, g, highOrderProxObj_apply]
    have h1_val : highOrderProxObj φ 2 1 0 1 = ((-1 / 2 : ℝ) : EReal) := by
      simp only [φ, g, highOrderProxObj_apply, zero_sub, norm_neg, norm_one, Real.one_rpow,
        ← EReal.coe_add]
      congr 1; norm_num
    rw [h0, h1_val, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1; norm_num at h1
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp (by fun_prop : Continuous g)).lowerSemicontinuous,
    highOrderProxThreshold_eq_top_of_bddBelow (c := -1) two_pos (fun y ↦ by
      rw [EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (y ^ 2 - 1)]),
    hcrit, hnotfix⟩

end Witnesses

end VariationalAnalysis
