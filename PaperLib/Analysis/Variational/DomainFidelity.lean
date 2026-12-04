/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Domain-Varying `W^{1,2}` Fidelity Energies, Direct Attainment, and Lower Semicontinuity

This module develops the `W^{1,2}(U, μ)` region-fidelity variational functional

`TauCeti.regionFidelity μ U I μ_reg u = ∫ x in U, (I x - W1p.value u x) ^ 2 ∂μ +`
`μ_reg * ‖W1p.gradient u‖ ^ 2`

and its domain-dependent infimum `TauCeti.regionFidelityInf μ U I μ_reg` over open subsets
`U : Opens E` of a finite-dimensional real inner product space `E` equipped with an additive Haar
measure `μ`. We establish continuity, strict convexity, norm coercivity, existence and uniqueness
of global minimizers via Tonelli's direct method (`TauCeti.existsUnique_isMinOn_of_strictConvexOn`),
monotonicity under open inclusion `V ≤ U`, compact exhaustion of arbitrary open sets, inner-compact
lower semicontinuity
`regionFidelityInf μ U₀ I μ_reg ≤ liminf_{n → ∞} regionFidelityInf μ (U n) I μ_reg`
via zero-extension of subdomain minimizers into `Sobolev1JetLp μ U₀ 2`, and concrete planar disk
witnesses illustrating unique attainment for `μ_reg = 1` and non-attainment at `μ_reg = 0`.

## Main declarations

* `TauCeti.regionFidelity`, `TauCeti.regionFidelityInf`, `TauCeti.regionFidelity_def`,
  `TauCeti.regionFidelityInf_def`, `TauCeti.regionFidelity_nonneg`, `TauCeti.regionFidelity_zero`,
  `TauCeti.regionFidelityInf_nonneg`, `TauCeti.regionFidelityInf_le_regionFidelity`,
  `TauCeti.regionFidelityInf_le_integral_sq`, `TauCeti.regionFidelity_eq_norm_sq_add`.
* `TauCeti.continuous_regionFidelity`, `TauCeti.strictConvexOn_univ_regionFidelity`,
  `TauCeti.isNormCoercive_regionFidelity`.
* `TauCeti.existsUnique_isMinOn_regionFidelity`,
  `TauCeti.exists_regionFidelity_eq_regionFidelityInf`.
* `TauCeti.regionFidelity_restrictL_le`, `TauCeti.regionFidelityInf_mono`.
* `TauCeti.exists_compact_exhaustion_opens`, `TauCeti.regionFidelityInf_le_liminf_of_tendsto_inner`,
  `TauCeti.tendsto_regionFidelityInf_of_le_of_tendsto_inner`.
* `TauCeti.isMinOn_regionFidelity_const_ball`,
  `TauCeti.regionFidelityInf_indicator_ball_zero_and_no_minimizer`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

/-! ### Region-fidelity functional, elementary bounds, continuity, strict convexity, coercivity -/

section Basic

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Opens E}
  {I : E → ℝ} {μ_reg : ℝ}

/-- The regularized `W^{1,2}(U, μ)` region-fidelity functional
`u ↦ ∫_U (I(x) - u(x))^2 dμ + μ_reg * ‖∇u‖_{L²(U, μ)}^2`. -/
def regionFidelity (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E) (I : E → ℝ)
    (μ_reg : ℝ) (u : W1p μ U 2) : ℝ :=
  ∫ x in U, (I x - W1p.value u x) ^ 2 ∂μ + μ_reg * ‖W1p.gradient u‖ ^ 2

/-- Definitional formula for `TauCeti.regionFidelity`. -/
theorem regionFidelity_def (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E) (I : E → ℝ)
    (μ_reg : ℝ) (u : W1p μ U 2) :
    regionFidelity μ U I μ_reg u =
      ∫ x in U, (I x - W1p.value u x) ^ 2 ∂μ + μ_reg * ‖W1p.gradient u‖ ^ 2 := by
  rfl

/-- The infimal `W^{1,2}(U, μ)` region-fidelity energy over `u ∈ W^{1,2}(U, μ)`. -/
def regionFidelityInf (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E) (I : E → ℝ)
    (μ_reg : ℝ) : ℝ :=
  sInf ((fun u : W1p μ U 2 ↦ regionFidelity μ U I μ_reg u) '' Set.univ)

/-- Definitional formula for `TauCeti.regionFidelityInf`. -/
theorem regionFidelityInf_def (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E) (I : E → ℝ)
    (μ_reg : ℝ) :
    regionFidelityInf μ U I μ_reg =
      sInf ((fun u : W1p μ U 2 ↦ regionFidelity μ U I μ_reg u) '' Set.univ) := by
  rfl

/-- For `μ_reg ≥ 0`, `regionFidelity μ U I μ_reg u` is nonnegative for every `u ∈ W^{1,2}(U, μ)`. -/
theorem regionFidelity_nonneg (hμ : 0 ≤ μ_reg) (u : W1p μ U 2) :
    0 ≤ regionFidelity μ U I μ_reg u := by
  rw [regionFidelity_def]
  have h1 : 0 ≤ ∫ x in U, (I x - W1p.value u x) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ μ_reg * ‖W1p.gradient u‖ ^ 2 := by positivity
  exact add_nonneg h1 h2

/-- Evaluating `regionFidelity` at `0 : W1p μ U 2` yields `∫ x in U, (I x) ^ 2 ∂μ`. -/
@[simp]
theorem regionFidelity_zero :
    regionFidelity μ U I μ_reg (0 : W1p μ U 2) = ∫ x in U, (I x) ^ 2 ∂μ := by
  rw [regionFidelity_def]
  have hval : W1p.value (0 : W1p μ U 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hgrad : W1p.gradient (0 : W1p μ U 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  have hae : (fun x ↦ (I x - W1p.value (0 : W1p μ U 2) x) ^ 2) =ᵐ[μ.restrict U]
      fun x ↦ (I x) ^ 2 := by
    filter_upwards [hval ▸ Lp.coeFn_zero ℝ 2 (μ.restrict U)] with x hx
    rw [hx, Pi.zero_apply, sub_zero]
  rw [integral_congr_ae hae, hgrad, norm_zero, sq, mul_zero, mul_zero, add_zero]

/-- For `μ_reg ≥ 0`, the infimal region-fidelity energy `regionFidelityInf μ U I μ_reg` is
nonnegative. -/
theorem regionFidelityInf_nonneg (hμ : 0 ≤ μ_reg) :
    0 ≤ regionFidelityInf μ U I μ_reg := by
  rw [regionFidelityInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, -, rfl⟩
  exact regionFidelity_nonneg hμ u

/-- For `μ_reg ≥ 0`, `regionFidelityInf μ U I μ_reg ≤ regionFidelity μ U I μ_reg u` for every
`u ∈ W^{1,2}(U, μ)`. -/
theorem regionFidelityInf_le_regionFidelity (hμ : 0 ≤ μ_reg) (u : W1p μ U 2) :
    regionFidelityInf μ U I μ_reg ≤ regionFidelity μ U I μ_reg u := by
  rw [regionFidelityInf_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, mem_univ u, rfl⟩
  rintro _ ⟨v, -, rfl⟩
  exact regionFidelity_nonneg hμ v

/-- For `μ_reg ≥ 0`, `regionFidelityInf μ U I μ_reg ≤ ∫ x in U, (I x) ^ 2 ∂μ`. -/
theorem regionFidelityInf_le_integral_sq (hμ : 0 ≤ μ_reg) :
    regionFidelityInf μ U I μ_reg ≤ ∫ x in U, (I x) ^ 2 ∂μ :=
  (regionFidelityInf_le_regionFidelity hμ 0).trans_eq regionFidelity_zero

/-- When `I ∈ L²(U, μ)`, `regionFidelity μ U I μ_reg u` equals
`‖hI.toLp I - W1p.value u‖ ^ 2 + μ_reg * ‖W1p.gradient u‖ ^ 2`. -/
theorem regionFidelity_eq_norm_sq_add (hI : MemLp I 2 (μ.restrict U)) (μ_reg : ℝ)
    (u : W1p μ U 2) :
    regionFidelity μ U I μ_reg u =
      ‖hI.toLp I - W1p.value u‖ ^ 2 + μ_reg * ‖W1p.gradient u‖ ^ 2 := by
  rw [regionFidelity_def]
  congr 1
  rw [← Lp.integral_norm_sq_eq_norm_sq (hI.toLp I - W1p.value u)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hI.toLp I) (W1p.value u), hI.coeFn_toLp] with x hsub hcoe
  rw [hsub, Pi.sub_apply, hcoe, Real.norm_eq_abs, sq_abs]

/-- When `I ∈ L²(U, μ)`, `regionFidelity μ U I μ_reg` is continuous on `W^{1,2}(U, μ)`. -/
theorem continuous_regionFidelity (hI : MemLp I 2 (μ.restrict U)) (μ_reg : ℝ) :
    Continuous (regionFidelity μ U I μ_reg) := by
  have heq : regionFidelity μ U I μ_reg =
      fun u ↦ ‖hI.toLp I - W1p.valueL u‖ ^ 2 + μ_reg * ‖W1p.gradientL u‖ ^ 2 := by
    ext u
    rw [regionFidelity_eq_norm_sq_add hI μ_reg u, W1p.valueL_apply, W1p.gradientL_apply]
  rw [heq]
  exact ((continuous_const.sub W1p.valueL.continuous).norm.pow 2).add
    (continuous_const.mul (W1p.gradientL.continuous.norm.pow 2))

private lemma inner_affine_comb_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : 2 * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
    linarith [norm_sub_sq_real x y]
  calc ‖a • x + b • y‖ ^ 2
      = a ^ 2 * ‖x‖ ^ 2 + a * b * (2 * ⟪x, y⟫_ℝ) + b ^ 2 * ‖y‖ ^ 2 := by rw [h1]; ring
    _ = a ^ 2 * ‖x‖ ^ 2 + a * b * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) + b ^ 2 * ‖y‖ ^ 2 := by
        rw [h2]
    _ = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by ring
    _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one, mul_one]

private lemma continuousLinearMap_quad_affine_comb {H H₁ H₂ : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (z : H₁) (L₁ : H →L[ℝ] H₁) (L₂ : H →L[ℝ] H₂) (μ_reg : ℝ)
    (x y : H) {a b : ℝ} (hab : a + b = 1) :
    ‖z - L₁ (a • x + b • y)‖ ^ 2 + μ_reg * ‖L₂ (a • x + b • y)‖ ^ 2 =
      a * (‖z - L₁ x‖ ^ 2 + μ_reg * ‖L₂ x‖ ^ 2) +
        b * (‖z - L₁ y‖ ^ 2 + μ_reg * ‖L₂ y‖ ^ 2) -
        a * b * (‖L₁ x - L₁ y‖ ^ 2 + μ_reg * ‖L₂ x - L₂ y‖ ^ 2) := by
  have hL₁ : z - L₁ (a • x + b • y) = a • (z - L₁ x) + b • (z - L₁ y) := by
    rw [map_add, map_smul, map_smul]
    calc z - (a • L₁ x + b • L₁ y)
        = (a + b) • z - (a • L₁ x + b • L₁ y) := by rw [hab, one_smul]
      _ = a • (z - L₁ x) + b • (z - L₁ y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : (z - L₁ x) - (z - L₁ y) = -(L₁ x - L₁ y) := by abel
  have hsq₁ : ‖z - L₁ (a • x + b • y)‖ ^ 2 =
      a * ‖z - L₁ x‖ ^ 2 + b * ‖z - L₁ y‖ ^ 2 - a * b * ‖L₁ x - L₁ y‖ ^ 2 := by
    rw [hL₁, inner_affine_comb_norm_sq _ _ hab, hdiff, norm_neg]
  have hL₂ : L₂ (a • x + b • y) = a • L₂ x + b • L₂ y := by rw [map_add, map_smul, map_smul]
  have hsq₂ : ‖L₂ (a • x + b • y)‖ ^ 2 =
      a * ‖L₂ x‖ ^ 2 + b * ‖L₂ y‖ ^ 2 - a * b * ‖L₂ x - L₂ y‖ ^ 2 := by
    rw [hL₂, inner_affine_comb_norm_sq _ _ hab]
  rw [hsq₁, hsq₂]
  ring

/-- When `I ∈ L²(U, μ)` and `0 < μ_reg`, `regionFidelity μ U I μ_reg` is strictly convex on
`W^{1,2}(U, μ)`. -/
theorem strictConvexOn_univ_regionFidelity (hI : MemLp I 2 (μ.restrict U)) (hμ : 0 < μ_reg) :
    StrictConvexOn ℝ Set.univ (regionFidelity μ U I μ_reg) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  rw [regionFidelity_eq_norm_sq_add hI μ_reg, regionFidelity_eq_norm_sq_add hI μ_reg,
    regionFidelity_eq_norm_sq_add hI μ_reg]
  simp only [← W1p.valueL_apply, ← W1p.gradientL_apply, smul_eq_mul]
  rw [continuousLinearMap_quad_affine_comb (hI.toLp I) W1p.valueL W1p.gradientL
    μ_reg u v hab]
  have hpos_norm : 0 < ‖W1p.valueL u - W1p.valueL v‖ ^ 2 +
      μ_reg * ‖W1p.gradientL u - W1p.gradientL v‖ ^ 2 := by
    have huv' : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have hmin : 0 < min (1 : ℝ) μ_reg := lt_min zero_lt_one hμ
    have hcomb : min (1 : ℝ) μ_reg * ‖u - v‖ ^ 2 ≤
        ‖W1p.valueL u - W1p.valueL v‖ ^ 2 + μ_reg * ‖W1p.gradientL u - W1p.gradientL v‖ ^ 2 := by
      have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u - v)
      rw [← W1p.valueL_apply, ← W1p.gradientL_apply, map_sub, map_sub] at hsq
      rw [hsq]
      nlinarith [min_le_left (1 : ℝ) μ_reg, min_le_right (1 : ℝ) μ_reg,
        sq_nonneg ‖W1p.valueL u - W1p.valueL v‖,
        sq_nonneg ‖W1p.gradientL u - W1p.gradientL v‖]
    exact lt_of_lt_of_le (mul_pos hmin huv') hcomb
  have hab_pos : 0 < a * b := mul_pos ha hb
  linarith [mul_pos hab_pos hpos_norm]

/-- Quantitative quadratic lower bound on `regionFidelity` when `I ∈ L²(U, μ)`. -/
private lemma min_mul_norm_sq_sub_le_regionFidelity (hI : MemLp I 2 (μ.restrict U))
    (μ_reg : ℝ) (u : W1p μ U 2) :
    min (1 / 2 : ℝ) μ_reg * ‖u‖ ^ 2 - ‖hI.toLp I‖ ^ 2 ≤ regionFidelity μ U I μ_reg u := by
  rw [regionFidelity_eq_norm_sq_add hI μ_reg u, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have htri : ‖W1p.value u‖ ≤ ‖hI.toLp I‖ + ‖hI.toLp I - W1p.value u‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (hI.toLp I) (hI.toLp I - W1p.value u)
  have hsq : ‖W1p.value u‖ ^ 2 ≤ 2 * ‖hI.toLp I‖ ^ 2 + 2 * ‖hI.toLp I - W1p.value u‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖hI.toLp I‖ - ‖hI.toLp I - W1p.value u‖)]
  have hval : (1 / 2 : ℝ) * ‖W1p.value u‖ ^ 2 - ‖hI.toLp I‖ ^ 2 ≤
      ‖hI.toLp I - W1p.value u‖ ^ 2 := by linarith
  nlinarith [min_le_left (1 / 2 : ℝ) μ_reg, min_le_right (1 / 2 : ℝ) μ_reg,
    sq_nonneg ‖W1p.value u‖, sq_nonneg ‖W1p.gradient u‖]

/-- When `I ∈ L²(U, μ)` and `0 < μ_reg`, `regionFidelity μ U I μ_reg` is norm-coercive on
`W^{1,2}(U, μ)`. -/
theorem isNormCoercive_regionFidelity (hI : MemLp I 2 (μ.restrict U)) (hμ : 0 < μ_reg) :
    IsNormCoercive (fun u : W1p μ U 2 ↦ (regionFidelity μ U I μ_reg u : EReal)) := by
  refine isNormCoercive_of_rpow_norm_le (α := min (1 / 2 : ℝ) μ_reg)
    (β := ‖hI.toLp I‖ ^ 2) (p := 2) (lt_min (by norm_num) hμ) (by norm_num) fun u ↦ ?_
  exact EReal.coe_le_coe_iff.mpr (by
    simpa only [Real.rpow_two] using min_mul_norm_sq_sub_le_regionFidelity hI μ_reg u)

end Basic

/-! ### Existence, uniqueness, and domain monotonicity -/

section ExistenceAndMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Opens E} {I : E → ℝ} {μ_reg : ℝ}

/-- **Existence and uniqueness on a fixed open domain.** If `I ∈ L²(U, μ)` and `0 < μ_reg`,
then `regionFidelity μ U I μ_reg` admits a unique global minimizer in `W^{1,2}(U, μ)`. -/
theorem existsUnique_isMinOn_regionFidelity (hI : MemLp I 2 (μ.restrict U)) (hμ : 0 < μ_reg) :
    ∃! u : W1p μ U 2, IsMinOn (regionFidelity μ U I μ_reg) Set.univ u := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p μ U 2)) :=
    W1p.surjective_inclusionInDoubleDual (p := 2) (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨u₀, ⟨-, hu₀⟩, huniq⟩ := existsUnique_isMinOn_of_strictConvexOn hrefl Set.univ_nonempty
    isClosed_univ (strictConvexOn_univ_regionFidelity hI hμ)
    ((continuous_regionFidelity hI μ_reg).lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
    (Or.inr ((isNormCoercive_regionFidelity hI hμ).isNormCoerciveOn _))
  exact ⟨u₀, hu₀, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

/-- If `I ∈ L²(U, μ)` and `0 < μ_reg`, there exists a unique `u ∈ W^{1,2}(U, μ)` attaining
`regionFidelityInf μ U I μ_reg`. -/
theorem exists_regionFidelity_eq_regionFidelityInf (hI : MemLp I 2 (μ.restrict U))
    (hμ : 0 < μ_reg) :
    ∃! u : W1p μ U 2, regionFidelity μ U I μ_reg u = regionFidelityInf μ U I μ_reg := by
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_isMinOn_regionFidelity hI hμ
  have hinf_eq : regionFidelity μ U I μ_reg u₀ = regionFidelityInf μ U I μ_reg :=
    le_antisymm
      (le_csInf ⟨_, ⟨u₀, mem_univ u₀, rfl⟩⟩ fun _ ⟨v, _, hv⟩ ↦
        hv ▸ isMinOn_iff.mp hu₀ v (mem_univ v))
      (regionFidelityInf_le_regionFidelity hμ.le u₀)
  refine ⟨u₀, hinf_eq, fun v hv ↦ huniq v ?_⟩
  dsimp only at hv ⊢
  rw [isMinOn_iff]
  intro w _
  rw [hv]
  exact regionFidelityInf_le_regionFidelity hμ.le w

/-- **Domain monotonicity (function-level).** If `V ≤ U`, `I ∈ L²(U, μ)`, and `0 ≤ μ_reg`, then
restricting `u ∈ W^{1,2}(U, μ)` to `V` does not increase `regionFidelity`. -/
theorem regionFidelity_restrictL_le (hVU : V ≤ U) (hI : MemLp I 2 (μ.restrict U))
    (hμ : 0 ≤ μ_reg) (u : W1p μ U 2) :
    regionFidelity μ V I μ_reg (W1p.restrictL hVU u) ≤ regionFidelity μ U I μ_reg u := by
  rw [regionFidelity_def, regionFidelity_def]
  have hval_ae : (fun x ↦ (I x - W1p.value (W1p.restrictL hVU u) x) ^ 2) =ᵐ[μ.restrict V]
      fun x ↦ (I x - W1p.value u x) ^ 2 := by
    filter_upwards [W1p.value_restrictL_ae hVU u] with x hx
    rw [hx]
  have hint_sq : IntegrableOn (fun x ↦ (I x - W1p.value u x) ^ 2) U μ := by
    have hmem : MemLp (fun x ↦ I x - W1p.value u x) 2 (μ.restrict U) :=
      hI.sub (Lp.memLp (W1p.value u))
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.norm.integrable_sq
  have hfid_le : ∫ x in V, (I x - W1p.value (W1p.restrictL hVU u) x) ^ 2 ∂μ ≤
      ∫ x in U, (I x - W1p.value u x) ^ 2 ∂μ := by
    rw [integral_congr_ae hval_ae]
    exact setIntegral_mono_set hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hVU hx)
  have hgrad_le : ‖W1p.gradient (W1p.restrictL hVU u)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hgrad_ae : (fun x ↦ ‖W1p.gradient (W1p.restrictL hVU u) x‖ ^ 2) =ᵐ[μ.restrict V]
        fun x ↦ ‖W1p.gradient u x‖ ^ 2 := by
      filter_upwards [W1p.gradient_restrictL_ae hVU u] with x hx
      rw [hx]
    rw [integral_congr_ae hgrad_ae]
    exact setIntegral_mono_set
      (by simpa only [IntegrableOn, norm_norm] using
        (Lp.memLp (W1p.gradient u)).norm.integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hVU hx)
  exact add_le_add hfid_le (mul_le_mul_of_nonneg_left hgrad_le hμ)

/-- **Domain monotonicity (infimal energy).** If `V ≤ U`, `I ∈ L²(U, μ)`, and `0 ≤ μ_reg`, then
`regionFidelityInf μ V I μ_reg ≤ regionFidelityInf μ U I μ_reg`. -/
theorem regionFidelityInf_mono (hVU : V ≤ U) (hI : MemLp I 2 (μ.restrict U)) (hμ : 0 ≤ μ_reg) :
    regionFidelityInf μ V I μ_reg ≤ regionFidelityInf μ U I μ_reg := by
  rw [regionFidelityInf_def]
  refine le_csInf ⟨_, ⟨(0 : W1p μ U 2), mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨u, -, rfl⟩
  exact (regionFidelityInf_le_regionFidelity hμ (W1p.restrictL hVU u)).trans
    (regionFidelity_restrictL_le hVU hI hμ u)

end ExistenceAndMonotonicity

/-! ### Compact exhaustion and inner-compact lower semicontinuity -/

section InnerLSC

/-- Every open set `U₀` in a finite-dimensional real normed space admits a monotone exhaustion by
open sets `V k` whose closures are compact and contained in `U₀`. -/
theorem exists_compact_exhaustion_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U₀ : Opens E) :
    ∃ V : ℕ → Opens E, Monotone V ∧ (∀ k, IsCompact (closure (V k : Set E))) ∧
      (∀ k, closure (V k : Set E) ⊆ (U₀ : Set E)) ∧ (⋃ k, (V k : Set E)) = (U₀ : Set E) := by
  have hloc : LocallyCompactSpace (U₀ : Set E) := U₀.isOpen.locallyCompactSpace
  let K : CompactExhaustion (U₀ : Set E) := CompactExhaustion.choice (U₀ : Set E)
  let V : ℕ → Opens E := fun k ↦
    ⟨Subtype.val '' interior (K (k + 1)), U₀.isOpen.isOpenMap_subtype_val _ isOpen_interior⟩
  refine ⟨V, fun m n hmn ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact image_mono (interior_mono (K.subset (Nat.add_le_add_right hmn 1)))
  · have hK_cpt : IsCompact (Subtype.val '' K (k + 1)) :=
      (K.isCompact (k + 1)).image continuous_subtype_val
    have hV_sub : (V k : Set E) ⊆ Subtype.val '' K (k + 1) :=
      image_mono interior_subset
    exact hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hV_sub hK_cpt.isClosed)
  · have hK_cpt : IsCompact (Subtype.val '' K (k + 1)) :=
      (K.isCompact (k + 1)).image continuous_subtype_val
    have hcl : closure (V k : Set E) ⊆ Subtype.val '' K (k + 1) :=
      closure_minimal (image_mono interior_subset) hK_cpt.isClosed
    exact hcl.trans (Subtype.coe_image_subset _ _)
  · apply Subset.antisymm
    · exact iUnion_subset fun k ↦ (image_mono interior_subset).trans (Subtype.coe_image_subset _ _)
    · intro x hx
      obtain ⟨k, hk⟩ := K.exists_mem ⟨x, hx⟩
      exact mem_iUnion.mpr ⟨k, ⟨x, hx⟩, K.subset_interior_succ k hk, rfl⟩

private lemma sobolev1JetLp_value_extendByZeroLpₗᵢ {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
    {V U : Opens E} (hVU : V ≤ U) (J : Sobolev1JetLp μ V 2) :
    Sobolev1JetLp.value
        (extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) J) =
      extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU)
        (Sobolev1JetLp.value J) := by
  apply Lp.ext
  have hae := coeFn_extendByZeroLpₗᵢ_comp (𝕜 := ℝ) V.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hVU) WithLp.fst rfl (Sobolev1JetLp.value_apply_ae J)
  filter_upwards [Sobolev1JetLp.value_apply_ae
      (extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) J),
    hae] with x h1 h2
  rw [h1, h2]

private lemma sobolev1JetLp_gradient_extendByZeroLpₗᵢ {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
    {V U : Opens E} (hVU : V ≤ U) (J : Sobolev1JetLp μ V 2) :
    Sobolev1JetLp.gradient
        (extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) J) =
      extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU)
        (Sobolev1JetLp.gradient J) := by
  apply Lp.ext
  have hae := coeFn_extendByZeroLpₗᵢ_comp (𝕜 := ℝ) V.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hVU) WithLp.snd rfl (Sobolev1JetLp.gradient_apply_ae J)
  filter_upwards [Sobolev1JetLp.gradient_apply_ae
      (extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) J),
    hae] with x h1 h2
  rw [h1, h2]

private lemma test_extendByZero_sobolev_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {V U₀ : Opens E} (hVU : V ≤ U₀)
    (u : W1p μ V 2) (ψ : 𝓓(U₀, ℝ)) (hψ : tsupport (ψ : E → ℝ) ⊆ (V : Set E)) (v : E) :
    let J := extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU)
      (u : Sobolev1JetLp μ V 2)
    ∫ x in U₀, (lineDeriv ℝ (ψ : E → ℝ) x v * Sobolev1JetLp.value J x +
      ψ x * Sobolev1JetLp.candidateWeakFDeriv J x v) ∂μ = 0 := by
  intro J
  let ψV : 𝓓(V, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
  have hweak := (mem_w1pSubmodule_iff (u : Sobolev1JetLp μ V 2)).mp u.2 ψV v
  have hval_ext : Sobolev1JetLp.value J =ᵐ[μ.restrict U₀]
      (V : Set E).indicator (Sobolev1JetLp.value (u : Sobolev1JetLp μ V 2)) := by
    rw [sobolev1JetLp_value_extendByZeroLpₗᵢ hVU]
    exact coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) _
  have hgrad_ext : Sobolev1JetLp.gradient J =ᵐ[μ.restrict U₀]
      (V : Set E).indicator (Sobolev1JetLp.gradient (u : Sobolev1JetLp μ V 2)) := by
    rw [sobolev1JetLp_gradient_extendByZeroLpₗᵢ hVU]
    exact coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) _
  have hint_eq : ∫ x in U₀, (lineDeriv ℝ (ψ : E → ℝ) x v * Sobolev1JetLp.value J x +
      ψ x * Sobolev1JetLp.candidateWeakFDeriv J x v) ∂μ =
      ∫ x in U₀, (V : Set E).indicator (fun x ↦
        lineDeriv ℝ (ψV : E → ℝ) x v * Sobolev1JetLp.value (u : Sobolev1JetLp μ V 2) x +
        ψV x * Sobolev1JetLp.candidateWeakFDeriv (u : Sobolev1JetLp μ V 2) x v) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ext, hgrad_ext] with x hv hg
    by_cases hxV : x ∈ (V : Set E)
    · have hv' : Sobolev1JetLp.value J x = Sobolev1JetLp.value (u : Sobolev1JetLp μ V 2) x := by
        simpa [hxV] using hv
      have hg' : Sobolev1JetLp.gradient J x =
          Sobolev1JetLp.gradient (u : Sobolev1JetLp μ V 2) x := by
        simpa [hxV] using hg
      simp only [indicator_of_mem hxV, ψV, TestFunction.coe_mk,
        Sobolev1JetLp.candidateWeakFDeriv_apply, hv', hg']
    · have hxts : x ∉ tsupport (ψ : E → ℝ) := fun h ↦ hxV (hψ h)
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxts
      have hd0 : lineDeriv ℝ (ψ : E → ℝ) x v = 0 := lineDeriv_of_notMem_tsupport hxts v
      simp [hxV, hψ0, hd0]
  rw [hint_eq, setIntegral_indicator V.isOpen.measurableSet,
    inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hVU)]
  exact hweak

private lemma ambient_energy_extendByZero {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {V U₀ : Opens E} (hVU : V ≤ U₀)
    {I : E → ℝ} (hIU₀ : MemLp I 2 (μ.restrict U₀)) (hIV : MemLp I 2 (μ.restrict V))
    (μ_reg : ℝ) (u : W1p μ V 2) :
    let J := extendByZeroLpₗᵢ ℝ μ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU)
      (u : Sobolev1JetLp μ V 2)
    ‖hIU₀.toLp I - Sobolev1JetLp.value J‖ ^ 2 + μ_reg * ‖Sobolev1JetLp.gradient J‖ ^ 2 =
      regionFidelity μ V I μ_reg u + ∫ x in (U₀ : Set E) \ (V : Set E), (I x) ^ 2 ∂μ := by
  intro J
  have hgrad_norm : ‖Sobolev1JetLp.gradient J‖ = ‖W1p.gradient u‖ := by
    rw [sobolev1JetLp_gradient_extendByZeroLpₗᵢ hVU, LinearIsometry.norm_map, W1p.gradient_coe]
  have hval_ext : Sobolev1JetLp.value J =ᵐ[μ.restrict U₀]
      (V : Set E).indicator (W1p.value u) := by
    rw [sobolev1JetLp_value_extendByZeroLpₗᵢ hVU, W1p.value_coe]
    exact coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hVU) _
  have hfid_int : ‖hIU₀.toLp I - Sobolev1JetLp.value J‖ ^ 2 =
      ∫ x in U₀, (I x - (V : Set E).indicator (W1p.value u) x) ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (hIU₀.toLp I - Sobolev1JetLp.value J)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hIU₀.toLp I) (Sobolev1JetLp.value J), hIU₀.coeFn_toLp,
      hval_ext] with x hsub hI_ae hv_ae
    rw [hsub, Pi.sub_apply, hI_ae, hv_ae, Real.norm_eq_abs, sq_abs]
  have hint_sq : IntegrableOn (fun x ↦ (I x - (V : Set E).indicator (W1p.value u) x) ^ 2)
      U₀ μ := by
    have hae : (fun x ↦ |I x - (V : Set E).indicator (W1p.value u) x| ^ 2) =ᵐ[μ.restrict U₀]
        fun x ↦ ‖(hIU₀.toLp I - Sobolev1JetLp.value J) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (hIU₀.toLp I) (Sobolev1JetLp.value J), hIU₀.coeFn_toLp,
        hval_ext] with x hsub hI_ae hv_ae
      rw [hsub, Pi.sub_apply, hI_ae, hv_ae, Real.norm_eq_abs]
    rw [IntegrableOn]
    refine Integrable.congr ((Lp.memLp (hIU₀.toLp I - Sobolev1JetLp.value J)).norm.integrable_sq)
      (hae.symm.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, sq_abs]
  have hsplit : ∫ x in U₀, (I x - (V : Set E).indicator (W1p.value u) x) ^ 2 ∂μ =
      (∫ x in V, (I x - W1p.value u x) ^ 2 ∂μ) +
        ∫ x in (U₀ : Set E) \ (V : Set E), (I x) ^ 2 ∂μ := by
    have hU₀_eq : (U₀ : Set E) = (V : Set E) ∪ ((U₀ : Set E) \ (V : Set E)) :=
      (union_sdiff_cancel (SetLike.coe_subset_coe.mpr hVU)).symm
    have hdisj : Disjoint (V : Set E) ((U₀ : Set E) \ (V : Set E)) := disjoint_sdiff_self_right
    have hintV : IntegrableOn (fun x ↦ (I x - (V : Set E).indicator (W1p.value u) x) ^ 2) V μ :=
      hint_sq.mono_set (SetLike.coe_subset_coe.mpr hVU)
    have hintD : IntegrableOn (fun x ↦ (I x - (V : Set E).indicator (W1p.value u) x) ^ 2)
        ((U₀ : Set E) \ (V : Set E)) μ :=
      hint_sq.mono_set sdiff_subset
    nth_rw 1 [hU₀_eq]
    rw [setIntegral_union hdisj (U₀.isOpen.measurableSet.diff V.isOpen.measurableSet)
      hintV hintD]
    congr 1
    · refine setIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ ?_
      rw [indicator_of_mem hx]
    · refine setIntegral_congr_fun (U₀.isOpen.measurableSet.diff V.isOpen.measurableSet)
        fun x hx ↦ ?_
      rw [indicator_of_notMem hx.2, sub_zero]
  rw [hfid_int, hsplit, hgrad_norm, regionFidelity_eq_norm_sq_add hIV μ_reg u,
    ← Lp.integral_norm_sq_eq_norm_sq (hIV.toLp I - W1p.value u)]
  have hsub_ae : (fun x ↦ ‖(hIV.toLp I - W1p.value u) x‖ ^ 2) =ᵐ[μ.restrict V]
      fun x ↦ (I x - W1p.value u x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hIV.toLp I) (W1p.value u), hIV.coeFn_toLp] with x hs hi
    rw [hs, Pi.sub_apply, hi, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hsub_ae]
  ring

/-- **Inner-compact lower semicontinuity of `regionFidelityInf`.** If `U n ≤ Ω`, `U₀ ≤ Ω`,
`I ∈ L²(Ω, μ)`, `0 < μ_reg`, and every compact subset `K ⊆ U₀` is eventually contained in `U n`,
then `regionFidelityInf μ U₀ I μ_reg ≤ liminf_{n → ∞} regionFidelityInf μ (U n) I μ_reg`. -/
theorem regionFidelityInf_le_liminf_of_tendsto_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : ℕ → Opens E} {U₀ Ω : Opens E}
    (hUΩ : ∀ n, U n ≤ Ω) (hU₀Ω : U₀ ≤ Ω) {I : E → ℝ} (hI : MemLp I 2 (μ.restrict Ω))
    {μ_reg : ℝ} (hμ : 0 < μ_reg)
    (hinner : ∀ K : Set E, IsCompact K → K ⊆ (U₀ : Set E) → ∀ᶠ n in atTop, K ⊆ (U n : Set E)) :
    regionFidelityInf μ U₀ I μ_reg ≤
      liminf (fun n ↦ regionFidelityInf μ (U n) I μ_reg) atTop := by
  let a : ℕ → ℝ := fun n ↦ regionFidelityInf μ (U n) I μ_reg
  let L : ℝ := liminf a atTop
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop a :=
    IsCoboundedUnder.of_frequently_le (a := regionFidelityInf μ Ω I μ_reg)
      (Frequently.of_forall fun n ↦ regionFidelityInf_mono (hUΩ n) hI hμ.le)
  have hfreq_lt (k : ℕ) : ∃ᶠ n in atTop, a n < L + 1 / ((k : ℝ) + 1) := by
    by_contra! hge
    have hle : L + 1 / ((k : ℝ) + 1) ≤ L := le_liminf_of_le hcobdd hge
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  obtain ⟨V, hV_mono, hV_cpt, hV_sub, hV_union⟩ := exists_compact_exhaustion_opens U₀
  have hV_le (k : ℕ) : V k ≤ U₀ := subset_closure.trans (hV_sub k)
  have hV_le_Ω (k : ℕ) : V k ≤ Ω := (hV_le k).trans hU₀Ω
  have hIU₀ : MemLp I 2 (μ.restrict U₀) := hI.mono_measure (Measure.restrict_mono hU₀Ω le_rfl)
  have hIV (k : ℕ) : MemLp I 2 (μ.restrict (V k)) :=
    hI.mono_measure (Measure.restrict_mono (hV_le_Ω k) le_rfl)
  have hex (k : ℕ) : ∃ u : W1p μ (V k) 2,
      regionFidelity μ (V k) I μ_reg u < L + 1 / ((k : ℝ) + 1) := by
    have hev : ∀ᶠ n in atTop, closure (V k : Set E) ⊆ (U n : Set E) :=
      hinner _ (hV_cpt k) (hV_sub k)
    obtain ⟨n, hVn, han⟩ := (hev.and_frequently (hfreq_lt k)).exists
    have hVUn : V k ≤ U n := subset_closure.trans hVn
    have hIUn : MemLp I 2 (μ.restrict (U n)) :=
      hI.mono_measure (Measure.restrict_mono (hUΩ n) le_rfl)
    obtain ⟨u, hu_eq, -⟩ := exists_regionFidelity_eq_regionFidelityInf (hIV k) hμ
    refine ⟨u, ?_⟩
    rw [hu_eq]
    exact (regionFidelityInf_mono hVUn hIUn hμ.le).trans_lt han
  choose u hu_lt using hex
  let J : ℕ → Sobolev1JetLp μ U₀ 2 := fun k ↦
    extendByZeroLpₗᵢ ℝ μ (V k).isOpen.nullMeasurableSet (hV_le k) (u k : Sobolev1JetLp μ (V k) 2)
  have hJ_bdd : IsBounded (range J) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (max ((L + 1 + ‖hIU₀.toLp I‖ ^ 2) / min (1 / 2 : ℝ) μ_reg) 0), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hmin_pos : 0 < min (1 / 2 : ℝ) μ_reg := lt_min (by norm_num) hμ
    have hJ_norm : ‖J k‖ = ‖u k‖ := LinearIsometry.norm_map _ _
    have hIk_le : ‖(hIV k).toLp I‖ ^ 2 ≤ ‖hIU₀.toLp I‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      have hae_k : (fun x ↦ ‖(hIV k).toLp I x‖ ^ 2) =ᵐ[μ.restrict (V k)] fun x ↦ (I x) ^ 2 := by
        filter_upwards [(hIV k).coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      have hae_0 : (fun x ↦ ‖hIU₀.toLp I x‖ ^ 2) =ᵐ[μ.restrict U₀] fun x ↦ (I x) ^ 2 := by
        filter_upwards [hIU₀.coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae_k, integral_congr_ae hae_0]
      have hint0 : IntegrableOn (fun x ↦ (I x) ^ 2) (U₀ : Set E) μ := by
        rw [IntegrableOn]
        simpa only [Real.norm_eq_abs, sq_abs] using hIU₀.norm.integrable_sq
      exact setIntegral_mono_set hint0 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hV_le k hx)
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have huk_lt1 : regionFidelity μ (V k) I μ_reg (u k) ≤ L + 1 := by
      linarith [hu_lt k, hk1]
    have hcoerc := min_mul_norm_sq_sub_le_regionFidelity (hIV k) μ_reg (u k)
    have hsq_le : ‖J k‖ ^ 2 ≤ (L + 1 + ‖hIU₀.toLp I‖ ^ 2) / min (1 / 2 : ℝ) μ_reg := by
      rw [hJ_norm, le_div_iff₀' hmin_pos]
      linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (hsq_le.trans (le_max_left _ _)))
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Sobolev1JetLp μ U₀ 2)) :=
    surjective_inclusionInDoubleDual_of_innerProductSpace
  obtain ⟨Jstar, φ, hφ, hJlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hJ_bdd) (fun k ↦ mem_range_self k)
  have hJstar_mem : Jstar ∈ w1pSubmodule μ U₀ 2 := by
    rw [mem_w1pSubmodule_iff]
    intro ψ v
    let dψLp : Lp ℝ 2 (μ.restrict U₀) :=
      testFunctionLp (mu := μ) (Omega := U₀) 2 (TestFunction.lineDerivCLM ℝ v ψ)
    let ψvFun : E → E := fun x ↦ ψ x • v
    have hψv_mem : MemLp ψvFun 2 (μ.restrict U₀) :=
      (ψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
        (ψ.hasCompactSupport.smul_right)
    let ψvLp : Lp E 2 (μ.restrict U₀) := hψv_mem.toLp ψvFun
    let Λ : StrongDual ℝ (Sobolev1JetLp μ U₀ 2) :=
      (innerSL ℝ dψLp).comp Sobolev1JetLp.valueL +
        (innerSL ℝ ψvLp).comp Sobolev1JetLp.gradientL
    have hΛ_apply (K : Sobolev1JetLp μ U₀ 2) :
        Λ K = ∫ x in U₀, (lineDeriv ℝ (ψ : E → ℝ) x v * Sobolev1JetLp.value K x +
          ψ x * Sobolev1JetLp.candidateWeakFDeriv K x v) ∂μ := by
      simp only [Λ, add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Sobolev1JetLp.valueL_apply, Sobolev1JetLp.gradientL_apply,
        L2.inner_def]
      have hdψ_ae : dψLp =ᵐ[μ.restrict U₀] fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x v := by
        filter_upwards [testFunctionLp_apply_ae (mu := μ) 2
          (TestFunction.lineDerivCLM ℝ v ψ)] with x hx
        rw [hx, TestFunction.lineDerivCLM_apply_of_le le_top]
      have h1 : Integrable (fun x ↦ ⟪dψLp x, Sobolev1JetLp.value K x⟫_ℝ) (μ.restrict U₀) :=
        L2.integrable_inner dψLp (Sobolev1JetLp.value K)
      have h2 : Integrable (fun x ↦ ⟪ψvLp x, Sobolev1JetLp.gradient K x⟫_ℝ) (μ.restrict U₀) :=
        L2.integrable_inner ψvLp (Sobolev1JetLp.gradient K)
      rw [← integral_add h1 h2]
      refine integral_congr_ae ?_
      filter_upwards [hdψ_ae, hψv_mem.coeFn_toLp] with x hd hψv
      rw [hd, hψv]
      simp only [ψvFun, RCLike.inner_apply, conj_trivial, real_inner_smul_left,
        Sobolev1JetLp.candidateWeakFDeriv_apply, mul_comm (Sobolev1JetLp.value K x)]
    obtain ⟨k₀, hk₀⟩ := ψ.hasCompactSupport.elim_finite_subcover (fun k ↦ (V k : Set E))
      (fun k ↦ (V k).isOpen) (fun x hx ↦ hV_union.symm.subset (ψ.tsupport_subset hx))
    have hK_sub_V₀ : tsupport (ψ : E → ℝ) ⊆ (V (k₀.sup id) : Set E) := by
      intro x hx
      obtain ⟨k, hkk₀, hxk⟩ := mem_iUnion₂.mp (hk₀ hx)
      exact hV_mono (Finset.le_sup (f := id) hkk₀) hxk
    have hΛ_ev : ∀ᶠ j in atTop, Λ (J (φ j)) = 0 := by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (k₀.sup id)] with j hj
      rw [hΛ_apply (J (φ j))]
      exact test_extendByZero_sobolev_eq_zero (hV_le (φ j)) (u (φ j)) ψ
        (hK_sub_V₀.trans (hV_mono hj)) v
    have hΛ_lim : Tendsto (fun j ↦ Λ (J (φ j))) atTop (𝓝 (Λ Jstar)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hJlim Λ
    rw [← hΛ_apply Jstar]
    exact tendsto_nhds_unique hΛ_lim
      (tendsto_const_nhds.congr' (Eventually.mono hΛ_ev fun _ h ↦ h.symm))
  let ustar : W1p μ U₀ 2 := ⟨Jstar, hJstar_mem⟩
  let E₀ : Sobolev1JetLp μ U₀ 2 → ℝ := fun K ↦
    ‖hIU₀.toLp I - Sobolev1JetLp.valueL K‖ ^ 2 + μ_reg * ‖Sobolev1JetLp.gradientL K‖ ^ 2
  have hE₀_conv : ConvexOn ℝ Set.univ E₀ := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    dsimp only [E₀]
    simp only [smul_eq_mul]
    rw [continuousLinearMap_quad_affine_comb (hIU₀.toLp I) Sobolev1JetLp.valueL
      Sobolev1JetLp.gradientL μ_reg x y hst]
    have hnonneg : 0 ≤ s * t * (‖Sobolev1JetLp.valueL x - Sobolev1JetLp.valueL y‖ ^ 2 +
        μ_reg * ‖Sobolev1JetLp.gradientL x - Sobolev1JetLp.gradientL y‖ ^ 2) := by
      have hμ0 : 0 ≤ μ_reg := hμ.le
      positivity
    linarith
  have hE₀_cont : Continuous E₀ :=
    ((continuous_const.sub Sobolev1JetLp.valueL.continuous).norm.pow 2).add
      (continuous_const.mul (Sobolev1JetLp.gradientL.continuous.norm.pow 2))
  have htail_lim : Tendsto (fun k ↦ ∫ x in (U₀ : Set E) \ (V k : Set E), (I x) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hbound : Integrable (fun x ↦ (I x) ^ 2) (μ.restrict U₀) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hIU₀.norm.integrable_sq
    have hrew (k : ℕ) : ∫ x in (U₀ : Set E) \ (V k : Set E), (I x) ^ 2 ∂μ =
        ∫ x in U₀, ((U₀ : Set E) \ (V k : Set E)).indicator (fun y ↦ (I y) ^ 2) x ∂μ := by
      rw [setIntegral_indicator (U₀.isOpen.measurableSet.diff (V k).isOpen.measurableSet),
        inter_eq_self_of_subset_right sdiff_subset]
    simp_rw [hrew]
    have hlim_dct := tendsto_integral_of_dominated_convergence
      (f := fun _ : E ↦ (0 : ℝ))
      (fun x ↦ (I x) ^ 2)
      (fun k ↦ hbound.aestronglyMeasurable.indicator
        (U₀.isOpen.measurableSet.diff (V k).isOpen.measurableSet))
      hbound
      (fun k ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ (U₀ : Set E) \ (V k : Set E)
        · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (I x))]
        · rw [indicator_of_notMem hx, norm_zero]
          exact sq_nonneg (I x))
      (ae_of_all _ fun x ↦ by
        by_cases hxU₀ : x ∈ (U₀ : Set E)
        · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hV_union.symm.subset hxU₀)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop k₀] with k hk
          exact (indicator_of_notMem (fun (h : x ∈ (U₀ : Set E) \ (V k : Set E)) ↦
            h.2 (hV_mono hk hk₀)) (fun y ↦ (I y) ^ 2)).symm
        · exact tendsto_const_nhds.congr fun k ↦
            (indicator_of_notMem (fun (h : x ∈ (U₀ : Set E) \ (V k : Set E)) ↦ hxU₀ h.1)
              (fun y ↦ (I y) ^ 2)).symm)
    simpa only [integral_zero] using hlim_dct
  have hE₀_J (k : ℕ) : E₀ (J k) = regionFidelity μ (V k) I μ_reg (u k) +
      ∫ x in (U₀ : Set E) \ (V k : Set E), (I x) ^ 2 ∂μ := by
    simp only [E₀, Sobolev1JetLp.valueL_apply, Sobolev1JetLp.gradientL_apply]
    exact ambient_energy_extendByZero (hV_le k) hIU₀ (hIV k) μ_reg (u k)
  have hlimsup_ub : Tendsto (fun j ↦ L + 1 / ((φ j : ℝ) + 1) +
      ∫ x in (U₀ : Set E) \ (V (φ j) : Set E), (I x) ^ 2 ∂μ) atTop (𝓝 L) := by
    have h1 : Tendsto (fun j ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun j ↦ ∫ x in (U₀ : Set E) \ (V (φ j) : Set E), (I x) ^ 2 ∂μ)
        atTop (𝓝 0) := htail_lim.comp hφ.tendsto_atTop
    simpa only [add_zero] using (tendsto_const_nhds.add h1).add h2
  have hE₀_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ E₀ (J (φ j))) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlimsup_ub.eventually (Iio_mem_nhds (lt_add_one L)))
    refine IsCoboundedUnder.of_frequently_le (a := max (L + 1)
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          fun j ↦ E₀ (J (φ j)))) ?_
    refine Frequently.of_forall fun j ↦ ?_
    rcases le_or_gt N j with hNj | hjN
    · have hle : E₀ (J (φ j)) ≤ L + 1 := by
        have hlt := hN j hNj
        rw [hE₀_J (φ j)]
        linarith [hu_lt (φ j), mem_Iio.mp hlt]
      exact hle.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ E₀ (J (φ j)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hjN))).trans (le_max_right _ _)
  have hE₀_lsc : E₀ Jstar ≤ liminf (fun j ↦ E₀ (J (φ j))) atTop :=
    hE₀_conv.le_liminf_of_tendsto_toWeakSpace isClosed_univ
      (hE₀_cont.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ Jstar)
      (fun j ↦ mem_univ (J (φ j))) hJlim hE₀_cobdd
  have hE₀_ustar : E₀ Jstar = regionFidelity μ U₀ I μ_reg ustar := by
    simp only [E₀, Sobolev1JetLp.valueL_apply, Sobolev1JetLp.gradientL_apply]
    rw [regionFidelity_eq_norm_sq_add hIU₀ μ_reg ustar, W1p.value_coe, W1p.gradient_coe]
  have hle_L : E₀ Jstar ≤ L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ j in atTop, E₀ (J (φ j)) ≤ L + ε := by
      filter_upwards [hlimsup_ub.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))] with j hj
      rw [hE₀_J (φ j)]
      linarith [hu_lt (φ j), mem_Iio.mp hj]
    have hbdd_sub : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ E₀ (J (φ j))) :=
      isBoundedUnder_of ⟨0, fun j ↦ by
        dsimp only [E₀]
        have hμ0 : 0 ≤ μ_reg := hμ.le
        change 0 ≤ _
        positivity⟩
    exact hE₀_lsc.trans (liminf_le_of_le hbdd_sub fun b hb ↦ by
      obtain ⟨j, hj1, hj2⟩ := (hb.and hev).exists
      exact hj1.trans hj2)
  exact (regionFidelityInf_le_regionFidelity hμ.le ustar).trans (hE₀_ustar ▸ hle_L)

/-- If `U n ≤ U₀`, `U₀ ≤ Ω`, `I ∈ L²(Ω, μ)`, `0 < μ_reg`, and every compact `K ⊆ U₀` is
eventually contained in `U n`, then
`regionFidelityInf μ (U n) I μ_reg → regionFidelityInf μ U₀ I μ_reg`. -/
theorem tendsto_regionFidelityInf_of_le_of_tendsto_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : ℕ → Opens E} {U₀ Ω : Opens E}
    (hUU₀ : ∀ n, U n ≤ U₀) (hU₀Ω : U₀ ≤ Ω) {I : E → ℝ} (hI : MemLp I 2 (μ.restrict Ω))
    {μ_reg : ℝ} (hμ : 0 < μ_reg)
    (hinner : ∀ K : Set E, IsCompact K → K ⊆ (U₀ : Set E) → ∀ᶠ n in atTop, K ⊆ (U n : Set E)) :
    Tendsto (fun n ↦ regionFidelityInf μ (U n) I μ_reg) atTop
      (𝓝 (regionFidelityInf μ U₀ I μ_reg)) := by
  have hIU₀ : MemLp I 2 (μ.restrict U₀) := hI.mono_measure (Measure.restrict_mono hU₀Ω le_rfl)
  have hmono (n : ℕ) : regionFidelityInf μ (U n) I μ_reg ≤ regionFidelityInf μ U₀ I μ_reg :=
    regionFidelityInf_mono (hUU₀ n) hIU₀ hμ.le
  have hliminf : regionFidelityInf μ U₀ I μ_reg ≤
      liminf (fun n ↦ regionFidelityInf μ (U n) I μ_reg) atTop :=
    regionFidelityInf_le_liminf_of_tendsto_inner (fun n ↦ (hUU₀ n).trans hU₀Ω) hU₀Ω hI hμ hinner
  have hlimsup : limsup (fun n ↦ regionFidelityInf μ (U n) I μ_reg) atTop ≤
      regionFidelityInf μ U₀ I μ_reg :=
    limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun n ↦ regionFidelityInf_nonneg hμ.le))
      (Eventually.of_forall hmono)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
    (isBoundedUnder_of ⟨regionFidelityInf μ U₀ I μ_reg, hmono⟩)
    (isBoundedUnder_of ⟨0, fun n ↦ regionFidelityInf_nonneg hμ.le⟩)

end InnerLSC

/-! ### Concrete planar disk witnesses and regularization sharpness -/

section Witnesses

/-- **Positive planar witness.** On the open unit disk `U = ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)`
with Lebesgue measure, constant datum `I ≡ c`, and `μ_reg = 1`, `W1p.const c` is the unique global
minimizer of `regionFidelity` and `regionFidelityInf volume U (fun _ ↦ c) 1 = 0`. -/
theorem isMinOn_regionFidelity_const_ball (c : ℝ) :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let _ : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) 2 (volume.restrict U) ∧
      IsMinOn (regionFidelity volume U (fun _ ↦ c) 1) univ (W1p.const c) ∧
      (∀ u : W1p volume U 2, IsMinOn (regionFidelity volume U (fun _ ↦ c) 1) univ u →
        u = W1p.const c) ∧
      regionFidelityInf volume U (fun _ ↦ c) 1 = 0 := by
  intro U _
  have hI : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) 2 (volume.restrict U) := memLp_const c
  have hval0 : regionFidelity volume U (fun _ ↦ c) 1 (W1p.const c) = 0 := by
    rw [regionFidelity_def, W1p.gradient_const, norm_zero, sq, mul_zero, mul_zero, add_zero]
    refine integral_eq_zero_of_ae ?_
    have hc := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) c
    rw [← W1p.value_const (mu := volume) (Omega := U) (p := 2) c] at hc
    filter_upwards [hc] with x hx
    rw [hx, Function.const_apply, sub_self, sq, mul_zero, Pi.zero_apply]
  have hmin : IsMinOn (regionFidelity volume U (fun _ ↦ c) 1) univ (W1p.const c) :=
    isMinOn_iff.mpr fun v _ ↦ hval0.symm ▸ regionFidelity_nonneg zero_le_one v
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_isMinOn_regionFidelity hI zero_lt_one
  have hu_eq : ∀ u : W1p volume U 2,
      IsMinOn (regionFidelity volume U (fun _ ↦ c) 1) univ u → u = W1p.const c :=
    fun u hu ↦ (huniq u hu).trans (huniq (W1p.const c) hmin).symm
  have hinf : regionFidelityInf volume U (fun _ ↦ c) 1 = 0 :=
    le_antisymm ((regionFidelityInf_le_regionFidelity zero_le_one (W1p.const c)).trans_eq hval0)
      (regionFidelityInf_nonneg zero_le_one)
  exact ⟨hI, hmin, hu_eq, hinf⟩

/-- **Regularization-sharpness witness (`μ_reg = 0`).** On `U = ball 0 1 ⊂ EuclideanSpace ℝ (Fin 2)`
with Lebesgue measure, the indicator `I = (ball 0 (1 / 2)).indicator 1` lies in `L²(U)` and has
`regionFidelityInf volume U I 0 = 0`, yet no `u ∈ W^{1,2}(U)` attains the infimum `0`. -/
theorem regionFidelityInf_indicator_ball_zero_and_no_minimizer :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let I : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 (1 / 2 : ℝ)).indicator 1
    MemLp I 2 (volume.restrict U) ∧
      regionFidelityInf volume U I 0 = 0 ∧
      (¬ ∃ u : W1p volume U 2, regionFidelity volume U I 0 u = 0) ∧
      ¬ ∃ u : W1p volume U 2, IsMinOn (regionFidelity volume U I 0) univ u := by
  intro U I
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  have hI : MemLp I 2 (volume.restrict U) :=
    MemLp.of_bound ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
        · simp only [I, indicator_of_mem hx, Pi.one_apply, norm_one, le_refl]
        · simp only [I, indicator_of_notMem hx, norm_zero, zero_le_one])
  have hinf0 : regionFidelityInf volume U I 0 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (regionFidelityInf_nonneg le_rfl)
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
      (W1p0.denseRange_valueL_two (mu := volume) (Omega := U) (hI.toLp I))
      (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    have hle := regionFidelityInf_le_regionFidelity (I := I) (μ_reg := 0) le_rfl
      (w : W1p volume U 2)
    rw [regionFidelity_eq_norm_sq_add hI 0 (w : W1p volume U 2), zero_mul, add_zero] at hle
    have hdist : ‖hI.toLp I - W1p.value (w : W1p volume U 2)‖ < Real.sqrt ε := by
      simpa only [dist_eq_norm, W1p0.valueL_apply, dist_comm] using hw
    have hsq : ‖hI.toLp I - W1p.value (w : W1p volume U 2)‖ ^ 2 ≤ ε :=
      (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2).trans_eq (Real.sq_sqrt hε.le)
    linarith
  have hno_zero : ¬ ∃ u : W1p volume U 2, regionFidelity volume U I 0 u = 0 := by
    rintro ⟨u, hu⟩
    rw [regionFidelity_eq_norm_sq_add hI 0 u, zero_mul, add_zero] at hu
    have hval_eq : W1p.value u = hI.toLp I :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu))).symm
    have hval_ae : W1p.value u =ᵐ[volume.restrict U] I :=
      hval_eq ▸ hI.coeFn_toLp
    let V₁ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
    let V₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
    have hV₁U : V₁ ≤ U := fun x hx ↦
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx).trans (by norm_num))
    have hV₂U : V₂ ≤ U := fun _ hx ↦ hx.1
    have hgrad₁ : ∀ᵐ x ∂volume.restrict (V₁ : Set _), W1p.gradient u x = 0 := by
      have hu1 : ∀ᵐ x ∂volume.restrict (V₁ : Set _),
          W1p.value (u - W1p.const 1) x = 0 := by
        have hsub := (W1p.value_sub_ae u (W1p.const 1)).filter_mono
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₁U) le_rfl))
        have hc := (Lp.coeFn_const (2 : ℝ≥0∞)
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)).filter_mono
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₁U) le_rfl))
        have huI := hval_ae.filter_mono
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₁U) le_rfl))
        filter_upwards [hsub, hc, huI, ae_restrict_mem V₁.isOpen.measurableSet] with
          x hs hcx hxu hxV₁
        have hxball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := hxV₁
        rw [hs, Pi.sub_apply, hxu, W1p.value_const, hcx, Function.const_apply]
        dsimp only [I]
        rw [indicator_of_mem hxball, Pi.one_apply, sub_self]
      have hg := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hV₁U hu1
      simpa only [W1p.gradient_sub, W1p.gradient_const, sub_zero] using hg
    have hgrad₂ : ∀ᵐ x ∂volume.restrict (V₂ : Set _), W1p.gradient u x = 0 := by
      have hu0 : ∀ᵐ x ∂volume.restrict (V₂ : Set _), W1p.value u x = 0 := by
        filter_upwards [hval_ae.filter_mono
            (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₂U) le_rfl)),
          ae_restrict_mem V₂.isOpen.measurableSet] with x hxu hxV₂
        have hxnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) :=
          fun h ↦ hxV₂.2 (ball_subset_closedBall h)
        dsimp only [I] at hxu
        rw [hxu, indicator_of_notMem hxnot]
      exact W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hV₂U hu0
    have hsph : volume (sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) = 0 :=
      Measure.addHaar_sphere volume 0 (1 / 2)
    have hgrad_all : W1p.gradient u = 0 := by
      apply Lp.ext
      rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
      have h1 := (ae_restrict_iff' V₁.isOpen.measurableSet).mp hgrad₁
      have h2 := (ae_restrict_iff' V₂.isOpen.measurableSet).mp hgrad₂
      have hs := measure_eq_zero_iff_ae_notMem.mp hsph
      have hz := (ae_restrict_iff' U.isOpen.measurableSet).mp
        (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))))
      filter_upwards [h1, h2, hs, hz] with x hx1 hx2 hxs hx0 hxU
      rcases lt_trichotomy ‖x‖ (1 / 2 : ℝ) with hlt | heq | hgt
      · exact (hx1 (mem_ball_zero_iff.mpr hlt)).trans (hx0 hxU).symm
      · exact False.elim (hxs (mem_sphere_zero_iff_norm.mpr heq))
      · exact (hx2 ⟨hxU, fun hmem ↦ not_le_of_gt hgt (mem_closedBall_zero_iff.mp hmem)⟩).trans
          (hx0 hxU).symm
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected hgrad_all
    have hIc : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))), I x = c := by
      filter_upwards [hval_ae, hc] with x h1 h2
      exact h1.symm.trans h2
    have hc1 : 1 = c := by
      have hne1 : volume (V₁ : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
        V₁.isOpen.measure_ne_zero volume ⟨0, mem_ball_self (by norm_num)⟩
      have hV₁_ae : ∀ᵐ x ∂volume.restrict (V₁ : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) = c := by
        filter_upwards [hIc.filter_mono
            (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₁U) le_rfl)),
          ae_restrict_mem V₁.isOpen.measurableSet] with x hx hmem
        have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := hmem
        dsimp only [I] at hx
        rwa [indicator_of_mem hxb, Pi.one_apply] at hx
      by_contra hne
      apply hne1
      rw [← Measure.restrict_apply_univ (s := (V₁ : Set (EuclideanSpace ℝ (Fin 2))))]
      exact measure_mono_null (fun _ _ ↦ hne) (ae_iff.mp hV₁_ae)
    have hc0 : 0 = c := by
      let p : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
      have hp_norm : ‖p‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
      have hpV₂ : p ∈ (V₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
        ⟨mem_ball_zero_iff.mpr (by rw [hp_norm]; norm_num),
          fun h ↦ by linarith [mem_closedBall_zero_iff.mp h, hp_norm]⟩
      have hne2 : volume (V₂ : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
        V₂.isOpen.measure_ne_zero volume ⟨p, hpV₂⟩
      have hV₂_ae : ∀ᵐ x ∂volume.restrict (V₂ : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) = c := by
        filter_upwards [hIc.filter_mono
            (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV₂U) le_rfl)),
          ae_restrict_mem V₂.isOpen.measurableSet] with x hx hmem
        have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) :=
          fun h ↦ hmem.2 (ball_subset_closedBall h)
        dsimp only [I] at hx
        rwa [indicator_of_notMem hnot] at hx
      by_contra hne
      apply hne2
      rw [← Measure.restrict_apply_univ (s := (V₂ : Set (EuclideanSpace ℝ (Fin 2))))]
      exact measure_mono_null (fun _ _ ↦ hne) (ae_iff.mp hV₂_ae)
    linarith
  have hno_min : ¬ ∃ u : W1p volume U 2, IsMinOn (regionFidelity volume U I 0) univ u := by
    rintro ⟨u, hu⟩
    have hle : regionFidelity volume U I 0 u ≤ regionFidelityInf volume U I 0 :=
      le_csInf ⟨_, ⟨u, mem_univ u, rfl⟩⟩ fun _ ⟨v, _, hv⟩ ↦ hv ▸ isMinOn_iff.mp hu v (mem_univ v)
    have hge : 0 ≤ regionFidelity volume U I 0 u := regionFidelity_nonneg le_rfl u
    rw [hinf0] at hle
    exact hno_zero ⟨u, le_antisymm hle hge⟩
  exact ⟨hI, hinf0, hno_zero, hno_min⟩

end Witnesses

end TauCeti
