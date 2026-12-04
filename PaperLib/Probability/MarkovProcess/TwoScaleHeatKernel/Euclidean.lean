/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovProcess.TwoScaleHeatKernel.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Heat Kernels and Weak Bakry–Émery Sharpness Counterexamples

Unconditional constructions and proofs (under standard Lean axioms) illustrating the two-scale
volume regularity, symmetric heat-kernel, sub-Gaussian HKE, and weak Bakry–Émery predicates on
Euclidean spaces:

* `ProbabilityTheory.euclideanHeatKernel` and `ProbabilityTheory.euclideanHeatSemigroup`: the
  standard Brownian transition density $p_t(x, y) = (2\pi t)^{-d/2} \exp(-\|x - y\|^2 / (2t))$
  and associated $L^2$-contraction semigroup on any finite-dimensional real inner product space $E$
  (covering both $\mathbb{R}$ and $\mathbb{R}^2$), satisfying `HasTwoScaleVolumeRegularity` (for
  `[Nontrivial E]`), `IsSymmetricHeatKernel`, and `HasTwoScaleSubGaussianHKE` with $\alpha = d$
  and $\beta = 2$.
* `ProbabilityTheory.satisfiesWeakBE_realHeatKernel`: unconditional proof of
  `SatisfiesWeakBE volume (euclideanHeatKernel ℝ) 2 2 1 1` on $\mathbb{R}$ ($\alpha_i = 1$,
  $\beta_i = 2$, $\kappa_i = \beta_i - \alpha_i = 1$) via the exact Gaussian total-variation
  identity
  $\int_{\mathbb{R}} |p_t(x, z) - p_t(y, z)|\,dz = 2 \int_{-|x - y|/2}^{|x - y|/2} p_t(0, u)\,du$.
* `ProbabilityTheory.not_satisfiesWeakBE_of_one_lt_realHeatKernel`: exponent sharpness on
  $\mathbb{R}$, showing `SatisfiesWeakBE volume (euclideanHeatKernel ℝ) 2 2 κ₁ κ₂` fails for
  every $\kappa_1 > 1$.
* `ProbabilityTheory.gaussian2D_satisfies_VR_and_HKE_eq` and
  `ProbabilityTheory.not_satisfiesWeakBE_sub_gaussian2D`: $\alpha_i < \beta_i$ sharpness on
  $\mathbb{R}^2$, where `HasTwoScaleVolumeRegularity`, `IsSymmetricHeatKernel`, and
  `HasTwoScaleSubGaussianHKE` all hold with $\alpha_i = \beta_i = 2$, while $\kappa_i = 0$ fails
  `SatisfiesWeakBE`.

## Main declarations

* `ProbabilityTheory.euclideanHeatKernel`, `ProbabilityTheory.euclideanHeatSemigroup`
* `ProbabilityTheory.hasTwoScaleVolumeRegularity_euclidean`,
  `ProbabilityTheory.isSymmetricHeatKernel_euclideanHeatKernel`,
  `ProbabilityTheory.hasTwoScaleSubGaussianHKE_euclideanHeatKernel`
* `ProbabilityTheory.satisfiesWeakBE_realHeatKernel`,
  `ProbabilityTheory.not_satisfiesWeakBE_of_one_lt_realHeatKernel`
* `ProbabilityTheory.gaussian2D_satisfies_VR_and_HKE_eq`,
  `ProbabilityTheory.not_satisfiesWeakBE_sub_gaussian2D`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Euclidean Heat Kernel and Semigroup -/

section EuclideanKernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Brownian transition density $p_t(x, y) = (2\pi t)^{-d/2} \exp(-\|x - y\|^2 / (2t)) =
K_{t/2}(x - y)$ for $t > 0$ (guarded $0$ for $t \le 0$) on a finite-dimensional real inner product
space $E$. -/
noncomputable def euclideanHeatKernel (t : ℝ) (x y : E) : ℝ :=
  if 0 < t then TauCeti.heatKernel (t / 2) (x - y) else 0

/-- Definitional unfolding of `ProbabilityTheory.euclideanHeatKernel`. -/
lemma euclideanHeatKernel_def (t : ℝ) (x y : E) :
    euclideanHeatKernel E t x y = if 0 < t then TauCeti.heatKernel (t / 2) (x - y) else 0 := rfl

/-- Evaluation of `euclideanHeatKernel` for $t > 0$. -/
@[simp, grind =]
lemma euclideanHeatKernel_of_pos {t : ℝ} (ht : 0 < t) (x y : E) :
    euclideanHeatKernel E t x y = TauCeti.heatKernel (t / 2) (x - y) := by
  simp [euclideanHeatKernel_def, ht]

/-- Vanishing of `euclideanHeatKernel` for $t \le 0$. -/
@[simp, grind =]
lemma euclideanHeatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : E) :
    euclideanHeatKernel E t x y = 0 := by
  simp [euclideanHeatKernel_def, not_lt.mpr ht]

/-- Vanishing of `euclideanHeatKernel` at $t = 0$. -/
lemma euclideanHeatKernel_zero (x y : E) : euclideanHeatKernel E 0 x y = 0 :=
  euclideanHeatKernel_of_nonpos E le_rfl x y

/-- Spatial symmetry of `euclideanHeatKernel`. -/
lemma euclideanHeatKernel_symm (t : ℝ) (x y : E) :
    euclideanHeatKernel E t x y = euclideanHeatKernel E t y x := by
  by_cases ht : 0 < t
  · rw [euclideanHeatKernel_of_pos E ht, euclideanHeatKernel_of_pos E ht, ← TauCeti.heatKernel_neg,
      neg_sub]
  · simp [not_lt.mp ht]

/-- Nonnegativity of `euclideanHeatKernel`. -/
lemma euclideanHeatKernel_nonneg (t : ℝ) (x y : E) : 0 ≤ euclideanHeatKernel E t x y := by
  by_cases ht : 0 < t
  · rw [euclideanHeatKernel_of_pos E ht]
    exact (TauCeti.heatKernel_pos (half_pos ht) _).le
  · simp [not_lt.mp ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma heatSemigroup_symm_aux (s : ℝ≥0) (hs : s ≠ 0)
    (u v : Lp ℝ 2 (volume : Measure E)) :
    ⟪TauCeti.heatSemigroup (E := E) (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) s u, v⟫ =
      ⟪u, TauCeti.heatSemigroup (E := E) (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) s v⟫ := by
  have hs_pos : 0 < (s : ℝ) := by positivity
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hint : ∀ w : Lp ℝ 2 (volume : Measure E),
      Integrable (fun y : E ↦
        TauCeti.heatKernel (s : ℝ) y • (volume : Measure E).translateLp 2 (-y) w) := by
    intro w
    have hcont : Continuous (fun y : E ↦
        TauCeti.heatKernel (s : ℝ) y • (volume : Measure E).translateLp 2 (-y) w) := by
      refine (TauCeti.contDiff_heatKernel (E := E) (k := ⊤) (s : ℝ)).continuous.smul ?_
      exact (Measure.continuous_translateLp hp2 w).comp continuous_neg
    refine ((TauCeti.integrable_heatKernel (E := E) hs_pos).const_mul ‖w‖).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs_pos y).le,
      LinearIsometryEquiv.norm_map, mul_comm]
  have hL :
      ⟪TauCeti.heatSemigroup (E := E) (F := ℝ) hp2 s u, v⟫ =
        ∫ y : E, TauCeti.heatKernel (s : ℝ) y *
          ⟪(volume : Measure E).translateLp 2 (-y) u, v⟫ := by
    rw [TauCeti.heatSemigroup_apply_apply hp2 hs u, real_inner_comm]
    have hcomm := (innerSL ℝ v).integral_comp_comm (hint u)
    simpa only [innerSL_apply_apply, inner_smul_right, real_inner_comm] using hcomm.symm
  have hR :
      ⟪u, TauCeti.heatSemigroup (E := E) (F := ℝ) hp2 s v⟫ =
        ∫ y : E, TauCeti.heatKernel (s : ℝ) y *
          ⟪u, (volume : Measure E).translateLp 2 (-y) v⟫ := by
    rw [TauCeti.heatSemigroup_apply_apply hp2 hs v]
    have hcomm := (innerSL ℝ u).integral_comp_comm (hint v)
    simpa only [innerSL_apply_apply, inner_smul_right] using hcomm.symm
  rw [hL, hR, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [TauCeti.heatKernel_neg, neg_neg]
  congr 1
  have h_unit := ((volume : Measure E).translateLp 2 (-y)).inner_map_map
    ((volume : Measure E).translateLp 2 y u) v
  rw [← h_unit]
  congr 1
  rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add, neg_add_cancel,
    Measure.translateLp_zero]

/-- The standard Euclidean heat semigroup $(e^{t\Delta / 2})_{t \ge 0}$ packaged as a
`SymmetricContractionSemigroup` on $L^2(E, \mathrm{volume})$. -/
noncomputable def euclideanHeatSemigroup :
    SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure E)) where
  op t := (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) (Real.toNNReal (t / 2))
  op_zero := by simp [TauCeti.heatSemigroup_zero]
  op_add {s t} hs ht := by
    rw [add_div, Real.toNNReal_add (div_nonneg hs zero_le_two) (div_nonneg ht zero_le_two)]
    exact (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).map_add' _ _
  opNorm_le_one {t} _ :=
    (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).contracting _
  symm {t} _ u v := by
    by_cases ht0 : Real.toNNReal (t / 2) = 0
    · simp [ht0]
    · exact heatSemigroup_symm_aux E _ ht0 u v
  tendsto_zero u := by
    have hcont_nn : Tendsto (fun t : ℝ ↦ Real.toNNReal (t / 2)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.toNNReal (t / 2)) :=
        continuous_real_toNNReal.comp (continuous_id.div_const 2)
      simpa only [zero_div, Real.toNNReal_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have h0 : Tendsto (fun s : ℝ≥0 ↦
        TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num) s u)
        (𝓝 0) (𝓝 u) := by
      have h := (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
        (by norm_num)).continuousAt_zero' u
      change Tendsto (fun s : ℝ≥0 ↦
        TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num) s u)
        (𝓝 0) (𝓝 (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num) 0 u)) at h
      rw [TauCeti.heatSemigroup_zero, ContinuousLinearMap.id_apply] at h
      exact h
    exact (h0.comp hcont_nn).mono_left nhdsWithin_le_nhds

/-- Positive-time evaluation of `euclideanHeatSemigroup`. -/
lemma euclideanHeatSemigroup_op_apply (t : ℝ) (u : Lp ℝ 2 (volume : Measure E)) :
    (euclideanHeatSemigroup E).op t u =
      TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)
        (Real.toNNReal (t / 2)) u := rfl

/-- Any nontrivial finite-dimensional real inner product space satisfies two-scale volume
regularity $\mathrm{VR}(d, d)$ where $d = \dim_{\mathbb{R}} E \ge 1$. -/
theorem hasTwoScaleVolumeRegularity_euclidean [Nontrivial E] :
    HasTwoScaleVolumeRegularity (volume : Measure E)
      (Module.finrank ℝ E : ℝ) (Module.finrank ℝ E : ℝ) := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hd_r_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hd_pos
  let c₀ : ℝ := √Real.pi ^ Module.finrank ℝ E /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) ?_
    exact Real.Gamma_pos_of_pos (by positivity)
  refine ⟨hd_r_pos, hd_r_pos, c₀, c₀, hc₀_pos, hc₀_pos, fun x {r} hr ↦ ?_⟩
  rw [InnerProductSpace.volume_ball x r, twoScaleProfile_self hd_r_pos.ne' hr.le,
    Real.rpow_natCast, ENNReal.ofReal_mul hc₀_pos.le,
    ENNReal.ofReal_pow hr.le, mul_comm (ENNReal.ofReal c₀)]
  exact ⟨le_rfl, le_rfl⟩

/-- `euclideanHeatKernel` paired with `euclideanHeatSemigroup` is a symmetric conservative heat
kernel on $(E, \mathrm{volume})$. -/
theorem isSymmetricHeatKernel_euclideanHeatKernel :
    IsSymmetricHeatKernel (volume : Measure E) (euclideanHeatSemigroup E)
      (euclideanHeatKernel E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    simp_rw [TauCeti.heatKernel_apply]
    fun_prop
  · intro t _ x y; exact euclideanHeatKernel_nonneg E t x y
  · intro t _ x y; exact euclideanHeatKernel_symm E t x y
  · intro t ht x
    have hint_val : ∫ y : E, euclideanHeatKernel E t x y = 1 := by
      have hfn : (fun y ↦ euclideanHeatKernel E t x y) =
          fun y ↦ TauCeti.heatKernel (t / 2) (y - x) := by
        ext y
        rw [euclideanHeatKernel_of_pos E ht, ← TauCeti.heatKernel_neg, neg_sub]
      rw [hfn, integral_sub_right_eq_self (TauCeti.heatKernel (t / 2)) x]
      exact TauCeti.integral_heatKernel (half_pos ht)
    exact ⟨Integrable.of_integral_ne_zero (by rw [hint_val]; exact one_ne_zero), hint_val⟩
  · intro s t hs ht x y
    have hconv := congr_fun
      (TauCeti.heatKernel_convolution_heatKernel (E := E) (half_pos hs) (half_pos ht)) (x - y)
    rw [convolution_def] at hconv
    have hsub := integral_sub_left_eq_self
      (fun u ↦ TauCeti.heatKernel (s / 2) u * TauCeti.heatKernel (t / 2) ((x - y) - u)) volume x
    have hstep : (∫ z : E, euclideanHeatKernel E s x z * euclideanHeatKernel E t z y) =
        ∫ u : E, TauCeti.heatKernel (s / 2) u * TauCeti.heatKernel (t / 2) ((x - y) - u) := by
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [euclideanHeatKernel_of_pos E hs, euclideanHeatKernel_of_pos E ht,
        show (x - y) - (x - z) = z - y by abel]
    have hck : euclideanHeatKernel E (s + t) x y =
        ∫ z : E, euclideanHeatKernel E s x z * euclideanHeatKernel E t z y := by
      rw [hstep, euclideanHeatKernel_of_pos E (add_pos hs ht), add_div, ← hconv]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hpos_val : 0 < euclideanHeatKernel E (s + t) x y := by
      rw [euclideanHeatKernel_of_pos E (add_pos hs ht)]
      exact TauCeti.heatKernel_pos (half_pos (add_pos hs ht)) (x - y)
    exact ⟨Integrable.of_integral_ne_zero (by rw [← hck]; exact hpos_val.ne'), hck⟩
  · intro t ht f
    have hne : Real.toNNReal (t / 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]
      linarith
    have hae := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hne f
    filter_upwards [hae] with x hx
    rw [euclideanHeatSemigroup_op_apply, hx, convolution_def, heatKernelOp_apply]
    have hcoe : ((Real.toNNReal (t / 2) : ℝ≥0) : ℝ) = t / 2 :=
      Real.coe_toNNReal (t / 2) (half_pos ht).le
    rw [hcoe]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsub := integral_sub_left_eq_self
      (fun u ↦ TauCeti.heatKernel (t / 2) u * (f : E → ℝ) (x - u)) volume x
    rw [← hsub]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [euclideanHeatKernel_of_pos E ht, show x - (x - y) = y by abel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Exact two-scale sub-Gaussian heat kernel bounds `HasTwoScaleSubGaussianHKE` for
`euclideanHeatKernel E` with $\alpha_1 = \alpha_2 = \dim_{\mathbb{R}} E$ and
$\beta_1 = \beta_2 = 2$ whenever `Nontrivial E` holds. -/
theorem hasTwoScaleSubGaussianHKE_euclideanHeatKernel [Nontrivial E] :
    HasTwoScaleSubGaussianHKE (euclideanHeatKernel E)
      (Module.finrank ℝ E : ℝ) (Module.finrank ℝ E : ℝ) 2 2 := by
  have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  have hc1_pos : 0 < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  refine ⟨hd_pos, hd_pos, le_rfl, by linarith, le_rfl, by linarith,
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2), 1 / 2,
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2), 1 / 2,
    hc1_pos, by norm_num, hc1_pos, by norm_num, fun {t} ht x y ↦ ?_⟩
  have hprof_t : (twoScaleProfile ((Module.finrank ℝ E : ℝ) / 2)
      ((Module.finrank ℝ E : ℝ) / 2) t)⁻¹ = t ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [twoScaleProfile_self (by positivity) ht.le, ← Real.rpow_neg ht.le, neg_div]
  have hprof_d : t * twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t) =
      dist x y ^ 2 / t := by
    norm_num
    rw [twoScaleProfile_self two_ne_zero (div_nonneg dist_nonneg ht.le), Real.rpow_two, div_pow]
    field_simp [ht.ne']
  have hker_eq : euclideanHeatKernel E t x y =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-((1 / 2 : ℝ) * (dist x y ^ 2 / t))) := by
    rw [euclideanHeatKernel_of_pos E ht, TauCeti.heatKernel_apply, ← dist_eq_norm]
    have h4 : 4 * Real.pi * (t / 2) = (2 * Real.pi) * t := by ring
    have hexp : -dist x y ^ 2 / (4 * (t / 2)) = -((1 / 2 : ℝ) * (dist x y ^ 2 / t)) := by ring
    rw [h4, hexp, Real.mul_rpow (by positivity) ht.le]
  have hbound_eq :
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (twoScaleProfile ((Module.finrank ℝ E : ℝ) / 2)
          ((Module.finrank ℝ E : ℝ) / 2) t)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * t *
          twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t)) =
      euclideanHeatKernel E t x y := by
    rw [hprof_t, show -(1 / 2 : ℝ) * t *
        twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t) =
        -((1 / 2 : ℝ) * (t * twoScaleProfile ((2 : ℝ) / (2 - 1))
          ((2 : ℝ) / (2 - 1)) (dist x y / t))) by ring, hprof_d, hker_eq]
  rw [hbound_eq]
  exact ⟨le_rfl, le_rfl⟩

end EuclideanKernel

/-! ### 2. 1D Real Heat Kernel: Base Case `SatisfiesWeakBE` and Exponent Sharpness -/

section Real1DBaseCase

private lemma heatKernel_real_le_of_abs_le {s u v : ℝ} (hs : 0 < s) (huv : |u| ≤ |v|) :
    TauCeti.heatKernel s v ≤ TauCeti.heatKernel s u := by
  simp only [TauCeti.heatKernel_apply, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
  nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]

/-- Exact total-variation bound for the 1D real heat kernel: for all $t > 0$ and
$x, y \in \mathbb{R}$,
$\int_{\mathbb{R}} |p_t(x, z) - p_t(y, z)|\,dz \le \sqrt{2/\pi}\,|x - y|\,/\sqrt{t}$. -/
theorem integral_abs_sub_realHeatKernel_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∫ z : ℝ, |euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z| ≤
      Real.sqrt (2 / Real.pi) * (dist x y / Real.sqrt t) := by
  wlog hxy : x ≤ y with H
  · push Not at hxy
    have h1 := H ht y x hxy.le
    simpa only [abs_sub_comm, dist_comm] using h1
  have hs : 0 < t / 2 := half_pos ht
  let m : ℝ := (x + y) / 2
  let δ : ℝ := (y - x) / 2
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith
  have hint_x : Integrable (fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (x - z)) := by
    have hfn : (fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (x - z)) =
        fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (z - x) := by
      ext z; rw [← TauCeti.heatKernel_neg, neg_sub]
    rw [hfn]
    exact (TauCeti.integrable_heatKernel (E := ℝ) hs).comp_sub_right x
  have hint_y : Integrable (fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (y - z)) := by
    have hfn : (fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (y - z)) =
        fun z : ℝ ↦ TauCeti.heatKernel (t / 2) (z - y) := by
      ext z; rw [← TauCeti.heatKernel_neg, neg_sub]
    rw [hfn]
    exact (TauCeti.integrable_heatKernel (E := ℝ) hs).comp_sub_right y
  have hint_abs : Integrable (fun z : ℝ ↦
      |TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)|) :=
    (hint_x.sub hint_y).abs
  have hle_on_Iic : ∀ z ∈ Set.Iic m,
      TauCeti.heatKernel (t / 2) (y - z) ≤ TauCeti.heatKernel (t / 2) (x - z) := by
    intro z hz
    refine heatKernel_real_le_of_abs_le hs ?_
    have hzx : z ≤ (x + y) / 2 := hz
    rw [abs_of_nonneg (by linarith : 0 ≤ y - z), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hle_on_Ioi : ∀ z ∈ Set.Ioi m,
      TauCeti.heatKernel (t / 2) (x - z) ≤ TauCeti.heatKernel (t / 2) (y - z) := by
    intro z hz
    refine heatKernel_real_le_of_abs_le hs ?_
    have hmz : (x + y) / 2 < z := hz
    rw [abs_sub_comm x z, abs_of_nonneg (by linarith : 0 ≤ z - x), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsplit : (∫ z : ℝ,
        |TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)|) =
      (∫ z in Set.Iic m,
        (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z))) +
      (∫ z in Set.Ioi m,
        (TauCeti.heatKernel (t / 2) (y - z) - TauCeti.heatKernel (t / 2) (x - z))) := by
    have h1 : (∫ z in Set.Iic m,
          |TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)|) =
        ∫ z in Set.Iic m,
          (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)) :=
      setIntegral_congr_fun measurableSet_Iic fun z hz ↦
        abs_of_nonneg (sub_nonneg.mpr (hle_on_Iic z hz))
    have h2 : (∫ z in Set.Ioi m,
          |TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)|) =
        ∫ z in Set.Ioi m,
          (TauCeti.heatKernel (t / 2) (y - z) - TauCeti.heatKernel (t / 2) (x - z)) :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        rw [← neg_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hle_on_Ioi z hz))]
    have hadd := (integral_add_compl (s := Set.Iic m) measurableSet_Iic hint_abs).symm
    rw [compl_Iic, h1, h2] at hadd
    exact hadd
  have hsym_int :
      (∫ z in Set.Ioi m,
        (TauCeti.heatKernel (t / 2) (y - z) - TauCeti.heatKernel (t / 2) (x - z))) =
      (∫ z in Set.Iic m,
        (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z))) := by
    let φ : ℝ → ℝ := fun w ↦ TauCeti.heatKernel (t / 2) (y - w) - TauCeti.heatKernel (t / 2) (x - w)
    have htrans := integral_sub_left_eq_self
      (fun w ↦ (Set.Ioi m).indicator φ w) volume (2 * m)
    have hind : (fun w : ℝ ↦ (Set.Ioi m).indicator φ (2 * m - w)) =
        (Set.Iio m).indicator
          (fun z ↦ TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)) := by
      ext w
      by_cases hw : w < m
      · have hw' : m < 2 * m - w := by linarith
        simp only [Set.indicator_of_mem (show w ∈ Set.Iio m from hw),
          Set.indicator_of_mem (show 2 * m - w ∈ Set.Ioi m from hw'), φ]
        rw [show y - (2 * m - w) = w - x by dsimp only [m]; ring,
          show x - (2 * m - w) = w - y by dsimp only [m]; ring,
          ← TauCeti.heatKernel_neg (x := w - x), ← TauCeti.heatKernel_neg (x := w - y),
          neg_sub, neg_sub]
      · have hw' : ¬ m < 2 * m - w := by linarith
        simp [hw, hw']
    have hset_iio : ∫ z in Set.Iio m,
        (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)) =
      ∫ z in Set.Iic m,
        (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)) :=
      setIntegral_congr_set Iio_ae_eq_Iic
    rw [← hset_iio, ← integral_indicator measurableSet_Iio, ← hind, htrans,
      integral_indicator measurableSet_Ioi]
  have hIic_eq :
      (∫ z in Set.Iic m,
        (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z))) =
      ∫ u in Set.Ico (-δ) δ, TauCeti.heatKernel (t / 2) u := by
    rw [integral_sub hint_x.integrableOn hint_y.integrableOn]
    have hx_int : (∫ z in Set.Iic m, TauCeti.heatKernel (t / 2) (x - z)) =
        ∫ u in Set.Ici (-δ), TauCeti.heatKernel (t / 2) u := by
      have hmap := integral_sub_left_eq_self
        (fun u ↦ (Set.Ici (-δ)).indicator (TauCeti.heatKernel (t / 2)) u) volume x
      have hind : (fun z : ℝ ↦ (Set.Ici (-δ)).indicator (TauCeti.heatKernel (t / 2)) (x - z)) =
          (Set.Iic m).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (x - z)) := by
        ext z
        by_cases hz : z ≤ m
        · have hz' : -δ ≤ x - z := by dsimp only [m, δ] at hz ⊢; linarith
          simp [hz, hz']
        · have hz' : ¬ -δ ≤ x - z := by dsimp only [m, δ] at hz ⊢; linarith
          simp [hz, hz']
      rw [← integral_indicator measurableSet_Iic, ← hind, hmap,
        integral_indicator measurableSet_Ici]
    have hy_int : (∫ z in Set.Iic m, TauCeti.heatKernel (t / 2) (y - z)) =
        ∫ u in Set.Ici δ, TauCeti.heatKernel (t / 2) u := by
      have hmap := integral_sub_left_eq_self
        (fun u ↦ (Set.Ici δ).indicator (TauCeti.heatKernel (t / 2)) u) volume y
      have hind : (fun z : ℝ ↦ (Set.Ici δ).indicator (TauCeti.heatKernel (t / 2)) (y - z)) =
          (Set.Iic m).indicator (fun z ↦ TauCeti.heatKernel (t / 2) (y - z)) := by
        ext z
        by_cases hz : z ≤ m
        · have hz' : δ ≤ y - z := by dsimp only [m, δ] at hz ⊢; linarith
          simp [hz, hz']
        · have hz' : ¬ δ ≤ y - z := by dsimp only [m, δ] at hz ⊢; linarith
          simp [hz, hz']
      rw [← integral_indicator measurableSet_Iic, ← hind, hmap,
        integral_indicator measurableSet_Ici]
    rw [hx_int, hy_int]
    have hsub_set : Set.Ici δ ⊆ Set.Ici (-δ) := Set.Ici_subset_Ici.mpr (by linarith)
    have hdiff_set : Set.Ici (-δ) \ Set.Ici δ = Set.Ico (-δ) δ := by
      ext u; simp [and_comm]
    rw [← setIntegral_sdiff measurableSet_Ici
      (TauCeti.integrable_heatKernel (E := ℝ) hs).integrableOn hsub_set, hdiff_set]
  have h_ico_le : ∫ u in Set.Ico (-δ) δ, TauCeti.heatKernel (t / 2) u ≤
      (2 * δ) * (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) := by
    have hbd : ∀ u ∈ Set.Ico (-δ) δ,
        TauCeti.heatKernel (t / 2) u ≤ (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) := by
      intro u _
      have hk := TauCeti.heatKernel_le (E := ℝ) hs u
      simpa only [Module.finrank_self, Nat.cast_one,
        show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring] using hk
    have hm_le := setIntegral_mono_on
      (TauCeti.integrable_heatKernel (E := ℝ) hs).integrableOn
      (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico hbd
    refine hm_le.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith),
      show δ - -δ = 2 * δ by ring]
  have hconst_eq : 2 * (2 * δ) * (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) =
      Real.sqrt (2 / Real.pi) * (dist x y / Real.sqrt t) := by
    have h2δ : 2 * δ = dist x y := by
      dsimp only [δ]; rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    have hpi_t : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) =
        1 / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, one_div]
    rw [h2δ, hpi_t, Real.sqrt_div zero_le_two]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsp, hst, hs2_ne]
    nlinarith [hs2]
  simp only [euclideanHeatKernel_of_pos ℝ ht]
  calc ∫ z : ℝ, |TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)|
      = 2 * ∫ z in Set.Iic m,
          (TauCeti.heatKernel (t / 2) (x - z) - TauCeti.heatKernel (t / 2) (y - z)) := by
        rw [hsplit, hsym_int, two_mul]
    _ = 2 * ∫ u in Set.Ico (-δ) δ, TauCeti.heatKernel (t / 2) u := by rw [hIic_eq]
    _ ≤ 2 * ((2 * δ) * (2 * Real.pi * t) ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h_ico_le zero_le_two
    _ = Real.sqrt (2 / Real.pi) * (dist x y / Real.sqrt t) := by
        rw [← mul_assoc]; exact hconst_eq

/-- Unconditional verification of `SatisfiesWeakBE` for the 1D real Brownian heat kernel
(`α₁ = α₂ = 1`, `β₁ = β₂ = 2`, `κ₁ = κ₂ = βᵢ - αᵢ = 1`). -/
theorem satisfiesWeakBE_realHeatKernel :
    SatisfiesWeakBE (volume : Measure ℝ) (euclideanHeatKernel ℝ) 2 2 1 1 := by
  refine ⟨two_pos, two_pos, one_pos, one_pos, Real.sqrt (2 / Real.pi),
    Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos), ?_⟩
  intro f hf M hM0 hM t ht x y
  have hker := isSymmetricHeatKernel_euclideanHeatKernel ℝ
  have hint_x := hker.integrable_mul_of_ae_bound ht x hf.aestronglyMeasurable hM
  have hint_y := hker.integrable_mul_of_ae_bound ht y hf.aestronglyMeasurable hM
  have hint_diff : Integrable (fun z ↦ (euclideanHeatKernel ℝ t x z -
      euclideanHeatKernel ℝ t y z) * f z) := by
    refine (hint_x.sub hint_y).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hint_bd : Integrable (fun z ↦
      |euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z| * M) :=
    (((hker.integrable ht x).sub (hker.integrable ht y)).abs).mul_const M
  have hprof_num : twoScaleProfile 1 1 (dist x y) = dist x y := by
    rw [twoScaleProfile_self one_ne_zero dist_nonneg, Real.rpow_one]
  have hprof_den : twoScaleProfile ((1 : ℝ) / 2) ((1 : ℝ) / 2) t = Real.sqrt t := by
    rw [twoScaleProfile_self (by norm_num) ht.le, Real.sqrt_eq_rpow]
  rw [hprof_num, hprof_den, heatKernelOp_apply, heatKernelOp_apply, ← integral_sub hint_x hint_y]
  calc |∫ z : ℝ, (euclideanHeatKernel ℝ t x z * f z - euclideanHeatKernel ℝ t y z * f z)|
      = |∫ z : ℝ, (euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z) * f z| := by
        congr 1; congr 1 with z; ring
    _ ≤ ∫ z : ℝ, |(euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z) * f z| :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, |euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z| * M := by
        refine integral_mono_ae hint_diff.abs hint_bd ?_
        filter_upwards [hM] with z hz
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = (∫ z : ℝ, |euclideanHeatKernel ℝ t x z - euclideanHeatKernel ℝ t y z|) * M :=
        integral_mul_const M _
    _ ≤ (Real.sqrt (2 / Real.pi) * (dist x y / Real.sqrt t)) * M :=
        mul_le_mul_of_nonneg_right (integral_abs_sub_realHeatKernel_le ht x y) hM0

/-- Sharpness of the caloric Hölder exponent $\kappa_1 = \beta_1 - \alpha_1 = 1$ on $\mathbb{R}$:
for every $\kappa_1 > 1$ and every $\kappa_2 \in \mathbb{R}$,
`SatisfiesWeakBE volume (euclideanHeatKernel ℝ) 2 2 κ₁ κ₂` fails. -/
theorem not_satisfiesWeakBE_of_one_lt_realHeatKernel {κ₁ : ℝ} (hκ₁ : 1 < κ₁) (κ₂ : ℝ) :
    ¬ SatisfiesWeakBE (volume : Measure ℝ) (euclideanHeatKernel ℝ) 2 2 κ₁ κ₂ := by
  intro hwbe
  obtain ⟨C, hC, hbd⟩ := hwbe.exists_const
  let f : ℝ → ℝ := fun z ↦ if 0 < z then 1 else if z < 0 then -1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hf_bd : ∀ᵐ z ∂(volume : Measure ℝ), |f z| ≤ 1 :=
    ae_of_all _ fun z ↦ by dsimp only [f]; split_ifs <;> norm_num
  have h_zero : heatKernelOp (euclideanHeatKernel ℝ) volume 1 f 0 = 0 := by
    rw [heatKernelOp_apply]
    have h_odd : ∀ z : ℝ, euclideanHeatKernel ℝ 1 0 (-z) * f (-z) =
        -(euclideanHeatKernel ℝ 1 0 z * f z) := by
      intro z
      rw [euclideanHeatKernel_of_pos ℝ one_pos, euclideanHeatKernel_of_pos ℝ one_pos,
        zero_sub, zero_sub, TauCeti.heatKernel_neg, TauCeti.heatKernel_neg]
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · have hnz : 0 < -z := neg_pos.mpr hz
        simp [f, hz, hnz, not_lt.mpr hz.le]
      · simp [f]
      · have hnz : -z < 0 := neg_lt_zero.mpr hz
        simp [f, hz, hnz, not_lt.mpr hz.le]
    have hneg_eq : (∫ z : ℝ, euclideanHeatKernel ℝ 1 0 z * f z) =
        -∫ z : ℝ, euclideanHeatKernel ℝ 1 0 z * f z := by
      calc (∫ z : ℝ, euclideanHeatKernel ℝ 1 0 z * f z)
          = ∫ z : ℝ, euclideanHeatKernel ℝ 1 0 (-z) * f (-z) :=
            (integral_neg_eq_self (fun z ↦ euclideanHeatKernel ℝ 1 0 z * f z) volume).symm
        _ = ∫ z : ℝ, -(euclideanHeatKernel ℝ 1 0 z * f z) := by
            congr 1 with z; exact h_odd z
        _ = -∫ z : ℝ, euclideanHeatKernel ℝ 1 0 z * f z := integral_neg _
    linarith
  have hk1_pos : 0 < TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) :=
    TauCeti.heatKernel_pos (by norm_num) _
  let r : ℝ := min (1 / 2 : ℝ) ((TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) / C) ^ (1 / (κ₁ - 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hk1_pos hC) _)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le_one : r ≤ 1 := hr_le_half.trans (by norm_num)
  have hr_eval : heatKernelOp (euclideanHeatKernel ℝ) volume 1 f r =
      ∫ u in Set.Ico (-r) r, TauCeti.heatKernel (1 / 2 : ℝ) u := by
    rw [heatKernelOp_apply]
    have hint_K : Integrable (fun z : ℝ ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) := by
      have hfn : (fun z : ℝ ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) =
          fun z : ℝ ↦ TauCeti.heatKernel (1 / 2 : ℝ) (z - r) := by
        ext z; rw [← TauCeti.heatKernel_neg, neg_sub]
      rw [hfn]
      exact (TauCeti.integrable_heatKernel (E := ℝ) (by norm_num)).comp_sub_right r
    have hsplit : (∫ z : ℝ, euclideanHeatKernel ℝ 1 r z * f z) =
        (∫ z in Set.Ioi 0, TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) -
        (∫ z in Set.Iio 0, TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) := by
      have h_ae : (fun z : ℝ ↦ euclideanHeatKernel ℝ 1 r z * f z) =ᵐ[volume]
          fun z ↦ (Set.Ioi (0 : ℝ)).indicator (fun w ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - w)) z -
            (Set.Iio (0 : ℝ)).indicator (fun w ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - w)) z := by
        have hne : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
          rw [ae_iff, show {z : ℝ | ¬ z ≠ 0} = ({0} : Set ℝ) by ext z; simp]
          simp
        filter_upwards [hne] with z hz
        rw [euclideanHeatKernel_of_pos ℝ one_pos]
        rcases lt_or_gt_of_ne hz with hlt | hgt
        · simp [f, hlt, not_lt.mpr hlt.le]
        · simp [f, hgt, not_lt.mpr hgt.le]
      rw [integral_congr_ae h_ae, integral_sub (hint_K.indicator measurableSet_Ioi)
        (hint_K.indicator measurableSet_Iio), integral_indicator measurableSet_Ioi,
        integral_indicator measurableSet_Iio]
    have h_pos_int : (∫ z in Set.Ioi 0, TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) =
        ∫ u in Set.Iio r, TauCeti.heatKernel (1 / 2 : ℝ) u := by
      have hmap := integral_sub_left_eq_self
        (fun u ↦ (Set.Iio r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) u) volume r
      have hind : (fun z : ℝ ↦ (Set.Iio r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) (r - z)) =
          (Set.Ioi (0 : ℝ)).indicator (fun z ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) := by
        ext z
        by_cases hz : 0 < z
        · have hz' : r - z < r := by linarith
          simp [hz, hz']
        · have hz' : ¬ r - z < r := by linarith
          simp [hz, hz']
      rw [← integral_indicator measurableSet_Ioi, ← hind, hmap,
        integral_indicator measurableSet_Iio]
    have h_neg_int : (∫ z in Set.Iio 0, TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) =
        ∫ u in Set.Iio (-r), TauCeti.heatKernel (1 / 2 : ℝ) u := by
      have hmap := integral_sub_left_eq_self
        (fun u ↦ (Set.Ioi r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) u) volume r
      have hind : (fun z : ℝ ↦ (Set.Ioi r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) (r - z)) =
          (Set.Iio (0 : ℝ)).indicator (fun z ↦ TauCeti.heatKernel (1 / 2 : ℝ) (r - z)) := by
        ext z
        by_cases hz : z < 0
        · have hz' : r < r - z := by linarith
          simp [hz, hz']
        · have hz' : ¬ r < r - z := by linarith
          simp [hz, hz']
      have hrefl : (∫ u in Set.Ioi r, TauCeti.heatKernel (1 / 2 : ℝ) u) =
          ∫ u in Set.Iio (-r), TauCeti.heatKernel (1 / 2 : ℝ) u := by
        have hneg := integral_neg_eq_self
          (fun u ↦ (Set.Ioi r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) u)
        have hind2 : (fun u : ℝ ↦ (Set.Ioi r).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) (-u)) =
            (Set.Iio (-r)).indicator (TauCeti.heatKernel (1 / 2 : ℝ)) := by
          ext u
          by_cases hu : u < -r
          · have hu' : r < -u := by linarith
            simp [hu, hu', TauCeti.heatKernel_neg]
          · have hu' : ¬ r < -u := by linarith
            simp [hu, hu']
        rw [← integral_indicator measurableSet_Ioi, ← hneg, hind2,
          integral_indicator measurableSet_Iio]
      rw [← integral_indicator measurableSet_Iio, ← hind, hmap,
        integral_indicator measurableSet_Ioi, hrefl]
    have hsub_set : Set.Iio (-r) ⊆ Set.Iio r := Set.Iio_subset_Iio (by linarith)
    have hdiff_set : Set.Iio r \ Set.Iio (-r) = Set.Ico (-r) r := by
      ext u; simp [and_comm]
    rw [hsplit, h_pos_int, h_neg_int,
      ← setIntegral_sdiff measurableSet_Iio
        (TauCeti.integrable_heatKernel (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        hsub_set, hdiff_set]
  have hr_lb : 2 * r * TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) ≤
      heatKernelOp (euclideanHeatKernel ℝ) volume 1 f r := by
    rw [hr_eval]
    have hbd : ∀ u ∈ Set.Ico (-r) r,
        TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) ≤ TauCeti.heatKernel (1 / 2 : ℝ) u := by
      intro u hu
      refine heatKernel_real_le_of_abs_le (by norm_num) ?_
      rw [abs_one, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm := setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
      (TauCeti.integrable_heatKernel (E := ℝ) (by norm_num)).integrableOn measurableSet_Ico hbd
    refine le_trans ?_ hm
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith),
      show r - -r = 2 * r by ring, mul_comm]
  have h_wbe := hbd f hf_meas 1 zero_le_one hf_bd one_pos r 0
  rw [h_zero, sub_zero, abs_of_nonneg ((by positivity : 0 ≤ 2 * r * _).trans hr_lb),
    Real.dist_eq, sub_zero, abs_of_pos hr_pos, twoScaleProfile_of_mem_Ioc _ _ ⟨hr_pos, hr_le_one⟩,
    twoScaleProfile_one, div_one, mul_one] at h_wbe
  have hle : 2 * r * TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) ≤ C * r ^ κ₁ := hr_lb.trans h_wbe
  have hr_pow : r ^ (κ₁ - 1) ≤ TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) / C := by
    have hr_min := min_le_right (1 / 2 : ℝ)
      ((TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) / C) ^ (1 / (κ₁ - 1)))
    have h_rpow := Real.rpow_le_rpow hr_pos.le hr_min (sub_pos.mpr hκ₁).le
    rw [← Real.rpow_mul (div_pos hk1_pos hC).le,
      one_div_mul_cancel (sub_pos.mpr hκ₁).ne', Real.rpow_one] at h_rpow
    exact h_rpow
  have h_mul : C * r ^ κ₁ ≤ TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) * r := by
    have hsplit_pow : r ^ κ₁ = r ^ (κ₁ - 1) * r := by
      calc r ^ κ₁ = r ^ ((κ₁ - 1) + 1) := by ring_nf
        _ = r ^ (κ₁ - 1) * r ^ (1 : ℝ) := Real.rpow_add hr_pos _ _
        _ = r ^ (κ₁ - 1) * r := by rw [Real.rpow_one]
    calc C * r ^ κ₁ = (C * r ^ (κ₁ - 1)) * r := by rw [hsplit_pow]; ring
      _ ≤ (C * (TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) / C)) * r := by
          gcongr
      _ = TauCeti.heatKernel (1 / 2 : ℝ) (1 : ℝ) * r := by field_simp [hC.ne']
  linarith [mul_pos hk1_pos hr_pos]

end Real1DBaseCase

/-! ### 3. $\alpha_i < \beta_i$ Sharpness on $\mathbb{R}^2$ -/

section Gaussian2DSharpness

/-- On $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), all three standing assumptions of Gao–Yang—
`HasTwoScaleVolumeRegularity volume 2 2`, `IsSymmetricHeatKernel`, and
`HasTwoScaleSubGaussianHKE ... 2 2 2 2`—hold unconditionally, with $\alpha_i = \beta_i = 2$. -/
theorem gaussian2D_satisfies_VR_and_HKE_eq :
    HasTwoScaleVolumeRegularity (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 2 ∧
      IsSymmetricHeatKernel (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (euclideanHeatSemigroup (EuclideanSpace ℝ (Fin 2)))
        (euclideanHeatKernel (EuclideanSpace ℝ (Fin 2))) ∧
      HasTwoScaleSubGaussianHKE (euclideanHeatKernel (EuclideanSpace ℝ (Fin 2))) 2 2 2 2 := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  refine ⟨?_, isSymmetricHeatKernel_euclideanHeatKernel _, ?_⟩
  · simpa only [hdim] using
      hasTwoScaleVolumeRegularity_euclidean (EuclideanSpace ℝ (Fin 2))
  · simpa only [hdim] using
      hasTwoScaleSubGaussianHKE_euclideanHeatKernel (EuclideanSpace ℝ (Fin 2))

/-- At the critical dimension equality $\alpha_i = \beta_i = 2$ on $\mathbb{R}^2$, the Gao–Yang
exponent formula $\kappa_i = \beta_i - \alpha_i = 0$ fails `SatisfiesWeakBE`. -/
theorem not_satisfiesWeakBE_sub_gaussian2D :
    ¬ SatisfiesWeakBE (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (euclideanHeatKernel (EuclideanSpace ℝ (Fin 2))) 2 2 (2 - 2) (2 - 2) := by
  intro h
  have hk := h.kappa_one_pos
  linarith

end Gaussian2DSharpness

end ProbabilityTheory
