module

public import PaperLib.Analysis.Sobolev.WeightedPoincare.Basic
public import PaperLib.Analysis.Sobolev.WeightedPoincare.BorellBrascampLieb
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Derivative-Free Modified Weighted Poincaré Inequality and Cauchy Weight Bridge

This module introduces the local $L^2$-deviation functional `localDeviation` on
`EuclideanSpace ℝ (Fin d)`, defines the associated derivative-free modified weighted Poincaré
predicate `SupportsModifiedPoincare` and optimal constant `modifiedPoincareConstant`, and proves
that for measurable nonnegative weights `0 ≤ v ≤ w`, the modified Poincaré constant is controlled
by a dimension-dependent constant times `1 + weightedPoincareConstant v w`. It also bridges the
Bobkov–Ledoux Cauchy weighted Poincaré inequality to `SupportsWeightedPoincare` and
`weightedPoincareConstant`.

## Main declarations

* `PaperLib.MeasureTheory.localDeviation`: the unit-ball local $L^2$-deviation
  `x ↦ √(∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2)`.
* `PaperLib.MeasureTheory.aestronglyMeasurable_localDeviation_sq`,
  `PaperLib.MeasureTheory.aestronglyMeasurable_localDeviation`: measurability of the local
  deviation for any `AEStronglyMeasurable` map.
* `PaperLib.MeasureTheory.SupportsModifiedPoincare`,
  `PaperLib.MeasureTheory.modifiedPoincareConstant`: derivative-free modified weighted Poincaré
  predicate and optimal constant `C_P*(v, w) : ℝ≥0∞` on `L^∞` test functions.
* `PaperLib.MeasureTheory.exists_supportsModifiedPoincare_of_supportsWeightedPoincare`,
  `PaperLib.MeasureTheory.exists_modifiedPoincareConstant_le`,
  `PaperLib.MeasureTheory.exists_modifiedPoincare_bound_of_weightedPoincare`: dimension-dependent
  control `C_P*(v, w) ≤ c(d) * (1 + C_P(v, w))` for measurable weights `0 ≤ v ≤ w`.
* `PaperLib.MeasureTheory.supportsWeightedPoincare_cauchy`,
  `PaperLib.MeasureTheory.weightedPoincareConstant_cauchy_le`,
  `PaperLib.MeasureTheory.weightedPoincareConstant_normalizedCauchy_le`: Cauchy weight bridge
  `C_P(w_β / (1 + ‖·‖^2), w_β) ≤ 1 / (2 * β)` for `(d : ℝ) + 1 ≤ β`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Convolution ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Local $L^2$-Deviation Functional -/

section LocalDeviation

variable {d : ℕ}

/-- The local unit-ball $L^2$-deviation of `u : EuclideanSpace ℝ (Fin d) → ℂ` at `x`:
`localDeviation u x = √(∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2)`. -/
def localDeviation (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2)

theorem localDeviation_def (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localDeviation u x = Real.sqrt (∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem localDeviation_apply (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localDeviation u x = Real.sqrt (∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2) := by
  rfl

/-- `localDeviation u x` is always nonnegative. -/
theorem localDeviation_nonneg (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localDeviation u x :=
  Real.sqrt_nonneg _

/-- The square of `localDeviation u x` equals `∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2`. -/
theorem localDeviation_sq (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localDeviation u x ^ 2 = ∫ y in Metric.ball x 1, ‖u y - u x‖ ^ 2 := by
  rw [localDeviation_apply]
  exact Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)

/-- The local deviation of a constant function vanishes everywhere. -/
theorem localDeviation_const (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    localDeviation (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  simp [localDeviation_apply]

/-- The squared local deviation of any `AEStronglyMeasurable` map is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_localDeviation_sq {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun x ↦ localDeviation u x ^ 2) volume := by
  set v := hu.mk u
  have hv_sm : StronglyMeasurable v := hu.stronglyMeasurable_mk
  have huv : u =ᵐ[volume] v := hu.ae_eq_mk
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | dist p.2 p.1 < 1}
  have hS : MeasurableSet S :=
    (continuous_snd.dist continuous_fst).isOpen_preimage _ isOpen_Iio |>.measurableSet
  have hK : StronglyMeasurable
      (S.indicator fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v p.2 - v p.1‖ ^ 2) := by
    refine StronglyMeasurable.indicator ?_ hS
    exact (((hv_sm.comp_measurable measurable_snd).sub
      (hv_sm.comp_measurable measurable_fst)).norm).pow 2
  have hint_sm : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y, S.indicator (fun p ↦ ‖v p.2 - v p.1‖ ^ 2) (x, y)) :=
    hK.integral_prod_right'
  refine hint_sm.aestronglyMeasurable.congr ?_
  filter_upwards [huv] with x hx
  rw [localDeviation_sq]
  have hsec : (fun y ↦ S.indicator (fun p ↦ ‖v p.2 - v p.1‖ ^ 2) (x, y)) =
      (Metric.ball x 1).indicator (fun y ↦ ‖v y - v x‖ ^ 2) := by
    ext y
    by_cases hy : dist y x < 1 <;> simp [S, Metric.mem_ball, hy]
  rw [hsec, integral_indicator measurableSet_ball]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [huv] with y hy _
  rw [hy, hx]

/-- The local deviation of any `AEStronglyMeasurable` map is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_localDeviation {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (localDeviation u) volume := by
  have hsq := aestronglyMeasurable_localDeviation_sq hu
  have heq : localDeviation u = fun x ↦ Real.sqrt (localDeviation u x ^ 2) := by
    ext x
    rw [Real.sqrt_sq (localDeviation_nonneg u x)]
  rw [heq]
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq

end LocalDeviation

/-! ### 2. Modified Weighted Poincaré Predicate and Optimal Constant -/

section ModifiedPoincare

variable {d : ℕ}

/-- A pair of weights `(v, w)` on `EuclideanSpace ℝ (Fin d)` supports a derivative-free modified
weighted Poincaré inequality with constant `C` if `0 ≤ C` and every `u ∈ L^∞(ℝ^d, ℂ)` satisfies
`⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ≤
  ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x)`. -/
def SupportsModifiedPoincare (v w : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, MemLp u ∞ volume →
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume

theorem supportsModifiedPoincare_def (v w : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) :
    SupportsModifiedPoincare v w C =
      (0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, MemLp u ∞ volume →
        (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume) := by
  rfl

@[grind =]
theorem supportsModifiedPoincare_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} :
    SupportsModifiedPoincare v w C ↔
      0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, MemLp u ∞ volume →
        (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume :=
  Iff.rfl

/-- The optimal derivative-free modified weighted Poincaré constant `C_P*(v, w) : ℝ≥0∞`, defined
as the infimum over all `C : ℝ≥0` such that `SupportsModifiedPoincare v w C`. -/
def modifiedPoincareConstant (v w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : SupportsModifiedPoincare v w C), (C : ℝ≥0∞)

theorem modifiedPoincareConstant_def (v w : EuclideanSpace ℝ (Fin d) → ℝ) :
    modifiedPoincareConstant v w =
      ⨅ (C : ℝ≥0) (_ : SupportsModifiedPoincare v w C), (C : ℝ≥0∞) := by
  rfl

/-- Monotonicity of `SupportsModifiedPoincare` in the constant `C`. -/
theorem SupportsModifiedPoincare.mono {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C C' : ℝ}
    (h : SupportsModifiedPoincare v w C) (hle : C ≤ C') :
    SupportsModifiedPoincare v w C' := by
  refine ⟨h.1.trans hle, fun u hu ↦ (h.2 u hu).trans ?_⟩
  gcongr

/-- Any admissible constant `C` bounds `modifiedPoincareConstant v w` from above. -/
theorem SupportsModifiedPoincare.modifiedPoincareConstant_le
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (h : SupportsModifiedPoincare v w C) :
    modifiedPoincareConstant v w ≤ ENNReal.ofReal C := by
  rw [modifiedPoincareConstant_def, ENNReal.ofReal_eq_coe_nnreal h.1]
  exact iInf₂_le (⟨C, h.1⟩ : ℝ≥0) h

/-- Characterization of `modifiedPoincareConstant v w < r`. -/
theorem modifiedPoincareConstant_lt_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ≥0∞} :
    modifiedPoincareConstant v w < r ↔
      ∃ C : ℝ≥0, SupportsModifiedPoincare v w C ∧ (C : ℝ≥0∞) < r := by
  rw [modifiedPoincareConstant_def, iInf_lt_iff]
  simp only [iInf_lt_iff, exists_prop]

/-- `modifiedPoincareConstant v w` is finite if and only if `(v, w)` supports a modified weighted
Poincaré inequality with some nonnegative real constant `C`. -/
theorem modifiedPoincareConstant_ne_top_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} :
    modifiedPoincareConstant v w ≠ ⊤ ↔ ∃ C : ℝ, SupportsModifiedPoincare v w C := by
  rw [← lt_top_iff_ne_top, modifiedPoincareConstant_lt_iff]
  exact ⟨fun ⟨C, hC, _⟩ ↦ ⟨C, hC⟩, fun ⟨C, hC⟩ ↦ ⟨⟨C, hC.1⟩, hC, ENNReal.coe_lt_top⟩⟩

/-- For any `r : ℝ≥0∞` strictly exceeding `modifiedPoincareConstant v w` and any `u ∈ L^∞`, the
weighted variance of `u` is bounded by `r` times its weighted squared local deviation integral. -/
theorem modifiedPoincareConstant_apply_le_of_lt {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ≥0∞} (hr : modifiedPoincareConstant v w < r) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemLp u ∞ volume) :
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      r * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume := by
  obtain ⟨C, hC, hlt⟩ := modifiedPoincareConstant_lt_iff.mp hr
  refine (hC.2 u hu).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  gcongr

/-- Applying the optimal modified weighted Poincaré constant `modifiedPoincareConstant v w` to
`u ∈ L^∞` when `modifiedPoincareConstant v w ≠ ⊤` and the weighted squared local deviation
integral is finite (`≠ ⊤`). -/
theorem modifiedPoincareConstant_apply_le {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : modifiedPoincareConstant v w ≠ ⊤) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemLp u ∞ volume)
    (hfin : (∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume) ≠ ⊤) :
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      modifiedPoincareConstant v w *
        ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume := by
  set I := ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume
  rcases eq_or_ne I 0 with hI0 | hI_pos
  · obtain ⟨C, hC₀⟩ := modifiedPoincareConstant_ne_top_iff.mp hC
    refine (hC₀.2 u hu).trans ?_
    change ENNReal.ofReal C * I ≤ modifiedPoincareConstant v w * I
    rw [hI0, mul_zero, mul_zero]
  · rw [modifiedPoincareConstant_def]
    have hsub : (⨅ (C : ℝ≥0) (_ : SupportsModifiedPoincare v w C), (C : ℝ≥0∞)) =
        ⨅ p : {C : ℝ≥0 // SupportsModifiedPoincare v w C}, (p.1 : ℝ≥0∞) := by
      rw [iInf_subtype']
    rw [hsub, ENNReal.iInf_mul_of_ne (by positivity) hfin]
    refine le_iInf fun p ↦ ?_
    simpa only [ENNReal.ofReal_coe_nnreal] using p.2.2 u hu

end ModifiedPoincare

/-! ### 3. Smooth Mollification Comparison (`C_P*(v, w) ≤ c(d) * (1 + C_P(v, w))`) -/

section MollificationComparison

private def unitHalfBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def unitMollifier (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (unitHalfBump d).normed volume

private lemma contDiff_unitMollifier (d : ℕ) : ContDiff ℝ ∞ (unitMollifier d) :=
  (unitHalfBump d).contDiff_normed

private lemma hasCompactSupport_unitMollifier (d : ℕ) : HasCompactSupport (unitMollifier d) :=
  (unitHalfBump d).hasCompactSupport_normed

private lemma tsupport_unitMollifier_subset (d : ℕ) :
    tsupport (unitMollifier d) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [unitMollifier, (unitHalfBump d).tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (by norm_num [unitHalfBump])

private lemma integral_unitMollifier (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), unitMollifier d z ∂volume = 1 :=
  (unitHalfBump d).integral_normed

private lemma lp_two_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ a : α, (f : α → ℝ) a ^ 2 ∂μ := by
  have hf : MemLp (f : α → ℝ) 2 μ := Lp.memLp f
  have hint : Integrable (fun a : α ↦ ‖(f : α → ℝ) a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp hf
  have h_eq : ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal (∫ a : α, ‖(f : α → ℝ) a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have h2 : eLpNorm (f : α → ℝ) 2 μ = ENNReal.ofReal ‖f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
    have hpow : (eLpNorm (f : α → ℝ) 2 μ) ^ (2 : ℝ) = ∫⁻ a : α, ‖(f : α → ℝ) a‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, ← h2, hpow]
    exact lintegral_congr fun a ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_eq
  exact hreal.trans (integral_congr_ae (.of_forall fun a ↦ by simp))

private lemma ball_cauchy_schwarz_shift {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : tsupport ψ ⊆ Metric.ball 0 1)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemLp u ∞ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y in Metric.ball x 1, |ψ (x - y)| * ‖u y - u x‖) ^ 2 ≤
      (∫ z, ψ z ^ 2) * localDeviation u x ^ 2 := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball x 1)
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using measure_ball_lt_top⟩
  have hψ_hc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((subset_tsupport ψ).trans (hψ_supp.trans Metric.ball_subset_closedBall))
  obtain ⟨Mψ, hMψ⟩ := hψ_hc.abs.exists_bound_of_continuous hψ_cont.abs
  have hf_mem : MemLp (fun y ↦ |ψ (x - y)|) 2 ν :=
    MemLp.of_bound
      ((hψ_cont.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable.restrict)
      Mψ (.of_forall fun y ↦ by simpa using hMψ (x - y))
  have hg_mem : MemLp (fun y ↦ ‖u y - u x‖) 2 ν :=
    (((hu.restrict (Metric.ball x 1)).sub (memLp_const (u x))).norm).mono_exponent (by norm_num)
  let F : Lp ℝ 2 ν := hf_mem.toLp (fun y ↦ |ψ (x - y)|)
  let G : Lp ℝ 2 ν := hg_mem.toLp (fun y ↦ ‖u y - u x‖)
  have hinner : ∫ y in Metric.ball x 1, |ψ (x - y)| * ‖u y - u x‖ = ⟪F, G⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with y hyF hyG
    rw [RCLike.inner_apply, conj_trivial, hyF, hyG, mul_comm]
  have hF_sq : ‖F‖ ^ 2 = ∫ z, ψ z ^ 2 := by
    rw [lp_two_norm_sq_eq_integral]
    have h1 : ∫ y, (F : _ → ℝ) y ^ 2 ∂ν = ∫ y in Metric.ball x 1, ψ (x - y) ^ 2 :=
      integral_congr_ae (hf_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy, sq_abs])
    rw [h1]
    have h2 : ∫ y in Metric.ball x 1, ψ (x - y) ^ 2 = ∫ y, ψ (x - y) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : x - y ∉ tsupport ψ := fun hmem ↦ hy (by
        have hlt : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hψ_supp hmem
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_pow two_ne_zero]
    rw [h2, integral_sub_left_eq_self (fun z ↦ ψ z ^ 2) volume x]
  have hG_sq : ‖G‖ ^ 2 = localDeviation u x ^ 2 := by
    rw [lp_two_norm_sq_eq_integral, localDeviation_sq]
    exact integral_congr_ae (hg_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  have hcs : |⟪F, G⟫_ℝ| ≤ ‖F‖ * ‖G‖ := abs_real_inner_le_norm F G
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, ← hinner, hF_sq, hG_sq] at hsq
  exact hsq

private def smulFlipCLM : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip

@[simp]
private lemma smulFlipCLM_apply (z : ℂ) (r : ℝ) : smulFlipCLM z r = r • z := rfl

private lemma mollify_properties {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemLp u ∞ volume) :
    let φ := unitMollifier d
    let u_tilde := u ⋆[smulFlipCLM, volume] φ
    IsBoundedSmooth u_tilde ∧
      (∀ x, ‖u x - u_tilde x‖ ^ 2 ≤ (∫ z, φ z ^ 2) * localDeviation u x ^ 2) ∧
      (∀ x, euclidGradNormSq u_tilde x ≤
        (∫ z, euclidGradNormSq φ z) * localDeviation u x ^ 2) := by
  intro φ u_tilde
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_unitMollifier d
  have hφ_hc : HasCompactSupport φ := hasCompactSupport_unitMollifier d
  have hφ_sub : tsupport φ ⊆ Metric.ball 0 1 := tsupport_unitMollifier_subset d
  have hu_loc : LocallyIntegrable u volume := hu.locallyIntegrable le_top
  set M : ℝ := (eLpNorm u ∞ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hu_ae : ∀ᵐ y ∂volume, ‖u y‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with y hy
    have htop : eLpNorm u ∞ volume ≠ ⊤ := hu.eLpNorm_lt_top.ne
    have hy' : ‖u y‖ₑ ≤ eLpNorm u ∞ volume := by
      rwa [eLpNorm_exponent_top hu.aestronglyMeasurable]
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp
      ((ofReal_norm (u y)).trans_le (hy'.trans_eq (ENNReal.ofReal_toReal htop).symm))
  have hbs : IsBoundedSmooth u_tilde := by
    rw [isBoundedSmooth_iff]
    refine ⟨hφ_hc.contDiff_convolution_right smulFlipCLM hu_loc hφ_cd, fun n ↦ ?_⟩
    let Ln := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ ℂ).comp smulFlipCLM
    have hiter := hφ_hc.iteratedFDeriv_convolution_right (n := n) smulFlipCLM hu_loc hφ_cd
      (by simp)
    have hDφ_cont : Continuous (iteratedFDeriv ℝ n φ) := hφ_cd.continuous_iteratedFDeriv (by simp)
    have hDφ_int : Integrable (fun z ↦ ‖iteratedFDeriv ℝ n φ z‖) volume :=
      hDφ_cont.norm.integrable_of_hasCompactSupport (hφ_hc.iteratedFDeriv n).norm
    refine ⟨‖Ln‖ * M * ∫ z, ‖iteratedFDeriv ℝ n φ z‖, fun x ↦ ?_⟩
    rw [hiter]
    change ‖∫ y, Ln (u y) (iteratedFDeriv ℝ n φ (x - y))‖ ≤ _
    refine (norm_integral_le_of_norm_le
      ((hDφ_int.comp_sub_left x).const_mul (‖Ln‖ * M)) ?_).trans_eq ?_
    · filter_upwards [hu_ae] with y hy
      calc ‖Ln (u y) (iteratedFDeriv ℝ n φ (x - y))‖
          ≤ ‖Ln‖ * ‖u y‖ * ‖iteratedFDeriv ℝ n φ (x - y)‖ := Ln.le_opNorm₂ _ _
        _ ≤ ‖Ln‖ * M * ‖iteratedFDeriv ℝ n φ (x - y)‖ := by gcongr
    · rw [integral_const_mul,
        integral_sub_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ n φ z‖) volume x]
  refine ⟨hbs, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hφ_shift_int : Integrable (fun y ↦ φ (x - y)) volume :=
      (unitHalfBump d).integrable_normed.comp_sub_left x
    have huφ_int : Integrable (fun y ↦ φ (x - y) • u y) volume := by
      simpa [smulFlipCLM] using
        (hφ_hc.convolutionExists_right smulFlipCLM hu_loc hφ_cd.continuous x).integrable
    have hconst_int : Integrable (fun y ↦ φ (x - y) • u x) volume := hφ_shift_int.smul_const (u x)
    have h1 : ∫ y, φ (x - y) • u x = u x := by
      rw [integral_smul_const, integral_sub_left_eq_self φ volume x, integral_unitMollifier d,
        one_smul]
    have hdiff_eq : u x - u_tilde x = ∫ y, φ (x - y) • (u x - u y) := by
      change u x - ∫ y, φ (x - y) • u y = _
      conv_lhs => rw [← h1]
      rw [← integral_sub hconst_int huφ_int]
      exact integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
    have hsupp_zero : ∫ y, φ (x - y) • (u x - u y) =
        ∫ y in Metric.ball x 1, φ (x - y) • (u x - u y) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      have hnot : x - y ∉ tsupport φ := fun hmem ↦ hy (by
        have hlt : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφ_sub hmem
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    have hnorm_le : ‖u x - u_tilde x‖ ≤ ∫ y in Metric.ball x 1, |φ (x - y)| * ‖u y - u x‖ := by
      rw [hdiff_eq, hsupp_zero]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (ball_cauchy_schwarz_shift hφ_cd.continuous hφ_sub hu x)
  · have hcoord : ∀ i : Fin d, ‖fderiv ℝ u_tilde x (EuclideanSpace.single i 1)‖ ^ 2 ≤
        (∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ ^ 2) * localDeviation u x ^ 2 := by
      intro i
      let ei := EuclideanSpace.single i (1 : ℝ)
      let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ φ z ei
      have hψ_cont : Continuous ψ := (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ_hc : HasCompactSupport ψ := hφ_hc.fderiv_apply (𝕜 := ℝ) ei
      have hψ_sub : tsupport ψ ⊆ Metric.ball 0 1 :=
        (tsupport_fderiv_apply_subset ℝ ei).trans hφ_sub
      have hψ_int0 : ∫ y, ψ (x - y) = 0 := by
        rw [integral_sub_left_eq_self ψ volume x]
        exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
          (hφ_cd.of_le (by simp)) hφ_hc ei
      have hψ_int : Integrable (fun y ↦ ψ (x - y)) volume :=
        (hψ_cont.integrable_of_hasCompactSupport hψ_hc).comp_sub_left x
      have huψ_int : Integrable (fun y ↦ ψ (x - y) • u y) volume := by
        simpa [smulFlipCLM] using
          (hψ_hc.convolutionExists_right smulFlipCLM hu_loc hψ_cont x).integrable
      have hfd_eq : fderiv ℝ u_tilde x ei = ∫ y, ψ (x - y) • (u y - u x) := by
        have hconv := hφ_hc.fderiv_convolution_right_apply smulFlipCLM hu_loc
          (hφ_cd.of_le (by simp)) x ei
        have h0 : ∫ y, ψ (x - y) • u x = 0 := by
          rw [integral_smul_const, hψ_int0, zero_smul]
        change fderiv ℝ (u ⋆[smulFlipCLM, volume] φ) x ei = _
        rw [hconv]
        change (∫ y, ψ (x - y) • u y) = _
        rw [← sub_zero (∫ y, ψ (x - y) • u y), ← h0, ← integral_sub huψ_int (hψ_int.smul_const _)]
        exact integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
      have hsupp_zero : ∫ y, ψ (x - y) • (u y - u x) =
          ∫ y in Metric.ball x 1, ψ (x - y) • (u y - u x) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
        have hnot : x - y ∉ tsupport ψ := fun hmem ↦ hy (by
          have hlt : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hψ_sub hmem
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      have hnorm_le :
          ‖fderiv ℝ u_tilde x ei‖ ≤ ∫ y in Metric.ball x 1, |ψ (x - y)| * ‖u y - u x‖ := by
        rw [hfd_eq, hsupp_zero]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
      have hcs := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (ball_cauchy_schwarz_shift hψ_cont hψ_sub hu x)
      simpa only [ψ, Real.norm_eq_abs, sq_abs] using hcs
    have hsum_int : ∑ i : Fin d, (∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ ^ 2) =
        ∫ z, euclidGradNormSq φ z := by
      simp_rw [euclidGradNormSq_def]
      rw [integral_finsetSum]
      intro i _
      exact (((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
        |>.integrable_of_hasCompactSupport
          (((hφ_hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).norm).comp_left
            (zero_pow two_ne_zero))
    calc euclidGradNormSq u_tilde x
        = ∑ i : Fin d, ‖fderiv ℝ u_tilde x (EuclideanSpace.single i 1)‖ ^ 2 :=
            euclidGradNormSq_apply u_tilde x
      _ ≤ ∑ i : Fin d,
            (∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ ^ 2) * localDeviation u x ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin d, ∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ ^ 2) *
            localDeviation u x ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (∫ z, euclidGradNormSq φ z) * localDeviation u x ^ 2 := by rw [hsum_int]

/-- Dimension-dependent comparison between `SupportsWeightedPoincare` and
`SupportsModifiedPoincare`: for every `d : ℕ`, there exists `c > 0` such that whenever `v` is
measurable, `0 ≤ v`, `v ≤ w`, and `SupportsWeightedPoincare v w C`, one has
`SupportsModifiedPoincare v w (c * (1 + C))`. -/
theorem exists_supportsModifiedPoincare_of_supportsWeightedPoincare (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ},
      Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v x ≤ w x) →
      SupportsWeightedPoincare v w C →
      SupportsModifiedPoincare v w (c * (1 + C)) := by
  let φ := unitMollifier d
  let K₁ : ℝ := ∫ z, φ z ^ 2
  let K₂ : ℝ := ∫ z, euclidGradNormSq φ z
  let c : ℝ := 2 * (K₁ + K₂ + 1)
  have hK₁_nn : 0 ≤ K₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hK₂_nn : 0 ≤ K₂ := integral_nonneg fun z ↦ euclidGradNormSq_nonneg φ z
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {v w C} hv_meas hv_nn hv_le hC ↦ ?_⟩
  have hC0 : 0 ≤ C := (supportsWeightedPoincare_iff.mp hC).1
  refine ⟨by positivity, fun u hu ↦ ?_⟩
  obtain ⟨hbs, hdiff, hgrad⟩ := mollify_properties hu
  set u_tilde := u ⋆[smulFlipCLM, volume] φ
  have hsplit : ∀ z₀ : ℂ,
      (∫⁻ x, ENNReal.ofReal (‖u x - z₀‖ ^ 2 * v x) ∂volume) ≤
        ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (‖u x - u_tilde x‖ ^ 2 * w x) ∂volume) +
          ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (‖u_tilde x - z₀‖ ^ 2 * v x) ∂volume) := by
    intro z₀
    have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (2 * ‖u_tilde x - z₀‖ ^ 2 * v x)) :=
      ((continuous_const.mul (((hbs.contDiff.continuous.sub continuous_const).norm).pow 2)
        |>.measurable).mul hv_meas).ennreal_ofReal
    have hpt : ∀ x, ENNReal.ofReal (‖u x - z₀‖ ^ 2 * v x) ≤
        ENNReal.ofReal (2 * ‖u x - u_tilde x‖ ^ 2 * w x) +
          ENNReal.ofReal (2 * ‖u_tilde x - z₀‖ ^ 2 * v x) := fun x ↦ by
      have htri : ‖u x - z₀‖ ≤ ‖u x - u_tilde x‖ + ‖u_tilde x - z₀‖ := by
        simpa using norm_add_le (u x - u_tilde x) (u_tilde x - z₀)
      have hsq : ‖u x - z₀‖ ^ 2 ≤ 2 * ‖u x - u_tilde x‖ ^ 2 + 2 * ‖u_tilde x - z₀‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u x - u_tilde x‖ - ‖u_tilde x - z₀‖)]
      have hwx : 0 ≤ w x := (hv_nn x).trans (hv_le x)
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hwx)
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hv_nn x))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖u x - z₀‖ ^ 2 * v x
          ≤ (2 * ‖u x - u_tilde x‖ ^ 2 + 2 * ‖u_tilde x - z₀‖ ^ 2) * v x :=
            mul_le_mul_of_nonneg_right hsq (hv_nn x)
        _ = 2 * ‖u x - u_tilde x‖ ^ 2 * v x + 2 * ‖u_tilde x - z₀‖ ^ 2 * v x := add_mul _ _ _
        _ ≤ 2 * ‖u x - u_tilde x‖ ^ 2 * w x + 2 * ‖u_tilde x - z₀‖ ^ 2 * v x := by
            gcongr; exact hv_le x
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ hg_meas]
    have h2a : ∫⁻ x, ENNReal.ofReal (2 * ‖u x - u_tilde x‖ ^ 2 * w x) ∂volume =
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (‖u x - u_tilde x‖ ^ 2 * w x) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ by rw [mul_assoc, ENNReal.ofReal_mul zero_le_two]
    have h2b : ∫⁻ x, ENNReal.ofReal (2 * ‖u_tilde x - z₀‖ ^ 2 * v x) ∂volume =
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (‖u_tilde x - z₀‖ ^ 2 * v x) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ by rw [mul_assoc, ENNReal.ofReal_mul zero_le_two]
    rw [h2a, h2b]
  have hiInf : (⨅ z₀ : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - z₀‖ ^ 2 * v x) ∂volume) ≤
      ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (‖u x - u_tilde x‖ ^ 2 * w x) ∂volume) +
        ENNReal.ofReal 2 *
          (⨅ z₀ : ℂ, ∫⁻ x, ENNReal.ofReal (‖u_tilde x - z₀‖ ^ 2 * v x) ∂volume) := by
    rw [ENNReal.mul_iInf (by simp), ENNReal.add_iInf]
    exact le_iInf fun z₀ ↦ (iInf_le _ z₀).trans (hsplit z₀)
  have hterm1 : (∫⁻ x, ENNReal.ofReal (‖u x - u_tilde x‖ ^ 2 * w x) ∂volume) ≤
      ENNReal.ofReal K₁ * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hwx : 0 ≤ w x := (hv_nn x).trans (hv_le x)
    rw [← ENNReal.ofReal_mul hK₁_nn]
    exact ENNReal.ofReal_le_ofReal (by
      calc ‖u x - u_tilde x‖ ^ 2 * w x
          ≤ (K₁ * localDeviation u x ^ 2) * w x := mul_le_mul_of_nonneg_right (hdiff x) hwx
        _ = K₁ * (localDeviation u x ^ 2 * w x) := by ring)
  have hterm2 : (∫⁻ x, ENNReal.ofReal (euclidGradNormSq u_tilde x * w x) ∂volume) ≤
      ENNReal.ofReal K₂ * ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hwx : 0 ≤ w x := (hv_nn x).trans (hv_le x)
    rw [← ENNReal.ofReal_mul hK₂_nn]
    exact ENNReal.ofReal_le_ofReal (by
      calc euclidGradNormSq u_tilde x * w x
          ≤ (K₂ * localDeviation u x ^ 2) * w x := mul_le_mul_of_nonneg_right (hgrad x) hwx
        _ = K₂ * (localDeviation u x ^ 2 * w x) := by ring)
  set I := ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume
  have hconst_le : ENNReal.ofReal 2 * ENNReal.ofReal K₁ +
      ENNReal.ofReal 2 * (ENNReal.ofReal C * ENNReal.ofReal K₂) ≤
      ENNReal.ofReal (c * (1 + C)) := by
    rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [c]
    nlinarith
  calc (⨅ z₀ : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - z₀‖ ^ 2 * v x) ∂volume)
      ≤ ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (‖u x - u_tilde x‖ ^ 2 * w x) ∂volume) +
          ENNReal.ofReal 2 *
            (⨅ z₀ : ℂ, ∫⁻ x, ENNReal.ofReal (‖u_tilde x - z₀‖ ^ 2 * v x) ∂volume) := hiInf
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal K₁ * I) +
          ENNReal.ofReal 2 * (ENNReal.ofReal C * (ENNReal.ofReal K₂ * I)) := by
        gcongr
        exact ((supportsWeightedPoincare_iff.mp hC).2 u_tilde hbs).trans (by gcongr)
    _ = (ENNReal.ofReal 2 * ENNReal.ofReal K₁ +
          ENNReal.ofReal 2 * (ENNReal.ofReal C * ENNReal.ofReal K₂)) * I := by ring
    _ ≤ ENNReal.ofReal (c * (1 + C)) * I := by gcongr

/-- Optimal-constant form of the derivative-free modified Poincaré comparison: for every `d : ℕ`,
there exists `c > 0` such that `C_P*(v, w) ≤ c * (1 + C_P(v, w))` for all measurable `0 ≤ v ≤ w`.
-/
theorem exists_modifiedPoincareConstant_le (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v w : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v x ≤ w x) →
      modifiedPoincareConstant v w ≤
        ENNReal.ofReal c * (1 + weightedPoincareConstant v w) := by
  obtain ⟨c, hc, hsup⟩ := exists_supportsModifiedPoincare_of_supportsWeightedPoincare d
  refine ⟨c, hc, fun {v w} hv_meas hv_nn hv_le ↦ ?_⟩
  rcases eq_or_ne (weightedPoincareConstant v w) ⊤ with htop | hfin
  · rw [htop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  · refine le_of_forall_gt fun r hr ↦ ?_
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hlt_div : 1 + weightedPoincareConstant v w < r / ENNReal.ofReal c :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rwa [mul_comm])
    have h1_lt : (1 : ℝ≥0∞) < r / ENNReal.ofReal c := lt_of_le_of_lt le_self_add hlt_div
    have hsub_lt : weightedPoincareConstant v w < r / ENNReal.ofReal c - 1 := by
      by_contra hge
      have hle_sum : r / ENNReal.ofReal c ≤ 1 + weightedPoincareConstant v w := calc
        r / ENNReal.ofReal c
          = 1 + (r / ENNReal.ofReal c - 1) := (add_tsub_cancel_of_le h1_lt.le).symm
        _ ≤ 1 + weightedPoincareConstant v w := add_le_add_right (not_lt.mp hge) 1
      exact hlt_div.not_ge hle_sum
    obtain ⟨C, hC, hC_lt⟩ := weightedPoincareConstant_lt_iff.mp hsub_lt
    have hmod := hsup hv_meas hv_nn hv_le hC
    refine hmod.modifiedPoincareConstant_le.trans_lt ?_
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_add zero_le_one C.coe_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    have hadd_lt : (1 : ℝ≥0∞) + (C : ℝ≥0∞) < r / ENNReal.ofReal c := by
      calc (1 : ℝ≥0∞) + (C : ℝ≥0∞)
          < 1 + (r / ENNReal.ofReal c - 1) := ENNReal.add_lt_add_left ENNReal.one_ne_top hC_lt
        _ = r / ENNReal.ofReal c := add_tsub_cancel_of_le h1_lt.le
    calc ENNReal.ofReal c * (1 + (C : ℝ≥0∞))
        = (1 + (C : ℝ≥0∞)) * ENNReal.ofReal c := mul_comm _ _
      _ < (r / ENNReal.ofReal c) * ENNReal.ofReal c :=
          ENNReal.mul_lt_mul_left hc_ne0 ENNReal.ofReal_ne_top hadd_lt
      _ = ENNReal.ofReal c * (r / ENNReal.ofReal c) := mul_comm _ _
      _ ≤ r := ENNReal.mul_div_le

/-- Direct test-function bound for the derivative-free modified Poincaré inequality when
`weightedPoincareConstant v w ≠ ⊤` and the weighted squared local deviation integral is finite. -/
theorem exists_modifiedPoincare_bound_of_weightedPoincare (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v w : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v x ≤ w x) →
      weightedPoincareConstant v w ≠ ⊤ →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℂ}, MemLp u ∞ volume →
        (∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume) ≠ ⊤ →
        (⨅ z₀ : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - z₀‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal c * (1 + weightedPoincareConstant v w) *
            ∫⁻ x, ENNReal.ofReal (localDeviation u x ^ 2 * w x) ∂volume := by
  obtain ⟨c, hc, hle⟩ := exists_modifiedPoincareConstant_le d
  refine ⟨c, hc, fun {v w} hv_meas hv_nn hv_le hCP {u} hu hfin ↦ ?_⟩
  have hmod_le := hle hv_meas hv_nn hv_le
  have hmod_fin : modifiedPoincareConstant v w ≠ ⊤ :=
    ne_of_lt (hmod_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCP.lt_top⟩)))
  exact (modifiedPoincareConstant_apply_le hmod_fin hu hfin).trans (by gcongr)

end MollificationComparison

/-! ### 4. Cauchy Weighted Poincaré Bridge -/

section CauchyBridge

/-- For `(d : ℝ) + 1 ≤ β`, the Cauchy weight pair `(w_β / (1 + ‖·‖^2), w_β)` supports an
asymmetric weighted Poincaré inequality with constant `1 / (2 * β)`. -/
theorem supportsWeightedPoincare_cauchy {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β) :
    SupportsWeightedPoincare
      (fun x : EuclideanSpace ℝ (Fin d) ↦ cauchyWeight d β x / (1 + ‖x‖ ^ 2))
      (cauchyWeight d β) (1 / (2 * β)) := by
  have hβ_pos : 0 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hv_meas : Measurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ cauchyWeight d β x / (1 + ‖x‖ ^ 2)) :=
    ((continuous_cauchyWeight d β).div (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne').measurable
  rw [supportsWeightedPoincare_iff_real hv_meas]
  refine ⟨by positivity, fun u hu ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hu.bounded
  have hres := bobkovLedoux_cauchy_poincare_lintegral hβ hu.contDiff
    ⟨M₀, fun x ↦ by simpa only [Real.norm_eq_abs] using hM₀ x⟩
    hu.bounded_fderiv (hu.bounded_iteratedFDeriv 2)
  have hlhs : (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal
      (‖u x - c‖ ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) ∂volume) =
      ⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal ((u x - c) ^ 2) *
        ENNReal.ofReal (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ∂volume := by
    refine iInf_congr fun c ↦ lintegral_congr fun x ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
  have hrhs : (∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * cauchyWeight d β x) ∂volume) =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) * ENNReal.ofReal (cauchyWeight d β x) ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [euclidGradNormSq_real_eq_norm_fderiv_sq, ENNReal.ofReal_mul (sq_nonneg _)]
  rwa [hlhs, hrhs]

/-- Optimal weighted Poincaré constant bound `C_P(w_β / (1 + ‖·‖^2), w_β) ≤ 1 / (2 * β)` for
`(d : ℝ) + 1 ≤ β`. -/
theorem weightedPoincareConstant_cauchy_le {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β) :
    weightedPoincareConstant
      (fun x : EuclideanSpace ℝ (Fin d) ↦ cauchyWeight d β x / (1 + ‖x‖ ^ 2))
      (cauchyWeight d β) ≤ ENNReal.ofReal (1 / (2 * β)) :=
  (supportsWeightedPoincare_cauchy hβ).weightedPoincareConstant_le

/-- Probability-normalized Cauchy weighted Poincaré constant bound: for `(d : ℝ) + 1 ≤ β` and
`w = Z⁻¹ • cauchyWeight d β` (`Z = ∫ x, cauchyWeight d β x`),
`C_P(w / (1 + ‖·‖^2), w) ≤ 1 / (2 * β)`. -/
theorem weightedPoincareConstant_normalizedCauchy_le {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β) :
    let Z : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), cauchyWeight d β x
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Z⁻¹ * cauchyWeight d β x
    weightedPoincareConstant (fun x ↦ w x / (1 + ‖x‖ ^ 2)) w ≤ ENNReal.ofReal (1 / (2 * β)) := by
  intro Z w
  have hd_half : (d : ℝ) / 2 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hZ_pos : 0 < Z := integral_cauchyWeight_pos hd_half
  have hmul : (fun x : EuclideanSpace ℝ (Fin d) ↦ w x / (1 + ‖x‖ ^ 2)) =
      fun x ↦ Z⁻¹ * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) := by
    ext x; dsimp only [w]; ring
  rw [hmul, weightedPoincareConstant_const_mul (inv_pos.mpr hZ_pos)]
  exact weightedPoincareConstant_cauchy_le hβ

end CauchyBridge

end PaperLib.MeasureTheory
