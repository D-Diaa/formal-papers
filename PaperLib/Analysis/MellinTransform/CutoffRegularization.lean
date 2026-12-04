module

public import PaperLib.Analysis.MellinTransform.ZetaRegularization

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Holomorphic Dependence, Cutoff Limits, and Witnesses for Mellin Zeta Regularization

This module continues `PaperLib.Analysis.MellinTransform.ZetaRegularization` with:

1. **Holomorphic parameter dependence**:
   differentiability and complex analyticity of `z ↦ mellinRegularizedIntegral (f z) ...` on open
   subsets of `ℂ` under local dominated derivative bounds on `(0, 1]` and `(1, ∞)`.
2. **Two-step cutoff regularization (`A → +∞`, then `a → 0⁺`)**:
   iterated upper and lower cutoff limits recovering
   `mellinRegularizedIntegral f c_neg1 c_0 c_top - Real.eulerMascheroniConstant • (c_0 - c_top)`.
3. **Concrete witnesses and sharpness**:
   explicit evaluations on `u ↦ (Real.exp (-u) : ℂ)` (recovering the classical Euler--Mascheroni
   integral identity) and `u ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)` (giving nonzero regularized
   integral `-1`), plus a sharpness witness showing failure of integrability when `c_0` is not
   subtracted.

## Main declarations

- **Holomorphic parameter dependence**:
  `MeasureTheory.hasDerivAt_mellinRegularizedIntegral`,
  `MeasureTheory.differentiableOn_mellinRegularizedIntegral`,
  `MeasureTheory.analyticOnNhd_mellinRegularizedIntegral`.
- **Two-step cutoff limits**:
  `MeasureTheory.tendsto_cutoff_atTop_of_c_top_zero`,
  `MeasureTheory.tendsto_cutoff_atTop`,
  `MeasureTheory.tendsto_cutoff_nhdsGT_zero`,
  `MeasureTheory.tendsto_cutoff_nhdsGT_zero_of_c_top_zero`.
- **Concrete witnesses and sharpness**:
  `MeasureTheory.mellinGammaZeta_exp_neg`,
  `MeasureTheory.mellinRegularizedIntegral_exp_neg`,
  `MeasureTheory.integral_exp_neg_sub_one_add_exp_neg_eq_neg_eulerMascheroni`,
  `MeasureTheory.mellinGammaZeta_inv_add_one_mul_exp_neg`,
  `MeasureTheory.mellinRegularizedIntegral_inv_add_one_mul_exp_neg`,
  `MeasureTheory.mellinRegularizedIntegral_inv_add_one_mul_exp_neg_ne_zero`,
  `MeasureTheory.not_integrableOn_inv_smul_exp_neg_Ioc`.
-/

@[expose] public section

open Filter Asymptotics Set Real Complex
open scoped Topology

namespace MeasureTheory

/-! ### Holomorphic parameter dependence -/

section HolomorphicDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise complex derivative of `z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z)
(c_top z)` at `z₀` under local dominated derivative bounds on `(0, 1]` and `(1, ∞)`. -/
theorem hasDerivAt_mellinRegularizedIntegral {z₀ : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z₀)
    {f f' : ℂ → ℝ → E} {c_neg1 c_neg1' c_0 c_0' c_top c_top' : ℂ → E}
    (hc_neg1 : ∀ z ∈ s, HasDerivAt c_neg1 (c_neg1' z) z)
    (hc_0 : ∀ z ∈ s, HasDerivAt c_0 (c_0' z) z)
    (hc_top : ∀ z ∈ s, HasDerivAt c_top (c_top' z) z)
    (hf0_int : ∀ z ∈ s, IntegrableOn
      (fun u : ℝ ↦ u⁻¹ • (f z u - u⁻¹ • c_neg1 z - c_0 z)) (Ioc 0 1))
    (hftop_int : ∀ z ∈ s, IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f z u - c_top z)) (Ioi 1))
    (hf_deriv : ∀ u ∈ Ioi (0 : ℝ), ∀ z ∈ s, HasDerivAt (fun w ↦ f w u) (f' z u) z)
    {B₀ B_top : ℝ → ℝ} (hB₀ : IntegrableOn B₀ (Ioc 0 1)) (hB_top : IntegrableOn B_top (Ioi 1))
    (hf'0_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - u⁻¹ • c_neg1' z₀ - c_0' z₀))
      (volume.restrict (Ioc 0 1)))
    (hf'top_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - c_top' z₀)) (volume.restrict (Ioi 1)))
    (hbound0 : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ s,
      ‖u⁻¹ • (f' z u - u⁻¹ • c_neg1' z - c_0' z)‖ ≤ B₀ u)
    (hbound_top : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ s,
      ‖u⁻¹ • (f' z u - c_top' z)‖ ≤ B_top u) :
    HasDerivAt (fun z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z) (c_top z))
      (mellinRegularizedIntegral (f' z₀) (c_neg1' z₀) (c_0' z₀) (c_top' z₀)) z₀ := by
  have hz₀ : z₀ ∈ s := mem_of_mem_nhds hs
  have hI0 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun z (u : ℝ) ↦ u⁻¹ • (f z u - u⁻¹ • c_neg1 z - c_0 z))
    (F' := fun z (u : ℝ) ↦ u⁻¹ • (f' z u - u⁻¹ • c_neg1' z - c_0' z))
    (Filter.Eventually.mono hs fun z hz ↦ (hf0_int z hz).aestronglyMeasurable)
    (hf0_int z₀ hz₀) hf'0_meas hbound0 hB₀
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu z hz ↦
      (((hf_deriv u hu.1 z hz).sub ((hc_neg1 z hz).const_smul u⁻¹)).sub
        (hc_0 z hz)).const_smul u⁻¹)
  have hItop := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun z (u : ℝ) ↦ u⁻¹ • (f z u - c_top z))
    (F' := fun z (u : ℝ) ↦ u⁻¹ • (f' z u - c_top' z))
    (Filter.Eventually.mono hs fun z hz ↦ (hftop_int z hz).aestronglyMeasurable)
    (hftop_int z₀ hz₀) hf'top_meas hbound_top hB_top
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu z hz ↦
      ((hf_deriv u (zero_lt_one.trans hu) z hz).sub (hc_top z hz)).const_smul u⁻¹)
  have htot := ((hI0.2.add hItop.2).sub (hc_neg1 z₀ hz₀)).add
    (((hc_0 z₀ hz₀).sub (hc_top z₀ hz₀)).const_smul Real.eulerMascheroniConstant)
  simp_rw [mellinRegularizedIntegral_def]
  exact htot

/-- Complex differentiability of `z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z) (c_top z)`
on an open set `U ⊆ ℂ` under local dominated derivative bounds. -/
theorem differentiableOn_mellinRegularizedIntegral {U : Set ℂ} (hU : IsOpen U)
    {f f' : ℂ → ℝ → E} {c_neg1 c_0 c_top : ℂ → E}
    (hc_neg1 : DifferentiableOn ℂ c_neg1 U) (hc_0 : DifferentiableOn ℂ c_0 U)
    (hc_top : DifferentiableOn ℂ c_top U)
    (hf0_int : ∀ z ∈ U, IntegrableOn
      (fun u : ℝ ↦ u⁻¹ • (f z u - u⁻¹ • c_neg1 z - c_0 z)) (Ioc 0 1))
    (hftop_int : ∀ z ∈ U, IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f z u - c_top z)) (Ioi 1))
    (hf_deriv : ∀ u ∈ Ioi (0 : ℝ), ∀ z ∈ U, HasDerivAt (fun w ↦ f w u) (f' z u) z)
    (hbound0 : ∀ z₀ ∈ U, ∃ s ∈ 𝓝 z₀, ∃ B₀ : ℝ → ℝ, IntegrableOn B₀ (Ioc 0 1) ∧
      AEStronglyMeasurable
        (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - u⁻¹ • deriv c_neg1 z₀ - deriv c_0 z₀))
        (volume.restrict (Ioc 0 1)) ∧
      ∀ᵐ (u : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ s,
        ‖u⁻¹ • (f' z u - u⁻¹ • deriv c_neg1 z - deriv c_0 z)‖ ≤ B₀ u)
    (hbound_top : ∀ z₀ ∈ U, ∃ s ∈ 𝓝 z₀, ∃ B_top : ℝ → ℝ, IntegrableOn B_top (Ioi 1) ∧
      AEStronglyMeasurable
        (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - deriv c_top z₀)) (volume.restrict (Ioi 1)) ∧
      ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ s,
        ‖u⁻¹ • (f' z u - deriv c_top z)‖ ≤ B_top u) :
    DifferentiableOn ℂ
      (fun z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z) (c_top z)) U := by
  intro z₀ hz₀
  obtain ⟨s₀, hs₀, B₀, hB₀, hmeas₀, hb₀⟩ := hbound0 z₀ hz₀
  obtain ⟨s₁, hs₁, B_top, hB_top, hmeas_top, hb_top⟩ := hbound_top z₀ hz₀
  have hs : (s₀ ∩ s₁) ∩ U ∈ 𝓝 z₀ := Filter.inter_mem (Filter.inter_mem hs₀ hs₁) (hU.mem_nhds hz₀)
  exact (hasDerivAt_mellinRegularizedIntegral hs
    (fun z hz ↦ (hc_neg1.differentiableAt (hU.mem_nhds hz.2)).hasDerivAt)
    (fun z hz ↦ (hc_0.differentiableAt (hU.mem_nhds hz.2)).hasDerivAt)
    (fun z hz ↦ (hc_top.differentiableAt (hU.mem_nhds hz.2)).hasDerivAt)
    (fun z hz ↦ hf0_int z hz.2) (fun z hz ↦ hftop_int z hz.2)
    (fun u hu z hz ↦ hf_deriv u hu z hz.2) hB₀ hB_top hmeas₀ hmeas_top
    (hb₀.mono fun u hu z hz ↦ hu z hz.1.1)
    (hb_top.mono fun u hu z hz ↦ hu z hz.1.2)).differentiableAt.differentiableWithinAt

/-- Complex analyticity of `z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z) (c_top z)` on an
open set `U ⊆ ℂ` for a Banach space `E`. -/
theorem analyticOnNhd_mellinRegularizedIntegral [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    {f f' : ℂ → ℝ → E} {c_neg1 c_0 c_top : ℂ → E}
    (hc_neg1 : DifferentiableOn ℂ c_neg1 U) (hc_0 : DifferentiableOn ℂ c_0 U)
    (hc_top : DifferentiableOn ℂ c_top U)
    (hf0_int : ∀ z ∈ U, IntegrableOn
      (fun u : ℝ ↦ u⁻¹ • (f z u - u⁻¹ • c_neg1 z - c_0 z)) (Ioc 0 1))
    (hftop_int : ∀ z ∈ U, IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f z u - c_top z)) (Ioi 1))
    (hf_deriv : ∀ u ∈ Ioi (0 : ℝ), ∀ z ∈ U, HasDerivAt (fun w ↦ f w u) (f' z u) z)
    (hbound0 : ∀ z₀ ∈ U, ∃ s ∈ 𝓝 z₀, ∃ B₀ : ℝ → ℝ, IntegrableOn B₀ (Ioc 0 1) ∧
      AEStronglyMeasurable
        (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - u⁻¹ • deriv c_neg1 z₀ - deriv c_0 z₀))
        (volume.restrict (Ioc 0 1)) ∧
      ∀ᵐ (u : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ s,
        ‖u⁻¹ • (f' z u - u⁻¹ • deriv c_neg1 z - deriv c_0 z)‖ ≤ B₀ u)
    (hbound_top : ∀ z₀ ∈ U, ∃ s ∈ 𝓝 z₀, ∃ B_top : ℝ → ℝ, IntegrableOn B_top (Ioi 1) ∧
      AEStronglyMeasurable
        (fun u : ℝ ↦ u⁻¹ • (f' z₀ u - deriv c_top z₀)) (volume.restrict (Ioi 1)) ∧
      ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ s,
        ‖u⁻¹ • (f' z u - deriv c_top z)‖ ≤ B_top u) :
    AnalyticOnNhd ℂ (fun z ↦ mellinRegularizedIntegral (f z) (c_neg1 z) (c_0 z) (c_top z)) U :=
  (differentiableOn_mellinRegularizedIntegral hU hc_neg1 hc_0 hc_top hf0_int hftop_int hf_deriv
    hbound0 hbound_top).analyticOnNhd hU

end HolomorphicDependence

/-! ### Two-step cutoff regularization (`A → +∞`, then `a → 0⁺`) -/

section CutoffLimit

private lemma tendsto_setIntegral_Ioc_right_one_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} (hh : IntegrableOn h (Ioc 0 1)) :
    Tendsto (fun a : ℝ ↦ ∫ u : ℝ in Ioc a 1, h u) (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioc 0 1, h u)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have h_eq : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∫ u : ℝ in Ioc a 1, h u) = ∫ u : ℝ, (Ioc a 1).indicator h u ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_left ha.1.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖h u‖)
    (Eventually.of_forall fun _ ↦ hh.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ ?_) hh.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · by_cases hu : u ∈ Ioc a 1 <;> simp [hu]
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun u (hu : u ∈ Ioc 0 1) ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu.1] with a (ha : a ∈ Ioo 0 u)
    have hu_mem : u ∈ Ioc a 1 := ⟨ha.2, hu.2⟩
    exact (indicator_of_mem hu_mem h).symm

private lemma intervalIntegral_inv_sq_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : E) :
    (∫ u : ℝ in a..b, u⁻¹ • (u⁻¹ • v)) = (a⁻¹ - b⁻¹) • v := by
  have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • (u⁻¹ • v)) (fun u : ℝ ↦ (u ^ (-2 : ℝ)) • v) (uIcc a b) :=
    fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
      simp only [smul_smul, ← Real.rpow_neg_one, ← Real.rpow_add hu0]; norm_num
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha hb⟩)]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  ring

private lemma intervalIntegral_inv_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : E) :
    (∫ u : ℝ in a..b, u⁻¹ • v) = (Real.log b - Real.log a) • v := by
  rw [intervalIntegral.integral_smul_const, integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

/-- Step 1 of cutoff regularization (`A → +∞`, `c_top = 0`): for any `a : ℝ`,
`∫ u in Ioc a A, u⁻¹ • f u → ∫ u in Ioi a, u⁻¹ • f u`. -/
theorem tendsto_cutoff_atTop_of_c_top_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {a : ℝ} (hf : IntegrableOn (fun u : ℝ ↦ u⁻¹ • f u) (Ioi a)) :
    Tendsto (fun A : ℝ ↦ ∫ u : ℝ in Ioc a A, u⁻¹ • f u) atTop
      (𝓝 (∫ u : ℝ in Ioi a, u⁻¹ • f u)) := by
  refine (intervalIntegral_tendsto_integral_Ioi a hf tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop a] with A hA
  exact intervalIntegral.integral_of_le hA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Step 1 of cutoff regularization (`A → +∞`, general `c_top`): for fixed `a ≤ 1`,
`(∫ u in Ioc a A, u⁻¹ • f u) - Real.log A • c_top` tends to
`(∫ u in Ioc a 1, u⁻¹ • f u) + (∫ u in Ioi 1, u⁻¹ • (f u - c_top))`. -/
theorem tendsto_cutoff_atTop {f : ℝ → E} {c_top : E} {a : ℝ} (ha1 : a ≤ 1)
    (hf_a1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • f u) (Ioc a 1))
    (htop : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - c_top)) (Ioi 1)) :
    Tendsto (fun A : ℝ ↦ (∫ u : ℝ in Ioc a A, u⁻¹ • f u) - Real.log A • c_top) atTop
      (𝓝 ((∫ u : ℝ in Ioc a 1, u⁻¹ • f u) + ∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top))) := by
  have hlim := (tendsto_const_nhds (x := ∫ u : ℝ in Ioc a 1, u⁻¹ • f u) (f := atTop)).add
    (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) htop tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA1
  have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • c_top) (Ioc 1 A) :=
    ((continuousOn_inv₀.mono fun u (hu : u ∈ Icc 1 A) ↦ (zero_lt_one.trans_le hu.1).ne').smul
      continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htop_1A : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - c_top)) (Ioc 1 A) :=
    htop.mono_set Ioc_subset_Ioi_self
  have hf_1A : IntegrableOn (fun u : ℝ ↦ u⁻¹ • f u) (Ioc 1 A) :=
    (htop_1A.add hinv_int).congr_fun
      (fun u _ ↦ by simp only [Pi.add_apply, ← smul_add, sub_add_cancel]) measurableSet_Ioc
  have hsplit : (∫ u : ℝ in Ioc a A, u⁻¹ • f u) =
      (∫ u : ℝ in Ioc a 1, u⁻¹ • f u) + ∫ u : ℝ in Ioc 1 A, u⁻¹ • f u := by
    rw [← Ioc_union_Ioc_eq_Ioc ha1 hA1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf_a1 hf_1A]
  have hlog : (∫ u : ℝ in Ioc 1 A, u⁻¹ • c_top) = Real.log A • c_top := by
    rw [← intervalIntegral.integral_of_le hA1,
      intervalIntegral_inv_smul_aux zero_lt_one (zero_lt_one.trans_le hA1) c_top,
      Real.log_one, sub_zero]
  have hsub : (∫ u : ℝ in (1 : ℝ)..A, u⁻¹ • (f u - c_top)) =
      (∫ u : ℝ in Ioc 1 A, u⁻¹ • f u) - Real.log A • c_top := by
    rw [intervalIntegral.integral_of_le hA1, ← hlog, ← integral_sub hf_1A hinv_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ smul_sub _ _ _
  simp only [id_eq, hsub, hsplit, add_sub_assoc]

/-- Step 2 of cutoff regularization (`a → 0⁺`, general `c_top`): subtracting the singular terms
`a⁻¹ • c_neg1 - Real.log a • c_0` recovers
`mellinRegularizedIntegral f c_neg1 c_0 c_top - Real.eulerMascheroniConstant • (c_0 - c_top)`. -/
theorem tendsto_cutoff_nhdsGT_zero {f : ℝ → E} {c_neg1 c_0 c_top : E}
    (h0_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc 0 1)) :
    Tendsto (fun a : ℝ ↦ (∫ u : ℝ in Ioc a 1, u⁻¹ • f u) +
        (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) - a⁻¹ • c_neg1 + Real.log a • c_0)
      (𝓝[>] 0)
      (𝓝 (mellinRegularizedIntegral f c_neg1 c_0 c_top -
        Real.eulerMascheroniConstant • (c_0 - c_top))) := by
  have hlim : Tendsto (fun a : ℝ ↦
      (∫ u : ℝ in Ioc a 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
        (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) - c_neg1)
      (𝓝[>] 0)
      (𝓝 ((∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
        (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) - c_neg1)) :=
    ((tendsto_setIntegral_Ioc_right_one_aux h0_int).add tendsto_const_nhds).sub tendsto_const_nhds
  rw [show (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
      (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) - c_neg1 =
      mellinRegularizedIntegral f c_neg1 c_0 c_top -
        Real.eulerMascheroniConstant • (c_0 - c_top) by
    rw [mellinRegularizedIntegral_def]; abel] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  have hinv_c : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Icc a 1) :=
    continuousOn_inv₀.mono fun u hu ↦ (ha.1.trans_le hu.1).ne'
  have hinv2_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (u⁻¹ • c_neg1)) (Ioc a 1) :=
    (hinv_c.smul (hinv_c.smul continuousOn_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • c_0) (Ioc a 1) :=
    (hinv_c.smul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h0_a1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc a 1) :=
    h0_int.mono_set (Ioc_subset_Ioc_left ha.1.le)
  have hf_a1 : (∫ u : ℝ in Ioc a 1, u⁻¹ • f u) =
      (∫ u : ℝ in Ioc a 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
        (a⁻¹ - 1) • c_neg1 - Real.log a • c_0 := by
    have hsum : (fun u : ℝ ↦ u⁻¹ • f u) = fun u : ℝ ↦
        (u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0) + u⁻¹ • (u⁻¹ • c_neg1)) + u⁻¹ • c_0 := by
      ext u; rw [← smul_add, ← smul_add]; congr 1; abel
    have hadd12 : IntegrableOn
        (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0) + u⁻¹ • (u⁻¹ • c_neg1)) (Ioc a 1) :=
      h0_a1.add hinv2_int
    have hI2 : (∫ u : ℝ in Ioc a 1, u⁻¹ • (u⁻¹ • c_neg1)) = (a⁻¹ - 1) • c_neg1 := by
      rw [← intervalIntegral.integral_of_le ha.2.le,
        intervalIntegral_inv_sq_smul_aux ha.1 zero_lt_one _, inv_one]
    have hI1 : (∫ u : ℝ in Ioc a 1, u⁻¹ • c_0) = -(Real.log a • c_0) := by
      rw [← intervalIntegral.integral_of_le ha.2.le,
        intervalIntegral_inv_smul_aux ha.1 zero_lt_one _, Real.log_one, zero_sub, neg_smul]
    rw [hsum, integral_add hadd12 hinv_int, integral_add h0_a1 hinv2_int, hI2, hI1,
      ← sub_eq_add_neg]
  rw [hf_a1, sub_smul, one_smul]
  abel

/-- Step 2 of cutoff regularization (`a → 0⁺`, `c_top = 0`):
`(∫ u in Ioi a, u⁻¹ • f u) - a⁻¹ • c_neg1 + Real.log a • c_0` tends to
`mellinRegularizedIntegral f c_neg1 c_0 0 - Real.eulerMascheroniConstant • c_0`. -/
theorem tendsto_cutoff_nhdsGT_zero_of_c_top_zero {f : ℝ → E} {c_neg1 c_0 : E}
    (h0_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • f u) (Ioi 1)) :
    Tendsto (fun a : ℝ ↦ (∫ u : ℝ in Ioi a, u⁻¹ • f u) - a⁻¹ • c_neg1 + Real.log a • c_0)
      (𝓝[>] 0)
      (𝓝 (mellinRegularizedIntegral f c_neg1 c_0 0 - Real.eulerMascheroniConstant • c_0)) := by
  have h := tendsto_cutoff_nhdsGT_zero (c_top := (0 : E)) h0_int
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  have hinv_c : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Icc a 1) :=
    continuousOn_inv₀.mono fun u hu ↦ (ha.1.trans_le hu.1).ne'
  have hinv2_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (u⁻¹ • c_neg1)) (Ioc a 1) :=
    (hinv_c.smul (hinv_c.smul continuousOn_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • c_0) (Ioc a 1) :=
    (hinv_c.smul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_a1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • f u) (Ioc a 1) :=
    (((h0_int.mono_set (Ioc_subset_Ioc_left ha.1.le)).add hinv2_int).add hinv_int).congr_fun
      (fun u _ ↦ by simp only [Pi.add_apply, ← smul_add]; congr 1; abel) measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi ha.2.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_a1 htop_int]

end CutoffLimit

/-! ### Concrete `[Nontrivial]` witnesses and sharpness -/

section Witnesses

private lemma locallyIntegrableOn_indicator_Ioc_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0)) :
    LocallyIntegrableOn ((Ioc 0 1).indicator g) (Ioi 0) := fun x hx ↦
  let ⟨u, hu, hgu⟩ := hg x hx; ⟨u, hu, hgu.indicator measurableSet_Ioc⟩

private lemma isBigO_indicator_Ioc_atTop_aux {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (a : ℝ) : (Ioc 0 1).indicator g =O[atTop] (· ^ (-a)) :=
  IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
    simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)])

private lemma isBigO_indicator_Ioc_nhdsGT_zero_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {b : ℝ} (hg : g =O[𝓝[>] 0] (· ^ (-b))) :
    (Ioc 0 1).indicator g =O[𝓝[>] 0] (· ^ (-b)) :=
  hg.congr' (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦
    (indicator_of_mem ht g).symm) EventuallyEq.rfl

private lemma locallyIntegrableOn_rem0_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} (hfc : LocallyIntegrableOn f (Ioi 0)) (c_neg1 c_0 : E) :
    LocallyIntegrableOn (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) (Ioi 0) :=
  (hfc.sub (((continuousOn_inv₀.mono fun _ hu ↦ ne_of_gt hu).smul
    continuousOn_const).locallyIntegrableOn measurableSet_Ioi)).sub
      (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)

private lemma integral_Ioc_zero_one_of_hasDerivAt_of_tendsto_aux {g g' : ℝ → ℝ} {g_0 : ℝ}
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u) (hg'0 : IntegrableOn g' (Ioc 0 1))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 g_0)) :
    (∫ u : ℝ in Ioc 0 1, g' u) = g 1 - g_0 := by
  have hev : (fun a : ℝ ↦ ∫ u : ℝ in Ioc a 1, g' u) =ᶠ[𝓝[>] 0] fun a : ℝ ↦ g 1 - g a := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [← intervalIntegral.integral_of_le ha.2.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le ha.2.le] at hu; exact hderiv u (ha.1.trans_le hu.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact hg'0.mono_set (Ioc_subset_Ioc_left ha.1.le)
  exact tendsto_nhds_unique ((tendsto_setIntegral_Ioc_right_one_aux hg'0).congr' hev)
    (tendsto_const_nhds.sub h0)

private lemma isBigO_exp_neg_sub_one_nhdsGT_zero :
    (fun u : ℝ ↦ (Real.exp (-u) : ℂ) - 1) =O[𝓝[>] 0] (· ^ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ ?_)
  rw [one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Real.rpow_one,
    abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)])]
  linarith [Real.add_one_le_exp (-u)]

private lemma isBigO_exp_neg_atTop :
    (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) =O[atTop] (· ^ (-1 : ℝ)) := by
  refine IsBigO.of_bound 1 ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), Real.rpow_neg_one, Real.exp_neg,
    inv_le_inv₀ (Real.exp_pos u) hu]
  linarith [Real.add_one_le_exp u]

/-- For `f u = (Real.exp (-u) : ℂ)` with `(0, 1, 0)`, `mellinGammaZeta` is identically `1` on
`{s : ℂ | 0 < s.re}`. -/
theorem mellinGammaZeta_exp_neg {s : ℂ} (hs : 0 < s.re) :
    mellinGammaZeta (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 0 1 0 s = 1 := by
  have hfc : LocallyIntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
      |>.locallyIntegrableOn measurableSet_Ioi
  have h0_conv : MellinConvergent
      ((Ioc 0 1).indicator fun u : ℝ ↦ (Real.exp (-u) : ℂ) - u⁻¹ • (0 : ℂ) - 1) s := by
    have hrem : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) - u⁻¹ • (0 : ℂ) - 1) =O[𝓝[>] 0]
        (· ^ (-(-1 : ℝ))) := by
      simpa only [smul_zero, sub_zero, neg_neg] using isBigO_exp_neg_sub_one_nhdsGT_zero
    exact mellinConvergent_of_isBigO_rpow
      (locallyIntegrableOn_indicator_Ioc_aux (locallyIntegrableOn_rem0_aux hfc 0 1))
      (isBigO_indicator_Ioc_atTop_aux _ (s.re + 1)) (lt_add_one s.re)
      (isBigO_indicator_Ioc_nhdsGT_zero_aux hrem) (by linarith)
  have htop_conv : MellinConvergent ((Ioi 1).indicator fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s := by
    have h' : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s := by
      simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs
    exact (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
      (h'.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [mellinGammaZeta_eq_inv_Gamma_smul_mellin hs (Or.inl rfl) h0_conv htop_conv]
  have hm : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hm, smul_eq_mul, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs)]

/-- The regularized integral of `u ↦ (Real.exp (-u) : ℂ)` with `(0, 1, 0)` vanishes. -/
theorem mellinRegularizedIntegral_exp_neg :
    mellinRegularizedIntegral (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 0 1 0 = 0 := by
  have hfc : LocallyIntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
      |>.locallyIntegrableOn measurableSet_Ioi
  have hrem0 : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) - u⁻¹ • (0 : ℂ) - 1) =O[𝓝[>] 0]
      (· ^ (1 : ℝ)) := by
    simpa only [smul_zero, sub_zero] using isBigO_exp_neg_sub_one_nhdsGT_zero
  have hrem_top : (fun u : ℝ ↦ (Real.exp (-u) : ℂ) - 0) =O[atTop] (· ^ (-1 : ℝ)) := by
    simpa only [sub_zero] using isBigO_exp_neg_atTop
  have hd :=
    (hasDerivAt_mellinGammaZeta_zero zero_lt_one zero_lt_one hfc hrem0 hrem_top).comp_ofReal
  have h0_slope : Tendsto
      (fun t : ℝ ↦ t⁻¹ • (mellinGammaZeta (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 0 1 0 (t : ℂ) -
        mellinGammaZeta (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 0 1 0 (0 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mellinGammaZeta_exp_neg (by simpa using ht), Complex.ofReal_zero, mellinGammaZeta_zero,
      sub_zero, sub_self, smul_zero]
  exact tendsto_nhds_unique (by simpa only [zero_add] using hd.tendsto_slope_zero_right) h0_slope

/-- Classical Euler--Mascheroni integral identity:
`(∫ u in Ioc 0 1, u⁻¹ • ((Real.exp (-u) : ℂ) - 1)) + (∫ u in Ioi 1, u⁻¹ • (Real.exp (-u) : ℂ)) =
-(Real.eulerMascheroniConstant : ℂ)`. -/
theorem integral_exp_neg_sub_one_add_exp_neg_eq_neg_eulerMascheroni :
    (∫ u : ℝ in Ioc 0 1, u⁻¹ • ((Real.exp (-u) : ℂ) - 1)) +
      (∫ u : ℝ in Ioi 1, u⁻¹ • (Real.exp (-u) : ℂ)) =
      -(Real.eulerMascheroniConstant : ℂ) := by
  have h := mellinRegularizedIntegral_exp_neg
  rw [mellinRegularizedIntegral_def] at h
  simp only [smul_zero, sub_zero, Complex.real_smul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma exp_neg_quad_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u * u := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg hu0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have hmul : 1 ≤ (1 - u + u * u) * Real.exp u := by
    have : (1 - u + u * u) * (1 + u + u ^ 2 / 2) = 1 + u ^ 2 / 2 + u ^ 3 / 2 + u ^ 4 / 2 := by ring
    have hnn : 0 ≤ 1 - u + u * u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hnn, sq_nonneg u, pow_nonneg hu0 3, pow_nonneg hu0 4]
  have hinv : Real.exp (-u) ≤ 1 - u + u * u := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos u)]; linarith
  linarith

/-- For `f u = ((u⁻¹ + 1) * Real.exp (-u) : ℂ)` with `(1, 0, 0)`, `mellinGammaZeta` equals
`s / (s - 1)` on `{s : ℂ | 1 < s.re}`. -/
theorem mellinGammaZeta_inv_add_one_mul_exp_neg {s : ℂ} (hs : 1 < s.re) :
    mellinGammaZeta (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) 1 0 0 s =
      s / (s - 1) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs1 : 0 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hfc : LocallyIntegrableOn
      (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.continuousOn.comp
      (((continuousOn_inv₀.mono fun _ hu ↦ ne_of_gt hu).add continuousOn_const).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
      (mapsTo_univ _ _)).locallyIntegrableOn measurableSet_Ioi
  have hrem0 : (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - u⁻¹ • (1 : ℂ) - 0)
      =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    refine IsBigO.of_bound 2 (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ ?_)
    have hsplit : (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - u⁻¹ • (1 : ℂ) - 0 =
        ((((Real.exp (-u) - 1 + u) / u + (Real.exp (-u) - 1)) : ℝ) : ℂ) := by
      have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
      simp only [sub_zero, Complex.real_smul, mul_one]
      push_cast; field_simp [hune]; ring
    rw [hsplit, Complex.norm_real, Real.norm_eq_abs, neg_neg,
      Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Real.rpow_one]
    obtain ⟨hlo, hhi⟩ := exp_neg_quad_bound hu.1.le hu.2.le
    have hb1 : |(Real.exp (-u) - 1 + u) / u| ≤ u := by
      rw [abs_of_nonneg (div_nonneg hlo hu.1.le), div_le_iff₀ hu.1]; exact hhi
    have hb2 : |Real.exp (-u) - 1| ≤ u := by
      rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)])]; linarith
    linarith [abs_add_le ((Real.exp (-u) - 1 + u) / u) (Real.exp (-u) - 1)]
  have h0_conv : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦
      (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - u⁻¹ • (1 : ℂ) - 0) s :=
    mellinConvergent_of_isBigO_rpow
      (locallyIntegrableOn_indicator_Ioc_aux (locallyIntegrableOn_rem0_aux hfc 1 0))
      (isBigO_indicator_Ioc_atTop_aux _ (s.re + 1)) (lt_add_one s.re)
      (isBigO_indicator_Ioc_nhdsGT_zero_aux hrem0) (by linarith)
  have hexp_s : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s := by
    simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs0
  have hexp_s1 : MellinConvergent (fun u : ℝ ↦ (u : ℂ)⁻¹ * (Real.exp (-u) : ℂ)) s := by
    have h : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (s - 1) := by
      simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs1
    refine h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    change (u : ℂ) ^ (s - 1 - 1) • (Real.exp (-u) : ℂ) =
      (u : ℂ) ^ (s - 1) • ((u : ℂ)⁻¹ * (Real.exp (-u) : ℂ))
    simp only [smul_eq_mul, ← mul_assoc, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hune,
      sub_eq_add_neg (s - 1) 1]
  have htop_conv : MellinConvergent
      ((Ioi 1).indicator fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) s := by
    refine (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
      (((hexp_s1.add hexp_s).mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun u _ ↦ ?_) measurableSet_Ioi)
    simp only [Pi.add_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_inv, Complex.ofReal_one]
    ring
  rw [mellinGammaZeta_eq_inv_Gamma_smul_mellin hs0 (Or.inr hs) h0_conv htop_conv]
  have hm_sum : mellin (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) s =
      Complex.Gamma (s - 1) + Complex.Gamma s := by
    have h1 : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s = Complex.Gamma s := by
      rw [Complex.Gamma_eq_integral hs0, Complex.GammaIntegral, mellin]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
    have h2 : mellin (fun u : ℝ ↦ (u : ℂ)⁻¹ * (Real.exp (-u) : ℂ)) s = Complex.Gamma (s - 1) := by
      rw [Complex.Gamma_eq_integral hs1, Complex.GammaIntegral, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      simp only [smul_eq_mul, ← mul_assoc, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hune,
        sub_eq_add_neg (s - 1) 1, mul_comm]
    rw [← h2, ← h1, ← (hasMellin_add hexp_s1 hexp_s).2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv,
      Complex.ofReal_one]
    ring
  have hs1_ne : s - 1 ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs1; exact lt_irrefl _ hs1
  have hgam_rel : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa only [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hs1_ne
  have hgam_ne : Complex.Gamma (s - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs1
  rw [hm_sum, hgam_rel, smul_eq_mul]
  field_simp [hs1_ne, hgam_ne]
  ring

/-- The regularized integral of `u ↦ ((u⁻¹ + 1) * Real.exp (-u) : ℂ)` with `(1, 0, 0)` equals
`-1`. -/
theorem mellinRegularizedIntegral_inv_add_one_mul_exp_neg :
    mellinRegularizedIntegral (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) 1 0 0 = -1 := by
  have hexp_neg_d : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := fun u ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hg1_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
        (u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹)) u := fun u hu ↦ by
    have hd_num : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      convert (hexp_neg_d u).const_sub (1 : ℝ) using 1; ring
    refine (hd_num.div (hasDerivAt_id' u) hu.ne').congr_deriv ?_
    field_simp [hu.ne']; ring
  have hg1_lim : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
    have hd_num : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
      convert (hexp_neg_d 0).const_sub (1 : ℝ) using 1; simp
    refine hd_num.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [div_eq_inv_mul]
  have hg1_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹)) (Ioc 0 1) := by
    have hinv_c : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Ioc 0 1) :=
      continuousOn_inv₀.mono fun _ (hu : _ ∈ Ioc (0 : ℝ) 1) ↦ hu.1.ne'
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹)) (Ioc 0 1) :=
      hinv_c.mul (((hinv_c.add continuousOn_const).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).sub hinv_c)
    refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u (hu : u ∈ Ioc (0 : ℝ) 1) ↦ ?_)
    rw [Real.norm_eq_abs, show u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹) =
      (Real.exp (-u) - 1 + u) / (u * u) + (Real.exp (-u) - 1) / u by field_simp [hu.1.ne']; ring]
    obtain ⟨hlo, hhi⟩ := exp_neg_quad_bound hu.1.le hu.2
    have hb1 : |(Real.exp (-u) - 1 + u) / (u * u)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hlo (mul_nonneg hu.1.le hu.1.le)),
        div_le_one (mul_pos hu.1 hu.1)]
      exact hhi
    have hb2 : |(Real.exp (-u) - 1) / u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu.1, div_le_one hu.1,
        abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)])]; linarith
    linarith [abs_add_le ((Real.exp (-u) - 1 + u) / (u * u)) ((Real.exp (-u) - 1) / u)]
  have hleft_real : (∫ u : ℝ in Ioc 0 1, u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹)) =
      -Real.exp (-1) := by
    rw [integral_Ioc_zero_one_of_hasDerivAt_of_tendsto_aux hg1_deriv hg1_int hg1_lim]; simp
  have hg2_deriv : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-t) / t))
        (u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u))) u := fun u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    refine (((hexp_neg_d u).div (hasDerivAt_id' u) hu0.ne').neg).congr_deriv ?_
    field_simp [hu0.ne']; ring
  have hg2_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u))) (Ioi 1) := by
    have hinv_c : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Ioi 1) :=
      continuousOn_inv₀.mono fun _ (hu : _ ∈ Ioi (1 : ℝ)) ↦ (zero_lt_one.trans hu).ne'
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u))) (Ioi 1) :=
      hinv_c.mul ((hinv_c.add continuousOn_const).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul 2).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : (1 : ℝ) < u) ↦ ?_)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)),
      show u ^ (-2 : ℝ) = u⁻¹ * u⁻¹ by
        rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]]
    have hexp_le : Real.exp (-u) ≤ u⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos u) hu0]; linarith [Real.add_one_le_exp u]
    have hinv_le : u⁻¹ + 1 ≤ 2 := by linarith [inv_le_one_of_one_le₀ hu.le]
    calc u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u))
      _ ≤ u⁻¹ * (2 * u⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by norm_num))
          (inv_nonneg.mpr hu0.le)
      _ = 2 * (u⁻¹ * u⁻¹) := by ring
  have hg2_lim : Tendsto (fun t : ℝ ↦ -(Real.exp (-t) / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [div_eq_mul_inv, mul_zero, neg_zero] using (h1.mul tendsto_inv_atTop_zero).neg
  have hright_real : (∫ u : ℝ in Ioi 1, u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u))) = Real.exp (-1) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hg2_deriv hg2_int hg2_lim]; simp
  have hleft_c : (∫ u : ℝ in Ioc 0 1,
      u⁻¹ • ((((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - u⁻¹ • (1 : ℂ) - 0)) =
      (-(Real.exp (-1)) : ℝ) := by
    have hcongr : EqOn
        (fun u : ℝ ↦ u⁻¹ • ((((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - u⁻¹ • (1 : ℂ) - 0))
        (fun u : ℝ ↦ ((u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u) - u⁻¹) : ℝ) : ℂ)) (Ioc 0 1) :=
      fun u _ ↦ by
        simp only [sub_zero, Complex.real_smul, mul_one, Complex.ofReal_mul, Complex.ofReal_sub]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_complex_ofReal, hleft_real]
  have hright_c : (∫ u : ℝ in Ioi 1,
      u⁻¹ • ((((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - 0)) = (Real.exp (-1) : ℝ) := by
    have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • ((((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ) - 0))
        (fun u : ℝ ↦ ((u⁻¹ * ((u⁻¹ + 1) * Real.exp (-u)) : ℝ) : ℂ)) (Ioi 1) := fun u _ ↦ by
      simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal, hright_real]
  rw [mellinRegularizedIntegral_def, hleft_c, hright_c, sub_self, smul_zero, add_zero,
    Complex.ofReal_neg, neg_add_cancel, zero_sub]

/-- Non-vanishing `[Nontrivial]` witness for `mellinRegularizedIntegral` on `ℂ`. -/
theorem mellinRegularizedIntegral_inv_add_one_mul_exp_neg_ne_zero :
    mellinRegularizedIntegral (fun u : ℝ ↦ (((u⁻¹ + 1) * Real.exp (-u) : ℝ) : ℂ)) 1 0 0 ≠ 0 := by
  rw [mellinRegularizedIntegral_inv_add_one_mul_exp_neg]
  norm_num

/-- Sharpness witness: failing to subtract `c_0 = 1` from `u ↦ (Real.exp (-u) : ℂ)` makes
`u⁻¹ • f u` non-integrable on `(0, 1]`. -/
theorem not_integrableOn_inv_smul_exp_neg_Ioc :
    ¬ IntegrableOn (fun u : ℝ ↦ u⁻¹ • (Real.exp (-u) : ℂ)) (Ioc 0 1) := by
  intro hint
  have hdom : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc 0 1) := by
    have hinv_c : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Ioc 0 1) :=
      continuousOn_inv₀.mono fun _ (hu : _ ∈ Ioc (0 : ℝ) 1) ↦ hu.1.ne'
    refine (hint.norm.const_mul (Real.exp 1)).mono' (hinv_c.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-u) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [hu.2]
    nlinarith [inv_nonneg.mpr hu.1.le]
  have hnot : ¬ IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
    rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one]
    simp
  exact hnot ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hdom)

end Witnesses

end MeasureTheory
