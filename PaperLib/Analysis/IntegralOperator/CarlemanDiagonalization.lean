module

public import PaperLib.Analysis.IntegralOperator.MehlerUnitEquiv
public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Boundedness and Spectral Diagonalization of the Finite Carleman Operator on $L^2(0, 1)$

This module builds on `PaperLib.Analysis.IntegralOperator.MehlerUnitEquiv`,
`PaperLib.Analysis.IntegralOperator.Multiplier`, and
`PaperLib.Analysis.IntegralOperator.RegularKernel` to construct the bounded finite Carleman
integral operator
$$(K u)(x) = \int_0^1 \frac{u(y)}{x + y}\,dy, \qquad x \in (0, 1),$$
on $L^2(0, 1)$ and prove its exact unitary spectral diagonalization under standard Lean axioms:
1. **Weighted Schur $L^2$ regularity (`MeasureTheory.isRegularKernelLp_carlemanKernel`)**:
   using the power weight $w(x) = x^{-1/2}$ on $(0, 1)$, the integral estimate
   $\int_0^1 y^{-1/2} (x + y)^{-1}\,dy \le \pi x^{-1/2}$ and Schur's test on the weighted measure
   $x^{-1}\,dx$ establish Krasnosel'skii $L^2$ regularity of $(x, y) \mapsto (x + y)^{-1}$ on
   $(0, 1)$ with sharp constant $\pi$.
2. **Bounded Carleman operator (`MeasureTheory.carlemanCLM`)**:
   realizes $K$ as a continuous linear operator on $L^2(0, 1)$ acting a.e. by
   $\int_0^1 u(y) / (x + y)\,dy$ with operator norm $\|K\| \le \pi$.
3. **Unitary spectral diagonalization (`MeasureTheory.uTransformEquiv_carlemanCLM_apply`,
   `MeasureTheory.uTransformEquiv_carlemanCLM`)**:
   under `uTransformEquiv : L²(0, 1) ≃ₗᵢ[ℝ] L²((0, ∞), μ tanh(π μ) dμ)`, the Carleman operator
   intertwines with the bounded $L^\infty$ multiplication operator `Lp.mulOp carlemanSpectralSymbol`
   with strictly positive symbol $\mu \mapsto \pi / \cosh(\pi \mu)$. Consequently `carlemanCLM` is
   self-adjoint, positive (`ContinuousLinearMap.IsPositive`), injective, and nonzero.

## Main declarations

- `MeasureTheory.isRegularKernelLp_carlemanKernel`
- `MeasureTheory.carlemanCLM`, `MeasureTheory.carlemanCLM_def`,
  `MeasureTheory.coeFn_carlemanCLM`, `MeasureTheory.norm_carlemanCLM_le`
- `MeasureTheory.carlemanSpectralSymbol`, `MeasureTheory.coeFn_carlemanSpectralSymbol`
- `MeasureTheory.uTransformEquiv_carlemanCLM_apply`,
  `MeasureTheory.coeFn_uTransformEquiv_carlemanCLM`,
  `MeasureTheory.uTransformEquiv_carlemanCLM`
- `MeasureTheory.isPositive_carlemanCLM`, `MeasureTheory.isSelfAdjoint_carlemanCLM`,
  `MeasureTheory.inner_carlemanCLM_nonneg`, `MeasureTheory.carlemanCLM_injective`,
  `MeasureTheory.carlemanCLM_ne_zero`
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Weighted Schur $L^2$ regularity of the Carleman kernel on `(0, 1)` -/

/-- Exact half-line integral `∫ v in Ioi 0, 2 / (1 + v ^ 2) = π`. -/
private lemma integral_Ioi_two_div_one_add_sq :
    ∫ v in Ioi (0 : ℝ), 2 / (1 + v ^ 2) = π := by
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ 2 * arctan t) (2 / (1 + v ^ 2)) v :=
    fun v _ ↦ by
      simpa [div_eq_mul_inv] using (hasDerivAt_arctan v).const_mul (2 : ℝ)
  have htend : Tendsto (fun t : ℝ ↦ 2 * arctan t) atTop (𝓝 π) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * arctan t) atTop (𝓝 (2 * (π / 2))) :=
      tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h1
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun v _ ↦ by positivity) htend
  simpa using hval

/-- Weighted Carleman row estimate: for every `x > 0`,
`∫ y in Ioo 0 1, 1 / (√y * (x + y)) ≤ π / √x`, proved by substituting `v = √(y / x)`. -/
private lemma integral_Ioo_one_div_sqrt_mul_add_le {x : ℝ} (hx : 0 < x) :
    ∫ y in Ioo (0 : ℝ) 1, 1 / (√y * (x + y)) ≤ π / √x := by
  have hsx : 0 < √x := sqrt_pos.mpr hx
  let ψ : ℝ → ℝ := fun v ↦ x * v ^ 2
  let ψ' : ℝ → ℝ := fun v ↦ 2 * x * v
  have hψ_maps : MapsTo ψ (Ioo 0 (1 / √x)) (Ioo 0 1) := fun v ⟨hv0, hv1⟩ ↦ by
    refine ⟨by dsimp only [ψ]; positivity, ?_⟩
    have hlt : v ^ 2 < (1 / √x) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hv0, abs_of_pos (by positivity)]; exact hv1)
    rw [one_div, inv_pow, sq_sqrt hx.le] at hlt
    dsimp only [ψ]
    calc x * v ^ 2 < x * x⁻¹ := mul_lt_mul_of_pos_left hlt hx
      _ = 1 := mul_inv_cancel₀ hx.ne'
  have hψ_inj : InjOn ψ (Ioo 0 (1 / √x)) := fun v₁ hv₁ v₂ hv₂ h ↦ by
    have hsq : v₁ ^ 2 = v₂ ^ 2 := mul_left_cancel₀ hx.ne' h
    nlinarith [hv₁.1, hv₂.1]
  have hψ_surj : SurjOn ψ (Ioo 0 (1 / √x)) (Ioo 0 1) := fun y ⟨hy0, hy1⟩ ↦ by
    refine ⟨√y / √x, ⟨by positivity, div_lt_div_of_pos_right ?_ hsx⟩, ?_⟩
    · rw [← sqrt_one]; exact sqrt_lt_sqrt hy0.le hy1
    · dsimp only [ψ]
      rw [div_pow, sq_sqrt hy0.le, sq_sqrt hx.le, mul_div_cancel₀ _ hx.ne']
  have hψ_bij : BijOn ψ (Ioo 0 (1 / √x)) (Ioo 0 1) := ⟨hψ_maps, hψ_inj, hψ_surj⟩
  have hψ_deriv : ∀ v ∈ Ioo (0 : ℝ) (1 / √x),
      HasDerivWithinAt ψ (ψ' v) (Ioo 0 (1 / √x)) v := fun v _ ↦ by
    have hd : HasDerivAt ψ (x * (2 * v ^ (2 - 1) * 1)) v :=
      ((hasDerivAt_id v).pow 2).const_mul x
    exact (hd.congr_deriv (by dsimp only [ψ']; ring)).hasDerivWithinAt
  have hchg : ∫ y in Ioo (0 : ℝ) 1, 1 / (√y * (x + y)) =
      (1 / √x) * ∫ v in Ioo (0 : ℝ) (1 / √x), 2 / (1 + v ^ 2) := by
    rw [← hψ_bij.image_eq,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v ⟨hv0, _⟩ ↦ ?_
    have hψ'_pos : 0 < ψ' v := by dsimp only [ψ']; positivity
    have hsq_ψ : √(ψ v) = √x * v := by
      dsimp only [ψ]; rw [sqrt_mul hx.le, sqrt_sq hv0.le]
    rw [smul_eq_mul, abs_of_pos hψ'_pos, hsq_ψ]
    dsimp only [ψ, ψ']
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    have hx_eq : √x * √x = x := mul_self_sqrt hx.le
    have hxv : x + x * v ^ 2 = x * (1 + v ^ 2) := by ring
    rw [hxv]
    field_simp [hsx.ne', hv0.ne', hx.ne', h1v]
  have hint_Ioi : IntegrableOn (fun v : ℝ ↦ 2 / (1 + v ^ 2)) (Ioi 0) := by
    by_contra hnot
    have hz := integral_undef hnot
    rw [integral_Ioi_two_div_one_add_sq] at hz
    exact pi_ne_zero hz
  have hmono : ∫ v in Ioo (0 : ℝ) (1 / √x), 2 / (1 + v ^ 2) ≤
      ∫ v in Ioi (0 : ℝ), 2 / (1 + v ^ 2) :=
    setIntegral_mono_set hint_Ioi (ae_of_all _ fun _ ↦ by positivity)
      Ioo_subset_Ioi_self.eventuallySubset
  rw [integral_Ioi_two_div_one_add_sq] at hmono
  rw [hchg]
  calc (1 / √x) * ∫ v in Ioo (0 : ℝ) (1 / √x), 2 / (1 + v ^ 2)
      ≤ (1 / √x) * π := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = π / √x := by ring

/-- Extended-real row bound `∫⁻ y in Ioo 0 1, ENNReal.ofReal (1 / (√y * (x + y))) ≤ π / √x`
for `x > 0`. -/
private lemma lintegral_Ioo_ofReal_one_div_sqrt_mul_add_le {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (√y * (x + y))) ≤
      ENNReal.ofReal (π / √x) := by
  let f : ℝ → ℝ := fun y ↦ 1 / (√y * (x + y))
  have hf_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f y := fun y hy ↦ by
    have := sqrt_pos.mpr hy.1; have := add_pos hx hy.1; dsimp only [f]; positivity
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    continuousOn_const.div
      ((Continuous.sqrt continuous_id).continuousOn.mul
        (continuousOn_const.add continuousOn_id))
      fun y hy ↦ (mul_pos (sqrt_pos.mpr hy.1) (add_pos hx hy.1)).ne'
  have hf_int : IntegrableOn f (Ioo 0 1) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ x⁻¹ * y ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul x⁻¹
    refine hdom.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hsy : 0 < √y := sqrt_pos.mpr hy.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y hy)]
    dsimp only [f]
    calc 1 / (√y * (x + y))
        ≤ 1 / (√y * x) :=
          one_div_le_one_div_of_le (mul_pos hsy hx)
            (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hsy.le)
      _ = x⁻¹ * y ^ (-(1 / 2 : ℝ)) := by
          rw [sqrt_eq_rpow, rpow_neg hy.1.le]; field_simp [hx.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    ((ae_restrict_mem measurableSet_Ioo).mono hf_nn)]
  exact ENNReal.ofReal_le_ofReal (integral_Ioo_one_div_sqrt_mul_add_le hx)

/-- `L²` norm estimate for the Carleman modulus kernel on `(0, 1)` with sharp constant `π`. -/
private lemma eLpNorm_lintegral_carlemanKernel_le {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) :
    eLpNorm (fun x ↦ ∫⁻ y in Ioo (0 : ℝ) 1, ‖(1 / (x + y) : ℝ)‖ₑ * g y) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal π * eLpNorm g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x⁻¹)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp measurable_id.inv
  let ν : Measure ℝ := μ₀.withDensity w
  let k : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    if x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (√x * √y / (x + y)) else 0
  have hk_meas : Measurable (uncurry k) := by
    have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hbase : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (√p.1 * √p.2 / (p.1 + p.2))) :=
      ENNReal.measurable_ofReal.comp
        (((Real.continuous_sqrt.measurable.comp measurable_fst).mul
          (Real.continuous_sqrt.measurable.comp measurable_snd)).div
          (measurable_fst.add measurable_snd))
    have heq_k : uncurry k = (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (√p.1 * √p.2 / (p.1 + p.2))) := by
      ext ⟨x, y⟩
      dsimp only [uncurry, k]
      by_cases h : x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1
      · have hm : (x, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := h
        rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh, indicator_of_mem hm]
      · have hm : (x, y) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := h
        rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h, indicator_of_notMem hm]
    rw [heq_k]
    exact hbase.indicator hS
  have hk_row : ∀ x ∈ Ioo (0 : ℝ) 1, ∫⁻ y, k x y ∂ν ≤ ENNReal.ofReal π := fun x hx ↦ by
    have hkx : Measurable (fun y : ℝ ↦ k x y) := hk_meas.comp measurable_prodMk_left
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul μ₀ hw_meas hkx]
    have heq : ∀ᵐ y ∂μ₀, (w * fun y ↦ k x y) y = ENNReal.ofReal (√x) *
        ENNReal.ofReal (1 / (√y * (x + y))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hsy : 0 < √y := sqrt_pos.mpr hy.1
      have hsx : 0 < √x := sqrt_pos.mpr hx.1
      dsimp only [Pi.mul_apply, w, k]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.1.le), ← ENNReal.ofReal_mul hsx.le]
      congr 1
      have hy_eq : √y * √y = y := mul_self_sqrt hy.1.le
      have hxy : x + y ≠ 0 := (add_pos hx.1 hy.1).ne'
      field_simp [hy.1.ne', hsy.ne', hxy]
      nlinarith [hy_eq]
    have hker_m : Measurable (fun y : ℝ ↦ ENNReal.ofReal (1 / (√y * (x + y)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.div ((Real.continuous_sqrt.measurable.comp measurable_id).mul
          (measurable_const.add measurable_id)))
    rw [lintegral_congr_ae heq, lintegral_const_mul _ hker_m]
    calc ENNReal.ofReal (√x) * ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (√y * (x + y)))
        ≤ ENNReal.ofReal (√x) * ENNReal.ofReal (π / √x) := by
          gcongr; exact lintegral_Ioo_ofReal_one_div_sqrt_mul_add_le hx.1
      _ = ENNReal.ofReal π := by
          rw [← ENNReal.ofReal_mul (sqrt_nonneg x),
            mul_div_cancel₀ _ (sqrt_pos.mpr hx.1).ne']
  have hk_col : ∀ y ∈ Ioo (0 : ℝ) 1, ∫⁻ x, k x y ∂ν ≤ ENNReal.ofReal π := fun y hy ↦ by
    have hsymm : (fun x ↦ k x y) = fun x ↦ k y x := funext fun x ↦ by
      dsimp only [k]
      by_cases h : x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1
      · rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh,
          ite_eq_left_iff.mpr fun hh ↦ absurd ⟨h.2, h.1⟩ hh, mul_comm (√x) (√y), add_comm x y]
      · have h' : ¬(y ∈ Ioo (0 : ℝ) 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun hh ↦ h ⟨hh.2, hh.1⟩
        rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h,
          ite_eq_right_iff.mpr fun hh ↦ absurd hh h']
    rw [hsymm]
    exact hk_row y hy
  let G : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (√y) * g y
  have hG_μ₀ : AEMeasurable G μ₀ :=
    (ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable).aemeasurable.mul hg
  have hG_meas : AEMeasurable G ν := hG_μ₀.mono_ac (withDensity_absolutelyContinuous μ₀ w)
  have hschur := TauCeti.lintegral_rpow_lintegral_mul_le (μ := ν) (ν := ν) hk_meas.aemeasurable
    hG_meas one_le_two
    (by
      rw [ae_withDensity_iff hw_meas]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx _ ↦ hk_row x hx)
    (by
      rw [ae_withDensity_iff hw_meas]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun y hy _ ↦ hk_col y hy)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hschur
  have hG_norm : ∫⁻ y, G y ^ (2 : ℝ) ∂ν = ∫⁻ y, g y ^ (2 : ℝ) ∂μ₀ := by
    have hG2 : AEMeasurable (fun y : ℝ ↦ G y ^ (2 : ℝ)) ν := hG_meas.pow_const (2 : ℝ)
    dsimp only [ν] at hG2 ⊢
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable hG2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp only [Pi.mul_apply, w, G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← mul_assoc]
    have hw_mul : ENNReal.ofReal y⁻¹ * ENNReal.ofReal (√y) ^ (2 : ℝ) = 1 := by
      rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (sqrt_nonneg y), mul_self_sqrt hy.1.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.1.le), inv_mul_cancel₀ hy.1.ne',
        ENNReal.ofReal_one]
    rw [hw_mul, one_mul]
  let F : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y in Ioo (0 : ℝ) 1, ‖(1 / (x + y) : ℝ)‖ₑ * g y
  have hK_enorm : Measurable (uncurry fun x y : ℝ ↦ ‖(1 / (x + y) : ℝ)‖ₑ) :=
    (measurable_const.div (measurable_fst.add measurable_snd)).eNorm
  have hF_meas : AEMeasurable F μ₀ :=
    (hK_enorm.aemeasurable.mul hg.comp_snd).lintegral_prod_right'
  have hrow_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      ∫⁻ y, k x y * G y ∂ν = ENNReal.ofReal (√x) * F x := fun x hx ↦ by
    have hkG : AEMeasurable (fun y : ℝ ↦ k x y * G y) ν :=
      ((hk_meas.comp measurable_prodMk_left).aemeasurable.mono_ac
        (withDensity_absolutelyContinuous μ₀ w)).mul hG_meas
    dsimp only [ν] at hkG ⊢
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable hkG]
    have heq : ∀ᵐ y ∂μ₀, (w * fun y ↦ k x y * G y) y =
        ENNReal.ofReal (√x) * (‖(1 / (x + y) : ℝ)‖ₑ * g y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp only [Pi.mul_apply, w, k, G]
      rw [ite_eq_left_iff.mpr fun hh ↦ absurd ⟨hx, hy⟩ hh]
      have hpos_add : 0 < x + y := add_pos hx.1 hy.1
      have hen : ‖(1 / (x + y) : ℝ)‖ₑ = ENNReal.ofReal (1 / (x + y)) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (one_div_pos.mpr hpos_add)]
      have hval_eq : y⁻¹ * (√x * √y / (x + y) * √y) = √x * (1 / (x + y)) := by
        field_simp [hy.1.ne', hpos_add.ne']
        rw [sq_sqrt hy.1.le]; ring
      have hprod_eq : ENNReal.ofReal y⁻¹ * (ENNReal.ofReal (√x * √y / (x + y)) *
          ENNReal.ofReal (√y)) = ENNReal.ofReal (√x) * ENNReal.ofReal (1 / (x + y)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y))
            hpos_add.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.1.le), hval_eq,
          ENNReal.ofReal_mul (sqrt_nonneg x)]
      rw [hen, ← mul_assoc (ENNReal.ofReal (√x * √y / (x + y))), ← mul_assoc, hprod_eq, mul_assoc]
    have hslice_m : AEMeasurable (fun a : ℝ ↦ ‖(1 / (x + a) : ℝ)‖ₑ * g a) μ₀ :=
      ((hK_enorm.comp measurable_prodMk_left).aemeasurable).mul hg
    rw [lintegral_congr_ae heq, lintegral_const_mul'' _ hslice_m]
  have hF_lhs : ∫⁻ x, F x ^ (2 : ℝ) ∂μ₀ = ∫⁻ x, (∫⁻ y, k x y * G y ∂ν) ^ (2 : ℝ) ∂ν := by
    have hI2 : AEMeasurable (fun x : ℝ ↦ (∫⁻ y, k x y * G y ∂ν) ^ (2 : ℝ)) ν :=
      ((hk_meas.aemeasurable.mul hG_meas.comp_snd).lintegral_prod_right').pow_const (2 : ℝ)
    dsimp only [ν] at hI2 ⊢
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable hI2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change F x ^ (2 : ℝ) = w x * (∫⁻ y, k x y * G y ∂ν) ^ (2 : ℝ)
    rw [hrow_eq x hx, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    dsimp only [w]
    rw [← mul_assoc]
    have hw_mul : ENNReal.ofReal x⁻¹ * ENNReal.ofReal (√x) ^ (2 : ℝ) = 1 := by
      rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (sqrt_nonneg x), mul_self_sqrt hx.1.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le), inv_mul_cancel₀ hx.1.ne',
        ENNReal.ofReal_one]
    rw [hw_mul, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  change (∫⁻ x, F x ^ (2 : ℝ) ∂μ₀) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal π * (∫⁻ y, g y ^ (2 : ℝ) ∂μ₀) ^ (1 / 2 : ℝ)
  rw [hF_lhs, ← hG_norm]
  calc (∫⁻ x, (∫⁻ y, k x y * G y ∂ν) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal π * ENNReal.ofReal π * ∫⁻ y, G y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hschur (by positivity)
    _ = ENNReal.ofReal π * (∫⁻ y, G y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← sq,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- The finite Carleman kernel `(x, y) ↦ 1 / (x + y)` is Krasnosel'skii regular on
`L²(volume.restrict (Ioo 0 1))` with bound `π`. -/
theorem isRegularKernelLp_carlemanKernel :
    IsRegularKernelLp (volume.restrict (Ioo (0 : ℝ) 1)) 2 (fun x y : ℝ ↦ 1 / (x + y)) := by
  rw [isRegularKernelLp_iff]
  refine ⟨?_, Real.toNNReal π, fun _ hg ↦ ?_⟩
  · exact ((measurable_const.div (measurable_fst.add measurable_snd)).aemeasurable
      |>.aestronglyMeasurable)
  · rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal π pi_pos.le]
    exact eLpNorm_lintegral_carlemanKernel_le hg

/-! ### Section 2: The bounded finite Carleman operator on `L²(0, 1)` -/

/-- **Finite Carleman operator** `(K u)(x) = ∫_0^1 u(y) / (x + y) dy` as a bounded linear operator
on `L²(0, 1)`. -/
@[expose]
def carlemanCLM :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  regularKernelCLM (fun x y : ℝ ↦ 1 / (x + y)) 2 isRegularKernelLp_carlemanKernel

/-- Definitional unfolding lemma for `MeasureTheory.carlemanCLM`. -/
theorem carlemanCLM_def :
    carlemanCLM =
      regularKernelCLM (fun x y : ℝ ↦ 1 / (x + y)) 2 isRegularKernelLp_carlemanKernel := rfl

/-- `carlemanCLM u` acts almost everywhere on `(0, 1)` by `x ↦ ∫ y in Ioo 0 1, u y / (x + y)`. -/
theorem coeFn_carlemanCLM (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⇑(carlemanCLM u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∫ y in Ioo (0 : ℝ) 1, u y / (x + y) := by
  rw [carlemanCLM_def]
  filter_upwards [coeFn_regularKernelCLM isRegularKernelLp_carlemanKernel u] with x hx
  rw [hx]
  exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring

/-- Sharp Schur norm bound `‖carlemanCLM‖ ≤ π` on `L²(0, 1)`. -/
theorem norm_carlemanCLM_le : ‖carlemanCLM‖ ≤ π := by
  have h := norm_regularKernelCLM_le isRegularKernelLp_carlemanKernel
    (C := Real.toNNReal π) fun _ hg ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal π pi_pos.le]
      exact eLpNorm_lintegral_carlemanKernel_le hg
  rwa [Real.coe_toNNReal π pi_pos.le] at h

/-! ### Section 3: Spectral symbol and unitary diagonalization via `uTransformEquiv` -/

private lemma memLp_top_carlemanSpectralSymbolFun :
    MemLp (fun μ : ℝ ↦ π / cosh (π * μ)) ∞ mehlerMeasure := by
  refine memLp_top_of_bound
    ((continuous_const.div (continuous_cosh.comp (continuous_const.mul continuous_id))
      fun μ ↦ (cosh_pos (π * μ)).ne').aestronglyMeasurable) π
    (ae_of_all _ fun μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos pi_pos (cosh_pos (π * μ)))]
  exact div_le_self pi_pos.le (one_le_cosh (π * μ))

/-- Essential bounded spectral symbol `μ ↦ π / cosh (π * μ)` in `L^∞(mehlerMeasure)` for the
finite Carleman operator. -/
def carlemanSpectralSymbol : Lp ℝ ∞ mehlerMeasure :=
  memLp_top_carlemanSpectralSymbolFun.toLp (fun μ : ℝ ↦ π / cosh (π * μ))

/-- `carlemanSpectralSymbol` agrees almost everywhere with `μ ↦ π / cosh (π * μ)`. -/
theorem coeFn_carlemanSpectralSymbol :
    ⇑carlemanSpectralSymbol =ᵐ[mehlerMeasure] fun μ : ℝ ↦ π / cosh (π * μ) :=
  memLp_top_carlemanSpectralSymbolFun.coeFn_toLp

/-- Exact diagonalization on smooth compactly supported test functions `φ ∈ C_c^\infty((0, 1))`. -/
private lemma uTransformEquiv_carlemanCLM_ambientToLp
    (φ : 𝓓^{⊤}(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    uTransformEquiv (carlemanCLM (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ)) =
      Lp.mulOp carlemanSpectralSymbol
        (uTransformEquiv (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ)) := by
  obtain ⟨a, b, ha0, hab, hb1, hφ_out⟩ :=
    exists_Icc_subset_Ioo_of_tsupport_subset φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (φ.contDiff.continuous.continuousOn (s := Icc a b))
  set Bφ : ℝ := max Cφ 0
  have hBφ0 : 0 ≤ Bφ := le_max_right _ _
  have hφ_bdd : ∀ y, |(φ : ℝ → ℝ) y| ≤ Bφ := fun y ↦ by
    by_cases hy : y ∈ Icc a b
    · rw [← Real.norm_eq_abs]; exact (hCφ y hy).trans (le_max_left _ _)
    · rw [hφ_out y hy, abs_zero]; exact hBφ0
  have hφ_zero_lt_a : ∀ {y : ℝ}, y < a → (φ : ℝ → ℝ) y = 0 := fun {y} hya ↦
    hφ_out y fun hm ↦ not_le.mpr hya hm.1
  let h : ℝ → ℝ := fun x ↦ ∫ y in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) y / (x + y)
  have hh_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ Bφ / a := fun x hx ↦ by
    have hint : IntegrableOn (fun y : ℝ ↦ (φ : ℝ → ℝ) y / (x + y)) (Ioo 0 1) :=
      (ContinuousOn.div φ.contDiff.continuous.continuousOn
        (continuousOn_const.add continuousOn_id)
        fun y (hy : y ∈ Icc (0 : ℝ) 1) ↦
          (add_pos_of_pos_of_nonneg hx.1 hy.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpt : ∀ y ∈ Ioo (0 : ℝ) 1, ‖(φ : ℝ → ℝ) y / (x + y)‖ ≤ Bφ / a := fun y _ ↦ by
      by_cases hya : y < a
      · rw [hφ_zero_lt_a hya, zero_div, norm_zero]; positivity
      · have hay : a ≤ y := not_lt.mp hya
        have hxy : a ≤ x + y := by linarith [hx.1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le ha0 hxy)]
        exact div_le_div₀ hBφ0 (hφ_bdd y) ha0 hxy
    calc |h x| = ‖∫ y in Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) y / (x + y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioo (0 : ℝ) 1, ‖(φ : ℝ → ℝ) y / (x + y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, Bφ / a :=
          integral_mono_ae hint.norm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            ((ae_restrict_mem measurableSet_Ioo).mono hpt)
      _ = Bφ / a := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 1)) := by
    have hK_meas : AEStronglyMeasurable
        (uncurry fun x y : ℝ ↦ (1 / (x + y)) * (φ : ℝ → ℝ) y)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      isRegularKernelLp_carlemanKernel.aestronglyMeasurable.mul
        (φ.contDiff.continuous.aestronglyMeasurable.comp_snd)
    exact hK_meas.integral_prod_right'.congr (ae_of_all _ fun x ↦
      setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by dsimp only [uncurry]; ring)
  have hh_mem : MemLp h 2 (volume.restrict (Ioo 0 1)) :=
    MemLp.of_bound hh_meas (Bφ / a)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hh_bdd x hx)
  have hKφ_eq_toLp :
      carlemanCLM (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ) =
        hh_mem.toLp h := by
    apply Lp.ext
    have hφ_ae := TestFunction.coeFn_ambientToLp (p := 2)
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) φ
    have hφ_all : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
          (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ) y = (φ : ℝ → ℝ) y :=
      ae_of_all _ fun _ ↦ hφ_ae
    filter_upwards [coeFn_carlemanCLM
      (TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ),
      hh_mem.coeFn_toLp, hφ_all] with x hxK hxh hy_ae
    rw [hxK, hxh]
    exact integral_congr_ae (hy_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hφ_mem : MemLp (φ : ℝ → ℝ) 2 (volume.restrict (Ioo 0 1)) :=
    MemLp.of_bound φ.contDiff.continuous.aestronglyMeasurable Bφ
      ((ae_restrict_mem measurableSet_Ioo).mono fun y _ ↦ by
        rw [Real.norm_eq_abs]; exact hφ_bdd y)
  have hφ_toLp : TestFunction.ambientToLp 2 (volume.restrict (Ioo 0 1)) φ =
      hφ_mem.toLp (φ : ℝ → ℝ) := by
    apply Lp.ext
    exact (TestFunction.coeFn_ambientToLp (p := 2)
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) φ).trans hφ_mem.coeFn_toLp.symm
  have hu_h : ∀ μ : ℝ, uTransformFun h μ = (π / cosh (π * μ)) * uTransformFun (φ : ℝ → ℝ) μ :=
    fun μ ↦ by
      let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
      let F : ℝ × ℝ → ℝ := fun p ↦ ((φ : ℝ → ℝ) p.2 / (p.1 + p.2)) * carlemanUnitEigenfun p.1 μ
      have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      have hF_meas : AEStronglyMeasurable F (μ₀.prod μ₀) := by
        rw [Measure.prod_restrict]
        have heig_c : ContinuousOn (fun p : ℝ × ℝ ↦ carlemanUnitEigenfun p.1 μ)
            (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
          continuousOn_carlemanUnitEigenfun.comp (continuousOn_fst.prodMk continuousOn_const)
            fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, trivial⟩
        refine ContinuousOn.aestronglyMeasurable (fun p ⟨hp1, hp2⟩ ↦ ?_) hS
        exact (((φ.contDiff.continuous.comp continuous_snd).continuousWithinAt.div
          (continuous_fst.add continuous_snd).continuousWithinAt
          (add_pos hp1.1 hp2.1).ne').mul (heig_c p ⟨hp1, hp2⟩))
      have hdom_int : Integrable (fun p : ℝ × ℝ ↦ (Bφ / a) * |carlemanUnitEigenfun p.1 μ|)
          (μ₀.prod μ₀) := by
        have h1 : Integrable (fun x : ℝ ↦ (Bφ / a) * |carlemanUnitEigenfun x μ|) μ₀ :=
          (integrableOn_carlemanUnitEigenfun μ).norm.const_mul (Bφ / a)
        have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ₀ :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        simpa [mul_one] using h1.mul_prod h2
      have hF_int : Integrable F (μ₀.prod μ₀) := by
        refine hdom_int.mono' hF_meas ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem hS] with ⟨x, y⟩ ⟨hx, _⟩
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hya : y < a
        · rw [hφ_zero_lt_a hya, zero_div, abs_zero, zero_mul]
          positivity
        · have hxy : a ≤ x + y := by linarith [not_lt.mp hya, hx.1]
          rw [abs_div, abs_of_pos (lt_of_lt_of_le ha0 hxy)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ hBφ0 (hφ_bdd y) ha0 hxy) (abs_nonneg _)
      have hlhs : ∫ x, (∫ y, F (x, y) ∂μ₀) ∂μ₀ = uTransformFun h μ := by
        rw [uTransformFun_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        change ∫ y in Ioo 0 1, ((φ : ℝ → ℝ) y / (x + y)) * carlemanUnitEigenfun x μ =
          (∫ y in Ioo 0 1, (φ : ℝ → ℝ) y / (x + y)) * carlemanUnitEigenfun x μ
        rw [← integral_mul_const]
      have hrhs : ∫ y, (∫ x, F (x, y) ∂μ₀) ∂μ₀ =
          (π / cosh (π * μ)) * uTransformFun (φ : ℝ → ℝ) μ := by
        rw [uTransformFun_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hpull : (∫ x in Ioo (0 : ℝ) 1, F (x, y)) =
            (φ : ℝ → ℝ) y * ∫ x in Ioo (0 : ℝ) 1, carlemanUnitEigenfun x μ / (y + x) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          dsimp only [F]; rw [add_comm x y]; ring
        change ∫ x in Ioo (0 : ℝ) 1, F (x, y) =
          (π / cosh (π * μ)) * ((φ : ℝ → ℝ) y * carlemanUnitEigenfun y μ)
        rw [hpull, integral_Ioo_carlemanUnitEigenfun_div_add hy.1 hy.2.le μ]; ring
      have hfub := (integral_prod F hF_int).symm.trans
        ((integral_prod_symm F hF_int).trans hrhs)
      rwa [hlhs] at hfub
  rw [hKφ_eq_toLp, hφ_toLp]
  apply Lp.ext
  filter_upwards [uTransformEquiv_toLp_ae_eq hh_meas (div_nonneg hBφ0 ha0.le) hh_bdd,
    Lp.coeFn_mulOp carlemanSpectralSymbol (uTransformEquiv (hφ_mem.toLp (φ : ℝ → ℝ))),
    coeFn_carlemanSpectralSymbol,
    uTransformEquiv_toLp_ae_eq φ.contDiff.continuous.aestronglyMeasurable
      hBφ0 (fun y _ ↦ hφ_bdd y)] with μ h1 h2 hsym h3
  rw [h1, h2, smul_eq_mul, hsym, h3, hu_h μ]

/-- **Spectral diagonalization of the finite Carleman operator**: for every `u ∈ L²(0, 1)`,
`uTransformEquiv (carlemanCLM u) = Lp.mulOp carlemanSpectralSymbol (uTransformEquiv u)`. -/
@[simp]
theorem uTransformEquiv_carlemanCLM_apply
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    uTransformEquiv (carlemanCLM u) =
      Lp.mulOp carlemanSpectralSymbol (uTransformEquiv u) := by
  let L₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 mehlerMeasure :=
    uTransformEquiv.toLinearIsometry.toContinuousLinearMap ∘L carlemanCLM
  let L₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 mehlerMeasure :=
    (Lp.mulOp carlemanSpectralSymbol) ∘L uTransformEquiv.toLinearIsometry.toContinuousLinearMap
  have heq : (L₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) → Lp ℝ 2 mehlerMeasure) = L₂ :=
    (denseRange_ambientToLp_restrict isOpen_Ioo).equalizer L₁.continuous L₂.continuous
      (funext fun φ ↦ uTransformEquiv_carlemanCLM_ambientToLp φ)
  exact congrFun heq u

/-- Pointwise spectral action of `carlemanCLM`: `uTransformEquiv (carlemanCLM u)` agrees
`mehlerMeasure`-almost everywhere with `μ ↦ (π / cosh (π * μ)) * (uTransformEquiv u) μ`. -/
theorem coeFn_uTransformEquiv_carlemanCLM
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⇑(uTransformEquiv (carlemanCLM u)) =ᵐ[mehlerMeasure]
      fun μ : ℝ ↦ (π / cosh (π * μ)) * (uTransformEquiv u) μ := by
  rw [uTransformEquiv_carlemanCLM_apply]
  filter_upwards [Lp.coeFn_mulOp carlemanSpectralSymbol (uTransformEquiv u),
    coeFn_carlemanSpectralSymbol] with μ h1 h2
  rw [h1, smul_eq_mul, h2]

/-- Operator-level unitary equivalence between `carlemanCLM` on `L²(0, 1)` and the bounded
multiplication operator `Lp.mulOp carlemanSpectralSymbol` on `L²(mehlerMeasure)`. -/
theorem uTransformEquiv_carlemanCLM :
    uTransformEquiv.toLinearIsometry.toContinuousLinearMap ∘L carlemanCLM ∘L
      uTransformEquiv.symm.toLinearIsometry.toContinuousLinearMap =
      Lp.mulOp (E := ℝ) (p := 2) carlemanSpectralSymbol := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change uTransformEquiv (carlemanCLM (uTransformEquiv.symm w)) =
    Lp.mulOp carlemanSpectralSymbol w
  rw [uTransformEquiv_carlemanCLM_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Symmetry of `carlemanCLM` on `L²(0, 1)`. -/
private lemma isSymmetric_carlemanCLM : carlemanCLM.IsSymmetric := by
  intro u v
  change ⟪carlemanCLM u, v⟫_ℝ = ⟪u, carlemanCLM v⟫_ℝ
  rw [← inner_uTransformEquiv (carlemanCLM u) v, ← inner_uTransformEquiv u (carlemanCLM v),
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_uTransformEquiv_carlemanCLM u,
    coeFn_uTransformEquiv_carlemanCLM v] with μ hu hv
  rw [real_inner_eq_re_inner, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.inner_apply,
    conj_trivial, conj_trivial, RCLike.re_to_real, RCLike.re_to_real, hu, hv]
  ring

/-- Self-adjointness of the bounded finite Carleman operator on `L²(0, 1)`. -/
theorem isSelfAdjoint_carlemanCLM : IsSelfAdjoint carlemanCLM :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr isSymmetric_carlemanCLM

/-- Nonnegativity of the quadratic form `⟪carlemanCLM u, u⟫_ℝ` for every `u ∈ L²(0, 1)`. -/
theorem inner_carlemanCLM_nonneg (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    0 ≤ ⟪carlemanCLM u, u⟫_ℝ := by
  rw [← inner_uTransformEquiv (carlemanCLM u) u, L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_uTransformEquiv_carlemanCLM u] with μ hμ
  dsimp only [Pi.zero_apply]
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hμ]
  have hpos : 0 < π / cosh (π * μ) := div_pos pi_pos (cosh_pos (π * μ))
  nlinarith [sq_nonneg ((uTransformEquiv u) μ)]

/-- Positivity (`ContinuousLinearMap.IsPositive`) of the bounded finite Carleman operator on
`L²(0, 1)`. -/
theorem isPositive_carlemanCLM : carlemanCLM.IsPositive :=
  (ContinuousLinearMap.isPositive_iff carlemanCLM).mpr
    ⟨isSymmetric_carlemanCLM, inner_carlemanCLM_nonneg⟩

/-- Injectivity of `carlemanCLM` on `L²(0, 1)`, proved from strict positivity of its spectral
symbol `π / cosh (π * μ)`. -/
theorem carlemanCLM_injective : Function.Injective carlemanCLM := by
  intro u v huv
  have hdiff : carlemanCLM (u - v) = 0 := by rw [map_sub, huv, sub_self]
  suffices h0 : u - v = 0 by exact sub_eq_zero.mp h0
  apply uTransformEquiv.injective
  rw [map_zero]
  apply Lp.ext
  have hspec : ⇑(uTransformEquiv (carlemanCLM (u - v))) =ᵐ[mehlerMeasure]
      (0 : Lp ℝ 2 mehlerMeasure) := by rw [hdiff, map_zero]
  filter_upwards [coeFn_uTransformEquiv_carlemanCLM (u - v), hspec,
    Lp.coeFn_zero ℝ 2 mehlerMeasure] with μ h1 h2 hz
  rw [hz] at h2 ⊢
  rw [h1] at h2
  exact (mul_eq_zero.mp h2).resolve_left (div_pos pi_pos (cosh_pos (π * μ))).ne'

/-- Non-vacuity witness: `carlemanCLM` is a nonzero bounded operator on `L²(0, 1)`. -/
theorem carlemanCLM_ne_zero : carlemanCLM ≠ 0 := by
  intro hzero
  have hmul : Lp.mulOp (E := ℝ) (p := 2) carlemanSpectralSymbol = 0 := by
    rw [← uTransformEquiv_carlemanCLM, hzero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  have hsym0 : carlemanSpectralSymbol = 0 :=
    (Lp.mulOp_eq_zero_iff (E := ℝ) (p := 2) carlemanSpectralSymbol).mp hmul
  have hae : ∀ᵐ μ ∂(volume.restrict (Ioi 0)).withDensity mehlerWeight,
      π / cosh (π * μ) = 0 := by
    filter_upwards [coeFn_carlemanSpectralSymbol,
      hsym0 ▸ Lp.coeFn_zero ℝ ∞ mehlerMeasure] with μ h1 h2
    exact h1.symm.trans h2
  rw [ae_withDensity_iff measurable_mehlerWeight] at hae
  have hnull : (volume.restrict (Ioi (0 : ℝ))) (Ioo 1 2) = 0 := by
    refine measure_mono_null (fun μ (hμ : μ ∈ Ioo (1 : ℝ) 2) ↦ ?_) (ae_iff.mp hae)
    have hμ0 : 0 < μ := zero_lt_one.trans hμ.1
    simp only [Set.mem_ofPred_eq, not_forall, exists_prop]
    refine ⟨?_, (div_pos pi_pos (cosh_pos (π * μ))).ne'⟩
    rw [mehlerWeight_def, ne_eq, ENNReal.ofReal_eq_zero, not_le, tanh_eq_sinh_div_cosh]
    exact mul_pos hμ0 (div_pos (sinh_pos_iff.mpr (mul_pos pi_pos hμ0)) (cosh_pos _))
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)),
    Real.volume_Ioo] at hnull
  norm_num at hnull

end MeasureTheory
