module

public import PaperLib.Analysis.PDE.SchrodingerPotential.GammaNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Parametric Gamma-Norm Conservation and Sensitivity Energy Estimates

Differentiation under the parameter integral for Hilbert-space and $L^2(\mu_x)$-valued curves,
$\Gamma$-norm conservation along evolutions with symmetric generators, the $O(\varepsilon^{-1})$
sensitivity derivative identity and chain-rule norm-derivative bound, the unconditional
$\delta$-regularized integrated energy estimate for inhomogeneous semiclassical evolutions
$i\varepsilon\,\partial_t \psi^1 = H_z \psi^1 + f$, and concrete semiclassical conservation and
sensitivity witnesses. All results are proved under standard Lean axioms.

## Main declarations

* `PDE.hasDerivAt_integral_norm_sq`, `PDE.integral_norm_sq_eq_of_re_inner_eq_zero`,
  `PDE.hasDerivAt_lpGammaNormSq_zero`, `PDE.lpGammaNorm_eq_of_re_inner_eq_zero`:
  differentiation under the parameter integral and $\Gamma$-norm conservation along symmetric
  evolutions.
* `PDE.ofReal_sensitivity_deriv_eq_integral_sub`, `PDE.sensitivity_deriv_le_two_div_mul_sqrt`,
  `PDE.hasDerivAt_lpGammaNormSq_sensitivity`, `PDE.hasDerivAt_lpGammaNormSq_sensitivity_le`,
  `PDE.hasDerivAt_lpGammaNorm_sensitivity_le`: sensitivity derivative identities and upper bounds
  for squared and unsquared $\Gamma$-norms.
* `PDE.sqrt_le_sqrt_add_div_integral_of_hasDerivAt`, `PDE.lpGammaNorm_le_sensitivity`,
  `PDE.lpGammaNorm_le_sensitivity_const`: $\delta$-regularized $O(\varepsilon^{-1})$ integrated
  sensitivity energy estimates without division by zero.
* `PDE.witness_semiclassical_conservation`, `PDE.witness_semiclassical_sensitivity`: explicit
  semiclassical conservation and sensitivity witnesses on $[0, 1] \times [-1, 1]$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace PDE

/-! ### Part 1: Differentiation under the Parameter Integral and Conservation -/

section EnergyEstimates

private lemma two_re_inner_complex_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : ℝ → H} {φ' : H} {t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) (2 * (⟪φ t, φ'⟫_ℂ).re) t := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  simpa [real_inner_eq_re_inner] using HasDerivAt.norm_sq hφ

private lemma aestronglyMeasurable_deriv_of_hasDerivAt {Z H : Type*} [MeasurableSpace Z]
    {μz : Measure Z} [NormedAddCommGroup H] [NormedSpace ℝ H] {ψ : ℝ → Z → H} {dψ : Z → H}
    {s₀ : Set ℝ} {t : ℝ} (hs₀ : s₀ ∈ 𝓝 t) (hψ_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ s) μz)
    (hdiff : ∀ᵐ z ∂μz, HasDerivAt (fun s ↦ ψ s z) (dψ z) t) : AEStronglyMeasurable dψ μz := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs₀
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < δ := by push_cast; exact hN
  have hstep (n : ℕ) : t + (1 / ((n + N + 1 : ℕ) : ℝ)) ∈ s₀ := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (div_pos one_pos (by positivity))]
    have hle : (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      gcongr; exact Nat.le_add_left N n
    exact hle.trans_lt hN'
  have hseq (n : ℕ) : AEStronglyMeasurable (fun z ↦ (((n + N + 1 : ℕ) : ℝ)) •
      (ψ (t + 1 / ((n + N + 1 : ℕ) : ℝ)) z - ψ t z)) μz :=
    ((hψ_meas _ (hstep n)).sub (hψ_meas t (mem_of_mem_nhds hs₀))).const_smul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq (hdiff.mono fun z hz ↦ ?_)
  have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with h hh; simpa using hh
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (ψ (t + h) z - ψ t z)) (𝓝[≠] 0) (𝓝 (dψ z)) := by
    refine (hz.tendsto_slope.comp hadd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope, vsub_eq_sub, add_sub_cancel_left]
  have hrec : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat N)).congr fun n ↦ by
        simp only [Function.comp_apply]; push_cast; ring
    · exact Filter.Eventually.of_forall fun n ↦ ne_of_gt (div_pos one_pos (by positivity))
  exact (hslope.comp hrec).congr fun n ↦ by simp [Function.comp_apply]

private lemma re_inner_sensitivity_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ε : ℝ} (hε : 0 < ε) {u du f : H}
    (hpde : (⟪((ε : ℂ) * Complex.I) • du - f, u⟫_ℂ).im = 0) :
    2 * (⟪u, du⟫_ℂ).re = (2 / ε) * (⟪u, f⟫_ℂ).im := by
  have him : (⟪u, ((ε : ℂ) * Complex.I) • du - f⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm, Complex.conj_im, hpde, neg_zero]
  rw [inner_sub_right, inner_smul_right, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
  have hre : ε * (⟪u, du⟫_ℂ).re = (⟪u, f⟫_ℂ).im := by linarith
  have hε0 : ε ≠ 0 := hε.ne'
  calc 2 * (⟪u, du⟫_ℂ).re = (2 / ε) * (ε * (⟪u, du⟫_ℂ).re) := by field_simp
    _ = (2 / ε) * (⟪u, f⟫_ℂ).im := by rw [hre]

private lemma norm_sq_le_add_mul_bound_of_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ dφ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn φ (Set.Icc 0 T)) (hdiff : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (dφ t) t)
    {B : ℝ} (hB : ∀ t ∈ Set.Ioo 0 T, ‖2 * (⟪φ t, dφ t⟫_ℂ).re‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T, ‖φ t‖ ^ 2 ≤ ‖φ 0‖ ^ 2 + T * max B 0 := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith [mul_nonneg hT (le_max_right B 0)]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ‖φ s‖ ^ 2)
    (fun s ↦ 2 * (⟪φ s, dφ s⟫_ℂ).re) ht0 ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).norm.pow 2)
    fun s hs ↦ two_re_inner_complex_hasDerivAt (hdiff s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hc_le := (hB c ⟨hc.1, hc.2.trans_le ht.2⟩).trans (le_max_left B 0)
  have hsub : ‖φ t‖ ^ 2 - ‖φ 0‖ ^ 2 = (2 * (⟪φ c, dφ c⟫_ℂ).re) * (t - 0) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr ht0.ne')]
  have hle : (2 * (⟪φ c, dφ c⟫_ℂ).re) * t ≤ max B 0 * T :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc_le) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (le_max_right B 0))
  linarith

variable {Z H : Type*} [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Differentiation of the parametric $L^2$ norm squared under the integral sign:** if
`s ↦ ψ s z` is differentiable on `s₀ ∈ 𝓝 t` with dominated derivative, then
`s ↦ ∫ z, ‖ψ s z‖ ^ 2 ∂μz` has derivative `∫ z, 2 * (⟪ψ t z, dψ t z⟫_ℂ).re ∂μz` at `t`. -/
theorem hasDerivAt_integral_norm_sq {μz : Measure Z} {ψ dψ : ℝ → Z → H} {s₀ : Set ℝ} {t : ℝ}
    (hs₀ : s₀ ∈ 𝓝 t) (hψ_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ s) μz)
    (hψ_int : Integrable (fun z ↦ ‖ψ t z‖ ^ 2) μz) {bound : Z → ℝ}
    (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ s ∈ s₀, ‖2 * (⟪ψ s z, dψ s z⟫_ℂ).re‖ ≤ bound z)
    (hdiff : ∀ᵐ z ∂μz, ∀ s ∈ s₀, HasDerivAt (fun r ↦ ψ r z) (dψ s z) s) :
    Integrable (fun z ↦ 2 * (⟪ψ t z, dψ t z⟫_ℂ).re) μz ∧
      HasDerivAt (fun s ↦ ∫ z, ‖ψ s z‖ ^ 2 ∂μz)
        (∫ z, 2 * (⟪ψ t z, dψ t z⟫_ℂ).re ∂μz) t := by
  have hdψ_meas : AEStronglyMeasurable (dψ t) μz :=
    aestronglyMeasurable_deriv_of_hasDerivAt hs₀ hψ_meas
      (hdiff.mono fun z hz ↦ hz t (mem_of_mem_nhds hs₀))
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun z ↦ ‖ψ s z‖ ^ 2) μz := by
    filter_upwards [hs₀] with s hs; exact (hψ_meas s hs).norm.pow 2
  have hF'_meas : AEStronglyMeasurable (fun z ↦ 2 * (⟪ψ t z, dψ t z⟫_ℂ).re) μz :=
    (Complex.reCLM.continuous.comp_aestronglyMeasurable
      ((hψ_meas t (mem_of_mem_nhds hs₀)).inner hdψ_meas)).const_mul 2
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀ hF_meas hψ_int hF'_meas hbound
    hbound_int (hdiff.mono fun z hz s hs ↦ two_re_inner_complex_hasDerivAt (hz s hs))

/-- **Parametric $L^2$ conservation on `[0, T]`:** if `t ↦ ψ t z` is continuous on `[0, T]`,
differentiable on `(0, T)`, and `(⟪dψ t z, ψ t z⟫_ℂ).re = 0` a.e., then
`∫ z, ‖ψ t z‖ ^ 2 ∂μz = ∫ z, ‖ψ 0 z‖ ^ 2 ∂μz` for all `t ∈ [0, T]`. -/
theorem integral_norm_sq_eq_of_re_inner_eq_zero {μz : Measure Z} {ψ dψ : ℝ → Z → H} {T : ℝ}
    (hcont : ∀ᵐ z ∂μz, ContinuousOn (fun t ↦ ψ t z) (Set.Icc 0 T))
    (hdiff : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ ψ s z) (dψ t z) t)
    (horth : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, (⟪dψ t z, ψ t z⟫_ℂ).re = 0) :
    ∀ t ∈ Set.Icc 0 T, ∫ z, ‖ψ t z‖ ^ 2 ∂μz = ∫ z, ‖ψ 0 z‖ ^ 2 ∂μz := by
  intro t ht
  refine integral_congr_ae ?_
  filter_upwards [hcont, hdiff, horth] with z hzcont hzdiff hzorth
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  have hcsq : ContinuousOn (fun s ↦ ‖ψ s z‖ ^ 2) (Set.Icc 0 t) :=
    (hzcont.mono (Set.Icc_subset_Icc_right ht.2)).norm.pow 2
  have hd0 : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ ‖ψ r z‖ ^ 2) 0 s := fun s hs ↦ by
    have hd := two_re_inner_complex_hasDerivAt (hzdiff s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hre0 : (⟪ψ s z, dψ s z⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm, Complex.conj_re, hzorth s ⟨hs.1, hs.2.trans_le ht.2⟩]
    simpa [hre0] using hd
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ‖ψ s z‖ ^ 2) (fun _ ↦ 0)
    ht0 hcsq hd0
  linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht0.ne')]

/-- Complex symmetric-difference form of the sensitivity energy derivative identity for
`MemLp` slices `ψ1_t` and `f_t`. -/
theorem ofReal_sensitivity_deriv_eq_integral_sub {μz : Measure Z} {ε : ℝ} (hε : 0 < ε)
    {ψ1_t f_t : Z → H} (hψ1 : MemLp ψ1_t 2 μz) (hf : MemLp f_t 2 μz) :
    (((2 / ε) * ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz : ℝ) : ℂ) =
      ∫ z, ((Complex.I * (ε : ℂ))⁻¹ * ⟪ψ1_t z, f_t z⟫_ℂ -
        (Complex.I * (ε : ℂ))⁻¹ * ⟪f_t z, ψ1_t z⟫_ℂ) ∂μz := by
  have hint1 : Integrable (fun z ↦ ⟪ψ1_t z, f_t z⟫_ℂ) μz := hψ1.integrable_inner hf
  have hpt : ∀ z, (Complex.I * (ε : ℂ))⁻¹ * ⟪ψ1_t z, f_t z⟫_ℂ -
      (Complex.I * (ε : ℂ))⁻¹ * ⟪f_t z, ψ1_t z⟫_ℂ =
      (((2 / ε) * (⟪ψ1_t z, f_t z⟫_ℂ).im : ℝ) : ℂ) := fun z ↦ by
    have hconj : ⟪f_t z, ψ1_t z⟫_ℂ = starRingEnd ℂ ⟪ψ1_t z, f_t z⟫_ℂ :=
      (inner_conj_symm (f_t z) (ψ1_t z)).symm
    have hsub : ⟪ψ1_t z, f_t z⟫_ℂ - starRingEnd ℂ ⟪ψ1_t z, f_t z⟫_ℂ =
        (2 * (⟪ψ1_t z, f_t z⟫_ℂ).im : ℝ) * Complex.I := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.conj_re, sub_self, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul]
      · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        ring
    rw [hconj, ← mul_sub, hsub]
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast; field_simp [Complex.I_ne_zero, hε0]
  simp_rw [hpt]
  have hint_im : Integrable (fun z ↦ (2 / ε) * (⟪ψ1_t z, f_t z⟫_ℂ).im) μz :=
    (Complex.imCLM.integrable_comp hint1).const_mul (2 / ε)
  rw [← integral_const_mul, ← Complex.ofRealCLM_apply]
  exact (Complex.ofRealCLM.integral_comp_comm hint_im).symm

/-- Upper bound on the sensitivity derivative in terms of `L²(μz)` norms. -/
theorem sensitivity_deriv_le_two_div_mul_sqrt {μz : Measure Z} {ε : ℝ} (hε : 0 < ε)
    {ψ1_t f_t : Z → H} (hψ1 : MemLp ψ1_t 2 μz) (hf : MemLp f_t 2 μz) :
    (2 / ε) * ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz ≤
      (2 / ε) * √(∫ z, ‖f_t z‖ ^ 2 ∂μz) * √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz) := by
  have hint : Integrable (fun z ↦ ⟪ψ1_t z, f_t z⟫_ℂ) μz := hψ1.integrable_inner hf
  have him : ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz = (∫ z, ⟪ψ1_t z, f_t z⟫_ℂ ∂μz).im :=
    Complex.imCLM.integral_comp_comm hint
  have hle : ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz ≤
      √(∫ z, ‖f_t z‖ ^ 2 ∂μz) * √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz) := calc
    ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz ≤ |(∫ z, ⟪ψ1_t z, f_t z⟫_ℂ ∂μz).im| := by
      rw [him]; exact le_abs_self _
    _ ≤ ‖∫ z, ⟪ψ1_t z, f_t z⟫_ℂ ∂μz‖ := Complex.abs_im_le_norm _
    _ ≤ √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz) * √(∫ z, ‖f_t z‖ ^ 2 ∂μz) :=
      norm_integral_inner_le_sqrt_integral_sq_mul hψ1 hf
    _ = √(∫ z, ‖f_t z‖ ^ 2 ∂μz) * √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz) := mul_comm _ _
  calc (2 / ε) * ∫ z, (⟪ψ1_t z, f_t z⟫_ℂ).im ∂μz
      ≤ (2 / ε) * (√(∫ z, ‖f_t z‖ ^ 2 ∂μz) * √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / ε) * √(∫ z, ‖f_t z‖ ^ 2 ∂μz) * √(∫ z, ‖ψ1_t z‖ ^ 2 ∂μz) := (mul_assoc _ _ _).symm

/-- **$\delta$-regularized integrated energy inequality (no division by zero):** if `E ≥ 0` is
continuous on `[0, T]` with derivative `E' s ≤ (2 / ε) * φ s * √(E s)` on `(0, T)` for
integrable `φ ≥ 0` on `[0, T]` and `ε > 0`, then
`√(E t) ≤ √(E 0) + (1 / ε) * ∫ s in 0..t, φ s` for all `t ∈ [0, T]`. -/
theorem sqrt_le_sqrt_add_div_integral_of_hasDerivAt {E E' φ : ℝ → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hE_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (E' t) t)
    (hφ_nonneg : ∀ t ∈ Set.Ioo 0 T, 0 ≤ φ t) (hφ_int : IntegrableOn φ (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Ioo 0 T, E' t ≤ (2 / ε) * φ t * √(E t)) :
    ∀ t ∈ Set.Icc 0 T, √(E t) ≤ √(E 0) + (1 / ε) * ∫ s in 0..t, φ s := by
  intro t ht
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let G : ℝ → ℝ := fun s ↦ √(E s + δ ^ 2)
  have hG_pos : ∀ s ∈ Set.Icc 0 t, 0 < G s := fun s hs ↦ Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (hE_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) (sq_pos_of_pos hδ))
  have hG_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt G (E' s / (2 * G s)) (Set.Ioi s) s :=
    fun s hs ↦ ((hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).add_const (δ ^ 2) |>.sqrt
      (Real.sqrt_pos.mp (hG_pos s ⟨hs.1.le, hs.2.le⟩)).ne').hasDerivWithinAt
  have hG'_le : ∀ s ∈ Set.Ioo 0 t, E' s / (2 * G s) ≤ (1 / ε) * φ s := fun s hs ↦ by
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hGs_pos : 0 < G s := hG_pos s ⟨hs.1.le, hs.2.le⟩
    have hnum : E' s ≤ (2 / ε) * φ s * G s := (hbound s hsT).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))
        (mul_nonneg (by positivity) (hφ_nonneg s hsT)))
    rw [div_le_iff₀ (by positivity)]
    exact hnum.trans_eq (by ring)
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1
    (((hE_cont.mono (Set.Icc_subset_Icc_right ht.2)).fun_add continuousOn_const).sqrt) hG_deriv
    ((hφ_int.mono_set (Set.Icc_subset_Icc_right ht.2)).const_mul (1 / ε)) hG'_le
  rw [intervalIntegral.integral_const_mul] at hFTC
  have ht_le : √(E t) ≤ G t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have h0_le : G 0 ≤ √(E 0) + δ :=
    (Real.sqrt_add_le_add_sqrt _ _).trans_eq (by rw [Real.sqrt_sq hδ.le])
  linarith

/-! ### Part 2: Specializations to `Z → Lp ℂ 2 μx` and `lpGammaNorm` -/

variable {X : Type*} [MeasurableSpace X]

/-- **$\Gamma$-norm derivative zero for `Z → Lp ℂ 2 μx`:** if `s ↦ ψ s z` is differentiable on
`s₀ ∈ 𝓝 t` with `(⟪dψ t z, ψ t z⟫_ℂ).re = 0` for `μz`-a.e. `z`, then
`s ↦ lpGammaNormSq μx μz (ψ s)` has derivative `0` at `t`. -/
theorem hasDerivAt_lpGammaNormSq_zero (μx : Measure X) {μz : Measure Z}
    {ψ dψ : ℝ → Z → Lp ℂ 2 μx} {s₀ : Set ℝ} {t : ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    (hψ_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ s) μz)
    (hψ_int : Integrable (fun z ↦ ‖ψ t z‖ ^ 2) μz) {bound : Z → ℝ}
    (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ s ∈ s₀, ‖2 * (⟪ψ s z, dψ s z⟫_ℂ).re‖ ≤ bound z)
    (hdiff : ∀ᵐ z ∂μz, ∀ s ∈ s₀, HasDerivAt (fun r ↦ ψ r z) (dψ s z) s)
    (horth : ∀ᵐ z ∂μz, (⟪dψ t z, ψ t z⟫_ℂ).re = 0) :
    HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ s)) 0 t := by
  have hres := (hasDerivAt_integral_norm_sq hs₀ hψ_meas hψ_int hbound_int hbound hdiff).2
  have hint0 : ∫ z, 2 * (⟪ψ t z, dψ t z⟫_ℂ).re ∂μz = 0 := by
    refine integral_eq_zero_of_ae (horth.mono fun z hz ↦ ?_)
    have : (⟪ψ t z, dψ t z⟫_ℂ).re = 0 := by rw [← inner_conj_symm, Complex.conj_re, hz]
    simp [this]
  rw [hint0] at hres
  have hfun : (fun s ↦ lpGammaNormSq μx μz (ψ s)) = fun s ↦ ∫ z, ‖ψ s z‖ ^ 2 ∂μz :=
    funext fun s ↦ lpGammaNormSq_def μx μz (ψ s)
  rwa [hfun]

/-- Conservation of `lpGammaNorm` on `[0, T]` when `(⟪dψ t z, ψ t z⟫_ℂ).re = 0` a.e. -/
theorem lpGammaNorm_eq_of_re_inner_eq_zero (μx : Measure X) {μz : Measure Z}
    {ψ dψ : ℝ → Z → Lp ℂ 2 μx} {T : ℝ}
    (hcont : ∀ᵐ z ∂μz, ContinuousOn (fun t ↦ ψ t z) (Set.Icc 0 T))
    (hdiff : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ ψ s z) (dψ t z) t)
    (horth : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, (⟪dψ t z, ψ t z⟫_ℂ).re = 0) :
    ∀ t ∈ Set.Icc 0 T, lpGammaNorm μx μz (ψ t) = lpGammaNorm μx μz (ψ 0) := fun t ht ↦ by
  rw [lpGammaNorm_def, lpGammaNormSq_def,
    integral_norm_sq_eq_of_re_inner_eq_zero hcont hdiff horth t ht, lpGammaNorm_def,
    lpGammaNormSq_def]

/-- **Sensitivity energy derivative identity on `Lp ℂ 2 μx`:** for `ε > 0` and
`iε ∂_t ψ1 = H_z ψ1 + f` with symmetric `H_z`,
`(d/dt) lpGammaNormSq μx μz (ψ1 t) = (2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz =`
`-(2 / ε) * ∫ z, (⟪f t z, ψ1 t z⟫_ℂ).im ∂μz`. -/
theorem hasDerivAt_lpGammaNormSq_sensitivity (μx : Measure X) {μz : Measure Z} {ε : ℝ}
    (hε : 0 < ε) {ψ1 dψ1 f : ℝ → Z → Lp ℂ 2 μx} {s₀ : Set ℝ} {t : ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    (hψ1_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ1 s) μz)
    (hψ1_int : Integrable (fun z ↦ ‖ψ1 t z‖ ^ 2) μz) {bound : Z → ℝ}
    (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ s ∈ s₀, ‖2 * (⟪ψ1 s z, dψ1 s z⟫_ℂ).re‖ ≤ bound z)
    (hdiff : ∀ᵐ z ∂μz, ∀ s ∈ s₀, HasDerivAt (fun r ↦ ψ1 r z) (dψ1 s z) s)
    (hpde : ∀ᵐ z ∂μz, (⟪((ε : ℂ) * Complex.I) • dψ1 t z - f t z, ψ1 t z⟫_ℂ).im = 0) :
    HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ1 s))
        ((2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz) t ∧
      (2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz =
        -(2 / ε) * ∫ z, (⟪f t z, ψ1 t z⟫_ℂ).im ∂μz := by
  have hmain := (hasDerivAt_integral_norm_sq hs₀ hψ1_meas hψ1_int hbound_int hbound hdiff).2
  have heq : ∫ z, 2 * (⟪ψ1 t z, dψ1 t z⟫_ℂ).re ∂μz =
      (2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hpde.mono fun z hz ↦ re_inner_sensitivity_identity hε hz)
  have hswap : (2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz =
      -(2 / ε) * ∫ z, (⟪f t z, ψ1 t z⟫_ℂ).im ∂μz := by
    have him : (fun z ↦ (⟪ψ1 t z, f t z⟫_ℂ).im) = fun z ↦ -(⟪f t z, ψ1 t z⟫_ℂ).im := by
      ext z; rw [← inner_conj_symm, Complex.conj_im]
    rw [him, integral_neg]; ring
  rw [heq] at hmain
  have hfun : (fun s ↦ lpGammaNormSq μx μz (ψ1 s)) = fun s ↦ ∫ z, ‖ψ1 s z‖ ^ 2 ∂μz :=
    funext fun s ↦ lpGammaNormSq_def μx μz (ψ1 s)
  rw [hfun]
  exact ⟨hmain, hswap⟩

/-- Sensitivity derivative upper bound on `Lp ℂ 2 μx`: for any measure `μz`, the sensitivity
derivative is at most `(2 / ε) * lpGammaNorm μx μz (f t) * lpGammaNorm μx μz (ψ1 t)`. -/
theorem hasDerivAt_lpGammaNormSq_sensitivity_le (μx : Measure X) {μz : Measure Z} {ε : ℝ}
    (hε : 0 < ε) {ψ1 dψ1 f : ℝ → Z → Lp ℂ 2 μx} {s₀ : Set ℝ} {t : ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    (hψ1_mem : MemLp (ψ1 t) 2 μz) (hf_mem : MemLp (f t) 2 μz)
    (hψ1_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ1 s) μz) {bound : Z → ℝ}
    (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ s ∈ s₀, ‖2 * (⟪ψ1 s z, dψ1 s z⟫_ℂ).re‖ ≤ bound z)
    (hdiff : ∀ᵐ z ∂μz, ∀ s ∈ s₀, HasDerivAt (fun r ↦ ψ1 r z) (dψ1 s z) s)
    (hpde : ∀ᵐ z ∂μz, (⟪((ε : ℂ) * Complex.I) • dψ1 t z - f t z, ψ1 t z⟫_ℂ).im = 0) :
    ∃ D : ℝ, HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ1 s)) D t ∧
      D ≤ (2 / ε) * lpGammaNorm μx μz (f t) * lpGammaNorm μx μz (ψ1 t) := by
  refine ⟨(2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz,
    (hasDerivAt_lpGammaNormSq_sensitivity μx hε hs₀ hψ1_meas
      ((memLp_two_iff_integrable_sq_norm hψ1_mem.aestronglyMeasurable).1 hψ1_mem) hbound_int
      hbound hdiff hpde).1, ?_⟩
  rw [lpGammaNorm_def, lpGammaNormSq_def, lpGammaNorm_def, lpGammaNormSq_def]
  exact sensitivity_deriv_le_two_div_mul_sqrt hε hψ1_mem hf_mem

/-- **Chain-rule $\Gamma$-norm sensitivity derivative bound on `Lp ℂ 2 μx`:** at any time `t`
where `lpGammaNorm μx μz (ψ1 t) ≠ 0`, `s ↦ lpGammaNorm μx μz (ψ1 s)` has a derivative `d` at
`t` satisfying `d ≤ ε⁻¹ * lpGammaNorm μx μz (f t)`. -/
theorem hasDerivAt_lpGammaNorm_sensitivity_le (μx : Measure X) {μz : Measure Z} {ε : ℝ}
    (hε : 0 < ε) {ψ1 dψ1 f : ℝ → Z → Lp ℂ 2 μx} {s₀ : Set ℝ} {t : ℝ} (hs₀ : s₀ ∈ 𝓝 t)
    (hψ1_mem : MemLp (ψ1 t) 2 μz) (hf_mem : MemLp (f t) 2 μz)
    (hψ1_meas : ∀ s ∈ s₀, AEStronglyMeasurable (ψ1 s) μz) {bound : Z → ℝ}
    (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ s ∈ s₀, ‖2 * (⟪ψ1 s z, dψ1 s z⟫_ℂ).re‖ ≤ bound z)
    (hdiff : ∀ᵐ z ∂μz, ∀ s ∈ s₀, HasDerivAt (fun r ↦ ψ1 r z) (dψ1 s z) s)
    (hpde : ∀ᵐ z ∂μz, (⟪((ε : ℂ) * Complex.I) • dψ1 t z - f t z, ψ1 t z⟫_ℂ).im = 0)
    (hpos : lpGammaNorm μx μz (ψ1 t) ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ lpGammaNorm μx μz (ψ1 s)) d t ∧
      d ≤ ε⁻¹ * lpGammaNorm μx μz (f t) := by
  obtain ⟨D, hD, hD_le⟩ := hasDerivAt_lpGammaNormSq_sensitivity_le μx hε hs₀ hψ1_mem hf_mem
    hψ1_meas hbound_int hbound hdiff hpde
  have hsq_ne : lpGammaNormSq μx μz (ψ1 t) ≠ 0 := fun h0 ↦ hpos <| by
    rw [lpGammaNorm_def, h0, Real.sqrt_zero]
  have hnorm_pos : 0 < lpGammaNorm μx μz (ψ1 t) :=
    lt_of_le_of_ne (lpGammaNorm_nonneg μx μz (ψ1 t)) hpos.symm
  have hsqrt : HasDerivAt (fun s ↦ lpGammaNorm μx μz (ψ1 s))
      (D / (2 * lpGammaNorm μx μz (ψ1 t))) t := by
    have hfun : (fun s ↦ lpGammaNorm μx μz (ψ1 s)) = fun s ↦ √(lpGammaNormSq μx μz (ψ1 s)) :=
      funext fun s ↦ lpGammaNorm_def μx μz (ψ1 s)
    rw [hfun, lpGammaNorm_def]
    exact hD.sqrt hsq_ne
  refine ⟨D / (2 * lpGammaNorm μx μz (ψ1 t)), hsqrt, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact hD_le.trans_eq (by ring)

/-- **Integrated $O(\varepsilon^{-1})$ sensitivity bound on `Lp ℂ 2 μx`:**
`lpGammaNorm μx μz (ψ1 t) ≤ lpGammaNorm μx μz (ψ1 0)`
`+ (1 / ε) * ∫ s in 0..t, lpGammaNorm μx μz (f s)`. -/
theorem lpGammaNorm_le_sensitivity (μx : Measure X) {μz : Measure Z} {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) {ψ1 dψ1 f : ℝ → Z → Lp ℂ 2 μx}
    (hψ1_meas : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (ψ1 t) μz) (hψ1_0 : MemLp (ψ1 0) 2 μz)
    (hψ1_cont : ∀ᵐ z ∂μz, ContinuousOn (fun t ↦ ψ1 t z) (Set.Icc 0 T))
    (hdiff : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ ψ1 s z) (dψ1 t z) t)
    {bound : Z → ℝ} (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, ‖2 * (⟪ψ1 t z, dψ1 t z⟫_ℂ).re‖ ≤ bound z)
    (hpde : ∀ t ∈ Set.Ioo 0 T,
      ∀ᵐ z ∂μz, (⟪((ε : ℂ) * Complex.I) • dψ1 t z - f t z, ψ1 t z⟫_ℂ).im = 0)
    (hf_mem : ∀ t ∈ Set.Ioo 0 T, MemLp (f t) 2 μz)
    (hf_int : IntegrableOn (fun s ↦ lpGammaNorm μx μz (f s)) (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, lpGammaNorm μx μz (ψ1 t) ≤
      lpGammaNorm μx μz (ψ1 0) + (1 / ε) * ∫ s in 0..t, lpGammaNorm μx μz (f s) := by
  have hψ1_0_sq := (memLp_two_iff_integrable_sq_norm hψ1_0.aestronglyMeasurable).1 hψ1_0
  have hdom_int : Integrable (fun z ↦ ‖ψ1 0 z‖ ^ 2 + T * max (bound z) 0) μz :=
    hψ1_0_sq.add ((hbound_int.sup (integrable_zero Z ℝ μz)).const_mul T)
  have hpt_dom : ∀ᵐ z ∂μz, ∀ t ∈ Set.Icc 0 T,
      ‖ψ1 t z‖ ^ 2 ≤ ‖ψ1 0 z‖ ^ 2 + T * max (bound z) 0 := by
    filter_upwards [hψ1_cont, hdiff, hbound] with z hzcont hzdiff hzbound t ht
    exact norm_sq_le_add_mul_bound_of_hasDerivAt hT hzcont hzdiff hzbound t ht
  have hψ1_mem : ∀ t ∈ Set.Icc 0 T, MemLp (ψ1 t) 2 μz := fun t ht ↦
    (memLp_two_iff_integrable_sq_norm (hψ1_meas t ht)).2 (hdom_int.mono'
      ((hψ1_meas t ht).norm.pow 2) (hpt_dom.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz t ht))
  have hE_cont : ContinuousOn (fun t ↦ lpGammaNormSq μx μz (ψ1 t)) (Set.Icc 0 T) := by
    have hfun : (fun t ↦ lpGammaNormSq μx μz (ψ1 t)) = fun t ↦ ∫ z, ‖ψ1 t z‖ ^ 2 ∂μz :=
      funext fun t ↦ lpGammaNormSq_def μx μz (ψ1 t)
    rw [hfun]
    exact continuousOn_of_dominated (fun t ht ↦ (hψ1_meas t ht).norm.pow 2)
      (fun t ht ↦ hpt_dom.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz t ht)
      hdom_int (hψ1_cont.mono fun z hz ↦ hz.norm.pow 2)
  have hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ1 s))
      ((2 / ε) * ∫ z, (⟪ψ1 t z, f t z⟫_ℂ).im ∂μz) t := fun t ht ↦
    (hasDerivAt_lpGammaNormSq_sensitivity μx hε (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs ↦ hψ1_meas s (Set.Ioo_subset_Icc_self hs))
      ((memLp_two_iff_integrable_sq_norm (hψ1_meas t (Set.Ioo_subset_Icc_self ht))).1
        (hψ1_mem t (Set.Ioo_subset_Icc_self ht)))
      hbound_int hbound hdiff (hpde t ht)).1
  have hmain := sqrt_le_sqrt_add_div_integral_of_hasDerivAt hε
    (fun _ _ ↦ lpGammaNormSq_nonneg _ _ _) hE_cont hE_deriv (fun _ _ ↦ lpGammaNorm_nonneg _ _ _)
    hf_int fun t ht ↦ by
      rw [lpGammaNorm_def, lpGammaNormSq_def, lpGammaNormSq_def]
      exact sensitivity_deriv_le_two_div_mul_sqrt hε
        (hψ1_mem t (Set.Ioo_subset_Icc_self ht)) (hf_mem t ht)
  intro t ht
  rw [lpGammaNorm_def, lpGammaNorm_def]
  exact hmain t ht

/-- **Constant-forcing $O(\varepsilon^{-1})$ sensitivity bound on `Lp ℂ 2 μx`:**
when `lpGammaNorm μx μz (f s) ≤ M * C₀`,
`lpGammaNorm μx μz (ψ1 t) ≤ lpGammaNorm μx μz (ψ1 0) + M * C₀ * t / ε`. -/
theorem lpGammaNorm_le_sensitivity_const (μx : Measure X) {μz : Measure Z} {ε T M C₀ : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) {ψ1 dψ1 f : ℝ → Z → Lp ℂ 2 μx}
    (hψ1_meas : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (ψ1 t) μz) (hψ1_0 : MemLp (ψ1 0) 2 μz)
    (hψ1_cont : ∀ᵐ z ∂μz, ContinuousOn (fun t ↦ ψ1 t z) (Set.Icc 0 T))
    (hdiff : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ ψ1 s z) (dψ1 t z) t)
    {bound : Z → ℝ} (hbound_int : Integrable bound μz)
    (hbound : ∀ᵐ z ∂μz, ∀ t ∈ Set.Ioo 0 T, ‖2 * (⟪ψ1 t z, dψ1 t z⟫_ℂ).re‖ ≤ bound z)
    (hpde : ∀ t ∈ Set.Ioo 0 T,
      ∀ᵐ z ∂μz, (⟪((ε : ℂ) * Complex.I) • dψ1 t z - f t z, ψ1 t z⟫_ℂ).im = 0)
    (hf_mem : ∀ t ∈ Set.Ioo 0 T, MemLp (f t) 2 μz)
    (hf_int : IntegrableOn (fun s ↦ lpGammaNorm μx μz (f s)) (Set.Icc 0 T))
    (hf_bound : ∀ s ∈ Set.Icc 0 T, lpGammaNorm μx μz (f s) ≤ M * C₀) :
    ∀ t ∈ Set.Icc 0 T,
      lpGammaNorm μx μz (ψ1 t) ≤ lpGammaNorm μx μz (ψ1 0) + M * C₀ * t / ε := fun t ht ↦ by
  have h1 := lpGammaNorm_le_sensitivity μx hε hT hψ1_meas hψ1_0 hψ1_cont hdiff hbound_int hbound
    hpde hf_mem hf_int t ht
  have h2 : ∫ s in 0..t, lpGammaNorm μx μz (f s) ≤ ∫ _ in 0..t, (M * C₀) := by
    refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const fun s hs ↦
      hf_bound s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact hf_int.mono_set (Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have h3 : (1 / ε) * ∫ s in 0..t, lpGammaNorm μx μz (f s) ≤ M * C₀ * t / ε :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  linarith

end EnergyEstimates

/-! ### Part 3: Semiclassical Conservation and Sensitivity Witnesses -/

section Witnesses

private lemma norm_indicatorConstLp_Icc_zero_one :
    ‖indicatorConstLp (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) 2
      (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc (by simp) (1 : ℂ)‖ = 1 := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp

/-- Positive semiclassical conservation witness on `[0, 1] × [-1, 1]`:
`ψ t z = exp(i z t / ε) • ψ₀` has zero $\Gamma$-norm derivative and conserved
$\Gamma$-norm `1`. -/
theorem witness_semiclassical_conservation (ε T : ℝ) :
    let μx : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μz : Measure ℝ := uniformIccNegOneOneMeasure
    let ψ₀ : Lp ℂ 2 μx :=
      indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc (by simp [μx]) (1 : ℂ)
    let ψ : ℝ → ℝ → Lp ℂ 2 μx :=
      fun t z ↦ Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ)) • ψ₀
    (∀ t : ℝ, HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ s)) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, lpGammaNorm μx μz (ψ t) = 1) := by
  intro μx μz ψ₀ ψ
  have hψ₀_norm : ‖ψ₀‖ = 1 := norm_indicatorConstLp_Icc_zero_one
  have hψ_diff (t z : ℝ) : HasDerivAt (fun s ↦ ψ s z)
      ((Complex.I * ((z / ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ))) • ψ₀)
      t := by
    have hr : HasDerivAt (fun s : ℝ ↦ z * s / ε) (z / ε) t := by
      simpa [div_mul_eq_mul_div] using (hasDerivAt_id t).const_mul (z / ε)
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((z * s / ε : ℝ) : ℂ))
        (Complex.I * ((z / ε : ℝ) : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).const_mul Complex.I
    simpa [ψ, mul_comm (Complex.exp _)] using hlin.cexp.smul_const ψ₀
  have hψ_orth (t z : ℝ) : (⟪(Complex.I * ((z / ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ))) • ψ₀, ψ t z⟫_ℂ).re = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀_norm]
    have hnorm : starRingEnd ℂ (Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp only [neg_mul, neg_add_cancel, Complex.exp_zero]
    calc (starRingEnd ℂ (Complex.I * ((z / ε : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ)) * ((1 : ℝ) : ℂ) ^ 2)).re
        = ((-Complex.I * ((z / ε : ℝ) : ℂ)) *
            (starRingEnd ℂ (Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((z * t / ε : ℝ) : ℂ)))).re := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, one_pow,
            Complex.ofReal_one, mul_one]; ring_nf
      _ = 0 := by rw [hnorm]; simp
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · refine hasDerivAt_lpGammaNormSq_zero μx (s₀ := Set.univ) Filter.univ_mem
      (fun s _ ↦ (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id.mul continuous_const).div_const ε))) |>.smul
          continuous_const).aestronglyMeasurable)
      (by simp_rw [show ∀ z, ‖ψ t z‖ ^ 2 = 1 from fun z ↦ by
          simp [ψ, norm_smul, Complex.norm_exp, hψ₀_norm]]; exact integrable_const 1)
      (integrable_zero ℝ ℝ μz) (Filter.Eventually.of_forall fun z s _ ↦ by
        have hre : (⟪ψ s z, (Complex.I * ((z / ε : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((z * s / ε : ℝ) : ℂ))) • ψ₀⟫_ℂ).re = 0 := by
          rw [← inner_conj_symm, Complex.conj_re, hψ_orth s z]
        push_cast at hre; simp [hre])
      (Filter.Eventually.of_forall fun z s _ ↦ hψ_diff s z)
      (Filter.Eventually.of_forall fun z ↦ hψ_orth t z)
  · have h0 : lpGammaNormSq μx μz (ψ 0) = 1 := by
      rw [lpGammaNormSq_def]
      simp_rw [show ∀ z, ‖ψ 0 z‖ ^ 2 = 1 from fun z ↦ by simp [ψ, hψ₀_norm],
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hcont_t (z : ℝ) : Continuous (fun s ↦ ψ s z) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const ε)))).smul continuous_const
    rw [lpGammaNorm_eq_of_re_inner_eq_zero μx (ψ := ψ)
      (Filter.Eventually.of_forall fun z ↦ (hcont_t z).continuousOn)
      (Filter.Eventually.of_forall fun z s _ ↦ hψ_diff s z)
      (Filter.Eventually.of_forall fun z s _ ↦ hψ_orth s z) t ht, lpGammaNorm_def, h0,
      Real.sqrt_one]

/-- Positive semiclassical sensitivity witness on `[0, 1] × [-1, 1]`:
`ψ1 t z = (-i t / ε) • (z • ψ₀)` satisfies `iε ∂_t ψ1 = f₀` and
`lpGammaNorm μx μz (ψ1 t) ≤ t / ε`. -/
theorem witness_semiclassical_sensitivity {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : 0 ≤ T) :
    let μx : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μz : Measure ℝ := uniformIccNegOneOneMeasure
    let ψ₀ : Lp ℂ 2 μx :=
      indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc (by simp [μx]) (1 : ℂ)
    let f₀ : ℝ → Lp ℂ 2 μx := fun z ↦ (z : ℂ) • ψ₀
    let ψ1 : ℝ → ℝ → Lp ℂ 2 μx := fun t z ↦ (-(Complex.I * ((t / ε : ℝ) : ℂ))) • f₀ z
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ lpGammaNormSq μx μz (ψ1 s))
        ((2 / ε) * ∫ z, (⟪ψ1 t z, f₀ z⟫_ℂ).im ∂μz) t) ∧
      (∀ t ∈ Set.Icc 0 T, lpGammaNorm μx μz (ψ1 t) ≤ t / ε) := by
  intro μx μz ψ₀ f₀ ψ1
  have hψ₀_norm : ‖ψ₀‖ = 1 := norm_indicatorConstLp_Icc_zero_one
  let dψ1 : ℝ → ℝ → Lp ℂ 2 μx := fun _ z ↦ (-(Complex.I / (ε : ℂ))) • f₀ z
  let f : ℝ → ℝ → Lp ℂ 2 μx := fun _ z ↦ f₀ z
  have hψ1_diff (s z : ℝ) : HasDerivAt (fun r ↦ ψ1 r z) (dψ1 s z) s := by
    have hd : HasDerivAt (fun r : ℝ ↦ r / ε) (1 / ε) s := by
      simpa using (hasDerivAt_id s).div_const ε
    have hr : HasDerivAt (fun r : ℝ ↦ -(Complex.I * ((r / ε : ℝ) : ℂ)))
        (-(Complex.I / (ε : ℂ))) s := by
      simpa [div_eq_mul_inv] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd).const_mul Complex.I).fun_neg
    simpa [ψ1, dψ1] using hr.smul_const (f₀ z)
  have hpde (s z : ℝ) : (⟪((ε : ℂ) * Complex.I) • dψ1 s z - f s z, ψ1 s z⟫_ℂ).im = 0 := by
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hEq : ((ε : ℂ) * Complex.I) • dψ1 s z - f s z = 0 := by
      dsimp only [dψ1, f]; rw [smul_smul]
      rw [show ((ε : ℂ) * Complex.I) * -(Complex.I / (ε : ℂ)) = 1 by
        field_simp [hε0]; simp [Complex.I_sq], one_smul, sub_self]
    simp [hEq]
  have hf_cont : Continuous f₀ := Complex.continuous_ofReal.smul continuous_const
  have hae_Icc : ∀ᵐ z ∂μz, z ∈ Set.Icc (-1 : ℝ) 1 := ae_mem_Icc_uniformIccNegOneOneMeasure
  have hf_norm_le (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : ‖f₀ z‖ ≤ 1 := by
    dsimp only [f₀]; rw [norm_smul, hψ₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hz.1, hz.2⟩
  have hf_mem : MemLp f₀ 2 μz := (memLp_two_iff_integrable_sq_norm
    hf_cont.aestronglyMeasurable).2 ((integrable_const (1 : ℝ)).mono'
      (hf_cont.aestronglyMeasurable.norm.pow 2) (hae_Icc.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (f₀ z), hf_norm_le z hz]))
  have hf_le_one : lpGammaNorm μx μz f₀ ≤ 1 := by
    rw [lpGammaNorm_def, lpGammaNormSq_def]
    exact Real.sqrt_le_one.mpr ((integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      hf_cont.aestronglyMeasurable).1 hf_mem) (integrable_const 1) (hae_Icc.mono fun z hz ↦ by
        nlinarith [norm_nonneg (f₀ z), hf_norm_le z hz])).trans_eq (by simp [probReal_univ]))
  have hψ1_norm (s z : ℝ) (hs0 : 0 ≤ s) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : ‖ψ1 s z‖ ≤ s / ε := by
    have h1 : ‖ψ1 s z‖ = (s / ε) * ‖f₀ z‖ := by
      dsimp only [ψ1]; rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hε.le)]
    exact h1 ▸ (mul_le_mul_of_nonneg_left (hf_norm_le z hz) (div_nonneg hs0 hε.le)).trans_eq
      (mul_one _)
  have hbound : ∀ᵐ z ∂μz, ∀ s ∈ Set.Ioo 0 T,
      ‖2 * (⟪ψ1 s z, dψ1 s z⟫_ℂ).re‖ ≤ 2 * (T / ε) * (1 / ε) := by
    filter_upwards [hae_Icc] with z hz s hs
    have hψ1n := (hψ1_norm s z hs.1.le hz).trans (div_le_div_of_nonneg_right hs.2.le hε.le)
    have hdψ1n : ‖dψ1 s z‖ ≤ 1 / ε := by
      have hdn : ‖dψ1 s z‖ = (1 / ε) * ‖f₀ z‖ := by
        dsimp only [dψ1]; rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε]
      exact hdn ▸
        (mul_le_mul_of_nonneg_left (hf_norm_le z hz) (by positivity)).trans_eq (mul_one _)
    have hcs : ‖2 * (⟪ψ1 s z, dψ1 s z⟫_ℂ).re‖ ≤ 2 * ‖ψ1 s z‖ * ‖dψ1 s z‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) two_pos.le
    exact hcs.trans (by nlinarith [norm_nonneg (ψ1 s z), norm_nonneg (dψ1 s z)])
  have hψ1_meas (s : ℝ) : AEStronglyMeasurable (ψ1 s) μz :=
    ((continuous_const (y := -(Complex.I * ((s / ε : ℝ) : ℂ)))).smul
      hf_cont).aestronglyMeasurable
  have hψ1_0 : MemLp (ψ1 0) 2 μz := by
    have h0 : ψ1 0 = 0 := by ext z; simp [ψ1]
    rw [h0]; exact MemLp.zero
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hψ1_int : Integrable (fun z ↦ ‖ψ1 t z‖ ^ 2) μz :=
      (integrable_const ((T / ε) ^ 2)).mono' ((hψ1_meas t).norm.pow 2)
        (hae_Icc.mono fun z hz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((hψ1_norm t z ht.1.le hz).trans (div_le_div_of_nonneg_right ht.2.le hε.le)) 2)
    exact (hasDerivAt_lpGammaNormSq_sensitivity μx hε (Ioo_mem_nhds ht.1 ht.2)
      (fun s _ ↦ hψ1_meas s) hψ1_int (integrable_const _) hbound
      (Filter.Eventually.of_forall fun z s _ ↦ hψ1_diff s z)
      (Filter.Eventually.of_forall fun z ↦ hpde t z)).1
  · have hbound_t := lpGammaNorm_le_sensitivity_const μx (M := 1) (C₀ := 1) hε hT
      (fun s _ ↦ hψ1_meas s) hψ1_0 (Filter.Eventually.of_forall fun z ↦
        (((Complex.continuous_ofReal.comp (continuous_id.div_const ε)).const_mul
          Complex.I).neg.smul continuous_const).continuousOn)
      (Filter.Eventually.of_forall fun z s _ ↦ hψ1_diff s z) (integrable_const _) hbound
      (fun s _ ↦ Filter.Eventually.of_forall fun z ↦ hpde s z) (fun _ _ ↦ hf_mem)
      (integrableOn_const (C := lpGammaNorm μx μz f₀) (hs := measure_Icc_lt_top.ne))
      (fun _ _ ↦ by simpa using hf_le_one) t ht
    have h0 : lpGammaNorm μx μz (ψ1 0) = 0 := by
      have : ψ1 0 = 0 := by ext z; simp [ψ1]
      simp [this]
    simpa [h0] using hbound_t

end Witnesses

end PDE
