module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gallager's Error Exponent and Random Coding Theorem

Gallager's error exponent $E_0(\rho, \mu_X, w, \nu)$ for general measurable channel transition
densities $w : X \to Y \to \mathbb{R}$, nonnegativity and normalization bounds via Jensen's
inequality, factorization across $n$-fold memoryless product channels, the canonical
tie-breaking maximum-likelihood decoder `mlDecoderOfDensity`, Gallager's random coding upper
bound `exists_code_avgErr_le_gallager` on average block decoding error probability for
$0 \le \rho \le 1$, specialization `exists_channelBlockCode_avgBlockError_le_gallager` to
discrete memoryless channels, and the derivative identity
$\left.\frac{\partial}{\partial \rho} E_0(\rho, p, W)\right|_{\rho = 0} = I(p, W) \log 2$
(`hasDerivAt_gallagerE0_zero_discrete`).

## Main declarations

* `InformationTheory.gallagerInnerIntegral`, `InformationTheory.gallagerIntegral`,
  `InformationTheory.gallagerE0`: Gallager's inner integral
  $\int_X w(x, y)^{1/(1+\rho)}\, d\mu_X(x)$, outer integral
  $\int_Y (\int_X w(x, y)^{1/(1+\rho)}\, d\mu_X(x))^{1+\rho}\, d\nu(y)$, and error exponent
  $E_0(\rho, \mu_X, w, \nu) = -\log \int_Y (\int_X w(x, y)^{1/(1+\rho)}\, d\mu_X(x))^{1+\rho}\,
  d\nu(y)$.
* `InformationTheory.gallagerInnerIntegral_zero`, `InformationTheory.gallagerInnerIntegral_nonneg`,
  `InformationTheory.gallagerIntegral_nonneg`, `InformationTheory.gallagerIntegral_zero`,
  `InformationTheory.gallagerIntegral_le_one`, `InformationTheory.gallagerE0_zero`,
  `InformationTheory.gallagerE0_nonneg`: normalization and Jensen bounds for $E_0$.
* `InformationTheory.wProd`, `InformationTheory.gallagerIntegral_wProd`,
  `InformationTheory.mlDecoderOfDensity`, `InformationTheory.le_mlDecoderOfDensity`,
  `InformationTheory.mlDecoderOfDensity_le_of_forall_le`,
  `InformationTheory.measurable_mlDecoderOfDensity`,
  `InformationTheory.exists_code_avgErr_le_gallager`: $n$-fold product transition densities,
  canonical tie-breaking ML decoder, and Gallager's random coding theorem for $0 \le \rho \le 1$.
* `InformationTheory.exists_channelBlockCode_avgBlockError_le_gallager`,
  `InformationTheory.hasDerivAt_gallagerE0_zero_discrete`: discrete memoryless channel
  specialization and derivative of $E_0$ at $\rho = 0$ recovering mutual information in nats.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set Finset

namespace InformationTheory

noncomputable section

/-! ### Concave power Jensen helper -/

section JensenHelper

private lemma integrable_of_integral_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : ∫ ω, f ω ∂μ = 1) :
    Integrable f μ := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [hf] at h0
  exact zero_ne_one h0.symm

private lemma integrable_and_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    Integrable (fun ω ↦ f ω ^ s) μ ∧ ∫ ω, f ω ^ s ∂μ ≤ (∫ ω, f ω ∂μ) ^ s := by
  have hE_nonneg : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf_nonneg
  have haes : AEStronglyMeasurable (fun ω ↦ f ω ^ s) μ :=
    (hf_int.aemeasurable.pow_const s).aestronglyMeasurable
  rcases hE_nonneg.eq_or_lt with hE0 | hE_pos
  · have hae0 : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg) hf_int).mp hE0.symm
    have hae_rpow : (fun ω ↦ f ω ^ s) =ᵐ[μ] 0 :=
      hae0.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hs₀.ne']
    refine ⟨(integrable_zero Ω ℝ μ).congr hae_rpow.symm, ?_⟩
    simp [integral_congr_ae hae_rpow, ← hE0, Real.zero_rpow hs₀.ne']
  · rcases hs₁.eq_or_lt with rfl | hs_lt
    · refine ⟨hf_int.congr (Filter.Eventually.of_forall fun ω ↦ by simp), ?_⟩
      simp
    · set E : ℝ := ∫ ω, f ω ∂μ
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      let g : Ω → ℝ := fun ω ↦ E ^ s * (s * (f ω / E) + (1 - s))
      have hg_int : Integrable g μ :=
        ((hf_int.div_const E).const_mul s |>.add (integrable_const (1 - s))).const_mul (E ^ s)
      have hbound : ∀ ω, ‖f ω ^ s‖ ≤ g ω := fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nonneg ω) s)]
        have hy := Real.geom_mean_le_arith_mean2_weighted hs₀.le h1s_pos.le
          (div_nonneg (hf_nonneg ω) hE_pos.le) zero_le_one (add_sub_cancel s 1)
        rw [Real.one_rpow, mul_one, Real.div_rpow (hf_nonneg ω) hE_pos.le] at hy
        have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hE_pos.le s)
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hE_pos s).ne'] at hmul
        simpa [g] using hmul
      have hfs_int : Integrable (fun ω ↦ f ω ^ s) μ :=
        hg_int.mono' haes (Filter.Eventually.of_forall hbound)
      refine ⟨hfs_int, ?_⟩
      calc
        ∫ ω, f ω ^ s ∂μ ≤ ∫ ω, g ω ∂μ :=
          integral_mono hfs_int hg_int fun ω ↦ by
            simpa [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nonneg ω) s)] using hbound ω
        _ = E ^ s * (s * ((∫ ω, f ω ∂μ) / E) + (1 - s)) := by
            simp only [g]
            rw [integral_const_mul, integral_add ((hf_int.div_const E).const_mul s)
              (integrable_const _), integral_const_mul, integral_div, integral_const,
              probReal_univ, one_smul]
        _ = E ^ s := by
            simp only [E, div_self hE_pos.ne']
            ring

end JensenHelper

/-! ### Gallager's error exponent $E_0(\rho, \mu_X, w, \nu)$ -/

section GallagerExponent

variable {X : Type*} {Y : Type*} [MeasurableSpace X]

/-- Gallager's inner integral $\int_X w(x, y)^{1/(1+\rho)}\, d\mu_X(x)$ at output `y : Y`. -/
@[expose] def gallagerInnerIntegral (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (y : Y) : ℝ :=
  ∫ x, w x y ^ (1 / (1 + ρ)) ∂μX

/-- Definitional unfolding of `gallagerInnerIntegral`. -/
lemma gallagerInnerIntegral_def (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (y : Y) :
    gallagerInnerIntegral ρ μX w y = ∫ x, w x y ^ (1 / (1 + ρ)) ∂μX :=
  rfl

/-- At `ρ = 0`, `gallagerInnerIntegral 0 μX w y` reduces to `∫ x, w x y ∂μX`. -/
@[simp, grind =]
theorem gallagerInnerIntegral_zero (μX : Measure X) (w : X → Y → ℝ) (y : Y) :
    gallagerInnerIntegral 0 μX w y = ∫ x, w x y ∂μX := by
  rw [gallagerInnerIntegral_def]
  simp

/-- Nonnegativity of `gallagerInnerIntegral` for nonnegative transition densities `w`. -/
theorem gallagerInnerIntegral_nonneg (ρ : ℝ) (μX : Measure X) (y : Y) {w : X → Y → ℝ}
    (hw : ∀ x, 0 ≤ w x y) :
    0 ≤ gallagerInnerIntegral ρ μX w y :=
  integral_nonneg fun x ↦ Real.rpow_nonneg (hw x) _

variable [MeasurableSpace Y]

/-- Gallager's outer integral $\int_Y (\int_X w(x, y)^{1/(1+\rho)}\, d\mu_X(x))^{1+\rho}\, d\nu(y)$.
-/
@[expose] def gallagerIntegral (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (ν : Measure Y) : ℝ :=
  ∫ y, gallagerInnerIntegral ρ μX w y ^ (1 + ρ) ∂ν

/-- Definitional unfolding of `gallagerIntegral`. -/
lemma gallagerIntegral_def (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (ν : Measure Y) :
    gallagerIntegral ρ μX w ν = ∫ y, gallagerInnerIntegral ρ μX w y ^ (1 + ρ) ∂ν :=
  rfl

/-- Nonnegativity of `gallagerIntegral` for nonnegative transition densities `w`. -/
theorem gallagerIntegral_nonneg (ρ : ℝ) (μX : Measure X) {w : X → Y → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) (ν : Measure Y) :
    0 ≤ gallagerIntegral ρ μX w ν :=
  integral_nonneg fun y ↦ Real.rpow_nonneg (gallagerInnerIntegral_nonneg ρ μX y (fun x ↦ hw x y)) _

/-- Gallager's error exponent $E_0(\rho, \mu_X, w, \nu) = -\log \mathrm{gallagerIntegral}(\rho)$. -/
@[expose] def gallagerE0 (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (ν : Measure Y) : ℝ :=
  -Real.log (gallagerIntegral ρ μX w ν)

/-- Definitional unfolding of `gallagerE0`. -/
lemma gallagerE0_def (ρ : ℝ) (μX : Measure X) (w : X → Y → ℝ) (ν : Measure Y) :
    gallagerE0 ρ μX w ν = -Real.log (gallagerIntegral ρ μX w ν) :=
  rfl

private lemma measurable_gallagerInnerIntegral (ρ : ℝ) (μX : Measure X) [SFinite μX]
    {w : X → Y → ℝ} (hw_meas : Measurable (Function.uncurry w)) :
    Measurable (gallagerInnerIntegral ρ μX w) := by
  have hm : Measurable (fun p : Y × X ↦ w p.2 p.1 ^ (1 / (1 + ρ))) :=
    (hw_meas.comp measurable_swap).pow_const (1 / (1 + ρ))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_row_and_swap_eq_one (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    (∀ᵐ y ∂ν, Integrable (fun x ↦ w x y) μX) ∧
      Integrable (fun y ↦ ∫ x, w x y ∂μX) ν ∧
        ∫ y, (∫ x, w x y ∂μX) ∂ν = 1 := by
  have hofReal_meas : Measurable (fun p : X × Y ↦ ENNReal.ofReal (w p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  have hlint_y : ∀ x, ∫⁻ y, ENNReal.ofReal (w x y) ∂ν = 1 := fun x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one (hw_int x))
      (Filter.Eventually.of_forall (hw_nonneg x)), hw_int x, ENNReal.ofReal_one]
  have hswap : ∫⁻ y, (∫⁻ x, ENNReal.ofReal (w x y) ∂μX) ∂ν = 1 := by
    have hswap_meas : Measurable (Function.uncurry fun y x ↦ ENNReal.ofReal (w x y)) :=
      ENNReal.measurable_ofReal.comp (hw_meas.comp measurable_swap)
    rw [lintegral_lintegral_swap (f := fun y x ↦ ENNReal.ofReal (w x y)) hswap_meas.aemeasurable]
    simp_rw [hlint_y]
    simp
  have hae_fin : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (w x y) ∂μX) ≠ ∞ :=
    (ae_lt_top (hofReal_meas.lintegral_prod_left') (by rw [hswap]; exact ENNReal.one_ne_top)).mono
      fun _ hy ↦ hy.ne
  have hae_int : ∀ᵐ y ∂ν, Integrable (fun x ↦ w x y) μX := by
    refine hae_fin.mono fun y hy ↦ ?_
    have hm_x : AEStronglyMeasurable (fun x ↦ w x y) μX :=
      (hw_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    refine ⟨hm_x, ?_⟩
    simpa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ hw_nonneg x y)]
      using hy.lt_top
  have hg_meas : Measurable (fun y ↦ ∫ x, w x y ∂μX) :=
    (hw_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hg_lint : ∫⁻ y, ENNReal.ofReal (∫ x, w x y ∂μX) ∂ν = 1 := by
    rw [← hswap]
    refine lintegral_congr_ae (hae_int.mono fun y hy ↦ ?_)
    exact ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun x ↦ hw_nonneg x y)
  have hg_int : Integrable (fun y ↦ ∫ x, w x y ∂μX) ν := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦ integral_nonneg fun x ↦
      hw_nonneg x y), hg_lint]
    exact ENNReal.one_lt_top
  have hg_eq : ∫ y, (∫ x, w x y ∂μX) ∂ν = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun y ↦ integral_nonneg fun x ↦ hw_nonneg x y)
    rw [hg_lint] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  exact ⟨hae_int, hg_int, hg_eq⟩

private lemma integrable_gallagerInnerIntegral_rpow {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μX : Measure X) [IsProbabilityMeasure μX] (ν : Measure Y) [SigmaFinite ν]
    {w : X → Y → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    Integrable (fun y ↦ gallagerInnerIntegral ρ μX w y ^ (1 + ρ)) ν ∧
      gallagerIntegral ρ μX w ν ≤ 1 := by
  obtain ⟨hae_int, hg_int, hg_eq⟩ := integrable_row_and_swap_eq_one μX ν hw_meas hw_nonneg hw_int
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hs_pos : 0 < 1 / (1 + ρ) := one_div_pos.mpr h1ρ_pos
  have hs_le : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1ρ_pos.le
  have hae_le : ∀ᵐ y ∂ν, gallagerInnerIntegral ρ μX w y ^ (1 + ρ) ≤ ∫ x, w x y ∂μX := by
    refine hae_int.mono fun y hy ↦ ?_
    have hj := (integrable_and_integral_rpow_le (fun x ↦ hw_nonneg x y) hy hs_pos hs_le).2
    have hpow := Real.rpow_le_rpow
      (gallagerInnerIntegral_nonneg ρ μX y (fun x ↦ hw_nonneg x y)) hj h1ρ_pos.le
    rwa [← Real.rpow_mul (integral_nonneg fun x ↦ hw_nonneg x y),
      one_div_mul_cancel h1ρ_pos.ne', Real.rpow_one] at hpow
  have hmeas_lhs : AEStronglyMeasurable (fun y ↦ gallagerInnerIntegral ρ μX w y ^ (1 + ρ)) ν :=
    ((measurable_gallagerInnerIntegral ρ μX hw_meas).pow_const (1 + ρ)).aestronglyMeasurable
  have hbound_lhs : ∀ᵐ y ∂ν, ‖gallagerInnerIntegral ρ μX w y ^ (1 + ρ)‖ ≤ ∫ x, w x y ∂μX :=
    hae_le.mono fun y hy ↦ by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg
        (gallagerInnerIntegral_nonneg ρ μX y (fun x ↦ hw_nonneg x y)) _)]
  have hint_lhs : Integrable (fun y ↦ gallagerInnerIntegral ρ μX w y ^ (1 + ρ)) ν :=
    hg_int.mono' hmeas_lhs hbound_lhs
  refine ⟨hint_lhs, ?_⟩
  rw [gallagerIntegral_def]
  exact (integral_mono_ae hint_lhs hg_int hae_le).trans_eq hg_eq

/-- At `ρ = 0`, `gallagerIntegral 0 μX w ν = 1` for every normalized channel density `w`. -/
theorem gallagerIntegral_zero {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    gallagerIntegral 0 μX w ν = 1 := by
  obtain ⟨_, _, hg_eq⟩ := integrable_row_and_swap_eq_one μX ν hw_meas hw_nonneg hw_int
  rw [gallagerIntegral_def]
  simp [hg_eq]

/-- For `0 ≤ ρ`, `gallagerIntegral ρ μX w ν ≤ 1` by Jensen's inequality on `t ↦ t ^ (1 / (1 + ρ))`.
-/
theorem gallagerIntegral_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    gallagerIntegral ρ μX w ν ≤ 1 :=
  (integrable_gallagerInnerIntegral_rpow hρ μX ν hw_meas hw_nonneg hw_int).2

/-- At `ρ = 0`, Gallager's error exponent vanishes: `gallagerE0 0 μX w ν = 0`. -/
theorem gallagerE0_zero {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    gallagerE0 0 μX w ν = 0 := by
  rw [gallagerE0_def, gallagerIntegral_zero hw_meas hw_nonneg hw_int, Real.log_one, neg_zero]

/-- For every `0 ≤ ρ`, Gallager's error exponent is nonnegative: `0 ≤ gallagerE0 ρ μX w ν`. -/
theorem gallagerE0_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    0 ≤ gallagerE0 ρ μX w ν := by
  have h0 := gallagerIntegral_nonneg ρ μX hw_nonneg ν
  have h1 := gallagerIntegral_le_one hρ (μX := μX) (ν := ν) hw_meas hw_nonneg hw_int
  rw [gallagerE0_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos h0 h1

end GallagerExponent

/-! ### Product transition densities and canonical ML decoder -/

section ProductAndDecoder

/-- Product transition density $w^n(y^n \mid x^n) = \prod_{i=0}^{n-1} w(x_i, y_i)$ for `n`
independent uses of a channel with transition density `w : X → Y → ℝ`. -/
@[expose] def wProd {X Y : Type*} (n : ℕ) (w : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, w (x i) (y i)

/-- Pointwise evaluation of `wProd`. -/
@[simp, grind =]
theorem wProd_apply {X Y : Type*} (n : ℕ) (w : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    wProd n w x y = ∏ i : Fin n, w (x i) (y i) :=
  rfl

/-- Nonnegativity of `wProd` for nonnegative transition densities `w`. -/
theorem wProd_nonneg {X Y : Type*} (n : ℕ) {w : X → Y → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ wProd n w x y :=
  Finset.prod_nonneg fun i _ ↦ hw (x i) (y i)

private lemma measurable_eval_channel {ι X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {W : X' → Y' → ℝ} (hW : Measurable (Function.uncurry W)) (m : ι) :
    Measurable (fun p : (ι → X') × Y' ↦ W (p.1 m) p.2) := by
  have hp : Measurable (fun p : (ι → X') × Y' ↦ (p.1 m, p.2)) :=
    ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
  exact hW.comp hp

private lemma measurable_eval_channel_rem {ι X' Y' : Type*}
    [MeasurableSpace X'] [MeasurableSpace Y']
    {W : X' → Y' → ℝ} (hW : Measurable (Function.uncurry W)) (i : ι) (y : Y') :
    Measurable (fun c : ι → X' ↦ W (c i) y) := by
  have hc : Measurable (fun c : ι → X' ↦ (c i, y)) :=
    (measurable_pi_apply i).prodMk measurable_const
  exact hW.comp hc

private lemma measurable_wProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) {w : X → Y → ℝ} (hw_meas : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (wProd n w)) := by
  change Measurable fun p : (Fin n → X) × (Fin n → Y) ↦ ∏ i : Fin n, w (p.1 i) (p.2 i)
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have h1 : Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hw_meas.comp (h1.prodMk h2)

private lemma integral_wProd_eq_one {X Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SigmaFinite ν] {w : X → Y → ℝ} (hw_int : ∀ x, ∫ y, w x y ∂ν = 1)
    (n : ℕ) (x : Fin n → X) :
    ∫ y, wProd n w x y ∂(Measure.pi fun _ : Fin n ↦ ν) = 1 := by
  induction n with
  | zero =>
    simp only [wProd_apply, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
      measureReal_def, Measure.pi_univ]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    let g : Y × (Fin n → Y) → ℝ := fun p ↦ w (x 0) p.1 * wProd n w (Fin.tail x) p.2
    have hcomp : (fun y : Fin (n + 1) → Y ↦ wProd (n + 1) w x y) = g ∘ e := by
      funext y
      simp only [g, Function.comp_apply, wProd_apply, Fin.prod_univ_succ]
      rfl
    dsimp only [e] at hcomp
    rw [hcomp, Function.comp_def, hmp.integral_comp' g]
    simp only [g, integral_prod_mul, hw_int (x 0), ih (Fin.tail x), one_mul]

/-- Multiplicative factorization of `gallagerIntegral` over `n`-fold memoryless product channels:
`gallagerIntegral ρ (Measure.pi fun _ ↦ μX) (wProd n w) (Measure.pi fun _ ↦ ν) =
gallagerIntegral ρ μX w ν ^ n`. -/
theorem gallagerIntegral_wProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : ℝ) (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ}
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (n : ℕ) :
    gallagerIntegral ρ (Measure.pi fun _ : Fin n ↦ μX) (wProd n w) (Measure.pi fun _ : Fin n ↦ ν) =
      gallagerIntegral ρ μX w ν ^ n := by
  induction n with
  | zero =>
    rw [gallagerIntegral_def]
    simp only [gallagerInnerIntegral_def, wProd_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Real.one_rpow, integral_const, pow_zero, measureReal_def, Measure.pi_univ]
    simp
  | succ n ih =>
    let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    let eY := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0
    have hmpX := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μX) 0
    have hmpY := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hinner : ∀ y : Fin (n + 1) → Y,
        gallagerInnerIntegral ρ (Measure.pi fun _ : Fin (n + 1) ↦ μX) (wProd (n + 1) w) y =
          gallagerInnerIntegral ρ μX w (eY y).1 *
            gallagerInnerIntegral ρ (Measure.pi fun _ : Fin n ↦ μX) (wProd n w) (eY y).2 :=
      fun y ↦ by
        rw [gallagerInnerIntegral_def]
        let gx : X × (Fin n → X) → ℝ := fun p ↦
          w p.1 (eY y).1 ^ (1 / (1 + ρ)) * wProd n w p.2 (eY y).2 ^ (1 / (1 + ρ))
        have hcomp : (fun x : Fin (n + 1) → X ↦
            wProd (n + 1) w x y ^ (1 / (1 + ρ))) = gx ∘ eX := by
          funext x
          have hprod : wProd (n + 1) w x y =
              w (eX x).1 (eY y).1 * wProd n w (eX x).2 (eY y).2 := by
            rw [wProd_apply, Fin.prod_univ_succ]; rfl
          simp only [gx, Function.comp_apply]
          rw [hprod, Real.mul_rpow (hw_nonneg _ _) (wProd_nonneg n hw_nonneg _ _)]
        dsimp only [eX] at hcomp
        rw [hcomp, Function.comp_def, hmpX.integral_comp' gx]
        simp only [gx]
        rw [integral_prod_mul (fun x : X ↦ w x (eY y).1 ^ (1 / (1 + ρ)))
          (fun x' : Fin n → X ↦ wProd n w x' (eY y).2 ^ (1 / (1 + ρ)))]
        rfl
    rw [gallagerIntegral_def]
    let gy : Y × (Fin n → Y) → ℝ := fun p ↦
      gallagerInnerIntegral ρ μX w p.1 ^ (1 + ρ) *
        gallagerInnerIntegral ρ (Measure.pi fun _ : Fin n ↦ μX) (wProd n w) p.2 ^ (1 + ρ)
    have houter : (fun y : Fin (n + 1) → Y ↦
        gallagerInnerIntegral ρ (Measure.pi fun _ : Fin (n + 1) ↦ μX) (wProd (n + 1) w) y ^
          (1 + ρ)) = gy ∘ eY := by
      funext y
      simp only [gy, Function.comp_apply]
      rw [hinner y, Real.mul_rpow
        (gallagerInnerIntegral_nonneg ρ μX _ (fun x ↦ hw_nonneg x _))
        (gallagerInnerIntegral_nonneg ρ _ _ (fun x ↦ wProd_nonneg n hw_nonneg x _))]
    dsimp only [eY] at houter
    rw [houter, Function.comp_def, hmpY.integral_comp' gy]
    simp only [gy]
    rw [integral_prod_mul (fun y₁ : Y ↦ gallagerInnerIntegral ρ μX w y₁ ^ (1 + ρ))
      (fun y₂ : Fin n → Y ↦
        gallagerInnerIntegral ρ (Measure.pi fun _ : Fin n ↦ μX) (wProd n w) y₂ ^ (1 + ρ))]
    simp only [← gallagerIntegral_def, ih, pow_succ']

/-- Canonical tie-breaking maximum-likelihood decoder for channel density `W : X' → Y' → ℝ` and
codebook `c : Fin M → X'` (`1 ≤ M`), selecting the smallest index `m : Fin M` maximizing
`W (c m) y`. -/
@[expose] def mlDecoderOfDensity {M : ℕ} (hM : 1 ≤ M) {X' Y' : Type*}
    (W : X' → Y' → ℝ) (c : Fin M → X') (y : Y') : Fin M := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < M, ∀ j : Fin M, W (c j) y ≤ W (c ⟨i, hi⟩) y := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun j : Fin M ↦ W (c j) y) hne
    exact ⟨k.val, k.isLt, fun j ↦ hk j (Finset.mem_univ j)⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- Minimality of `mlDecoderOfDensity`: if `k : Fin M` maximizes `W (c ·) y`, then
`mlDecoderOfDensity hM W c y ≤ k`. -/
theorem mlDecoderOfDensity_le_of_forall_le {M : ℕ} (hM : 1 ≤ M) {X' Y' : Type*}
    (W : X' → Y' → ℝ) (c : Fin M → X') (y : Y') {k : Fin M}
    (hk : ∀ j : Fin M, W (c j) y ≤ W (c k) y) :
    mlDecoderOfDensity hM W c y ≤ k := by
  classical
  change (mlDecoderOfDensity hM W c y).val ≤ k.val
  dsimp only [mlDecoderOfDensity]
  exact Nat.find_min' _ ⟨k.isLt, hk⟩

/-- Maximum-likelihood optimality of `mlDecoderOfDensity`: every candidate message `j` has
likelihood at most `W (c (mlDecoderOfDensity hM W c y)) y`. -/
theorem le_mlDecoderOfDensity {M : ℕ} (hM : 1 ≤ M) {X' Y' : Type*}
    (W : X' → Y' → ℝ) (c : Fin M → X') (y : Y') (j : Fin M) :
    W (c j) y ≤ W (c (mlDecoderOfDensity hM W c y)) y := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < M, ∀ j : Fin M, W (c j) y ≤ W (c ⟨i, hi⟩) y := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun j : Fin M ↦ W (c j) y) hne
    exact ⟨k.val, k.isLt, fun j ↦ hk j (Finset.mem_univ j)⟩
  exact (Nat.find_spec hex).2 j

/-- Joint measurability of `(c, y) ↦ mlDecoderOfDensity hM W c y` whenever `W` is jointly
measurable. -/
theorem measurable_mlDecoderOfDensity {M : ℕ} (hM : 1 ≤ M) {X' Y' : Type*}
    [MeasurableSpace X'] [MeasurableSpace Y'] {W : X' → Y' → ℝ}
    (hW : Measurable (Function.uncurry W)) :
    Measurable (fun p : (Fin M → X') × Y' ↦ mlDecoderOfDensity hM W p.1 p.2) := by
  classical
  have hfiber : ∀ k : Fin M,
      MeasurableSet {p : (Fin M → X') × Y' | mlDecoderOfDensity hM W p.1 p.2 = k} := fun k ↦ by
    have hset : {p : (Fin M → X') × Y' | mlDecoderOfDensity hM W p.1 p.2 = k} =
        (⋂ j : Fin M, {p : (Fin M → X') × Y' | W (p.1 j) p.2 ≤ W (p.1 k) p.2}) ∩
          ⋂ (i : ℕ) (hi : i < k.val),
            (⋂ j : Fin M, {p : (Fin M → X') × Y' |
              W (p.1 j) p.2 ≤ W (p.1 ⟨i, lt_trans hi k.isLt⟩) p.2})ᶜ := by
      ext p
      dsimp only [mlDecoderOfDensity]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      rw [Fin.ext_iff, Nat.find_eq_iff]
      refine ⟨fun ⟨⟨_, hmax⟩, hmin⟩ ↦ ⟨hmax, fun i hi hnot ↦ hmin i hi ⟨lt_trans hi k.isLt, hnot⟩⟩,
        fun ⟨hmax, hmin⟩ ↦ ⟨⟨k.isLt, hmax⟩, fun i hi ⟨_, hnot⟩ ↦ hmin i hi hnot⟩⟩
    rw [hset]
    have hle_meas : ∀ j r : Fin M,
        MeasurableSet {p : (Fin M → X') × Y' | W (p.1 j) p.2 ≤ W (p.1 r) p.2} := fun j r ↦ by
      change MeasurableSet
        {p : (Fin M → X') × Y' | Function.uncurry W (p.1 j, p.2) ≤ Function.uncurry W (p.1 r, p.2)}
      exact measurableSet_le
        (hW.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd))
        (hW.comp (((measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd))
    exact (MeasurableSet.iInter fun j ↦ hle_meas j k).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦
        (MeasurableSet.iInter fun j ↦ hle_meas j ⟨i, lt_trans hi k.isLt⟩).compl)
  refine fun s _ ↦ ?_
  have hs_eq : (fun p : (Fin M → X') × Y' ↦ mlDecoderOfDensity hM W p.1 p.2) ⁻¹' s =
      ⋃ k ∈ s.toFinset, {p : (Fin M → X') × Y' | mlDecoderOfDensity hM W p.1 p.2 = k} := by
    ext p
    simp
  rw [hs_eq]
  exact Finset.measurableSet_biUnion s.toFinset fun k _ ↦ hfiber k

end ProductAndDecoder

/-! ### Gallager's random coding theorem -/

section RandomCoding

private def insertCodeword {M : ℕ} {X' : Type*} (m : Fin M) (x_m : X')
    (c_rem : {k : Fin M // k ≠ m} → X') : Fin M → X' :=
  fun k ↦ if h : k = m then x_m else c_rem ⟨k, h⟩

private lemma measurable_insertCodeword {M : ℕ} {X' : Type*} [MeasurableSpace X'] (m : Fin M) :
    Measurable (fun p : X' × ({k : Fin M // k ≠ m} → X') ↦ insertCodeword m p.1 p.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hkm : k = m
  · simp [insertCodeword, hkm, measurable_fst]
  · simp only [insertCodeword, dite_eq_right hkm]
    exact (measurable_pi_apply (⟨k, hkm⟩ : {k : Fin M // k ≠ m})).comp measurable_snd

private lemma measurePreserving_insertCodeword {M : ℕ} {X' : Type*} [MeasurableSpace X']
    (P_X : Measure X') [IsProbabilityMeasure P_X] (m : Fin M) :
    MeasurePreserving (fun p : X' × ({k : Fin M // k ≠ m} → X') ↦ insertCodeword m p.1 p.2)
      (P_X.prod (Measure.pi fun _ : {k : Fin M // k ≠ m} ↦ P_X))
      (Measure.pi fun _ : Fin M ↦ P_X) := by
  refine ⟨measurable_insertCodeword m, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_insertCodeword m) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : X' × ({k : Fin M // k ≠ m} → X') ↦ insertCodeword m p.1 p.2) ⁻¹'
      (Set.univ.pi s) = s m ×ˢ Set.univ.pi fun k : {k : Fin M // k ≠ m} ↦ s k.1 := by
    ext ⟨x_m, c_rem⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      Subtype.forall]
    refine ⟨fun h ↦ ⟨by simpa [insertCodeword] using h m,
        fun k hk ↦ by simpa [insertCodeword, hk] using h k⟩,
      fun ⟨hm, hrem⟩ k ↦ ?_⟩
    by_cases hkm : k = m
    · subst hkm; simpa [insertCodeword] using hm
    · simpa [insertCodeword, hkm] using hrem k hkm
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun k : Fin M ↦ P_X (s k)) (Finset.mem_univ m)]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.erase m) (fun k ↦ by simp)
    (fun k : Fin M ↦ P_X (s k))).symm

private lemma integral_channel_mul_ind_le_one {Y' : Type*} [MeasurableSpace Y']
    (P_Y : Measure Y') {w : Y' → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ y, 0 ≤ w y) (hw_int : ∫ y, w y ∂P_Y = 1)
    {ind : Y' → ℝ} (hind_meas : Measurable ind) (hind_mem : ∀ y, ind y ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun y ↦ w y * ind y) P_Y ∧ ∫ y, w y * ind y ∂P_Y ≤ 1 := by
  have hint_w : Integrable w P_Y := integrable_of_integral_eq_one hw_int
  have hint_p : Integrable (fun y ↦ w y * ind y) P_Y := by
    refine hint_w.mono' (hw_meas.mul hind_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg y) (hind_mem y).1)]
    calc
      w y * ind y ≤ w y * 1 := mul_le_mul_of_nonneg_left (hind_mem y).2 (hw_nonneg y)
      _ = w y := mul_one _
  refine ⟨hint_p, ?_⟩
  calc
    ∫ y, w y * ind y ∂P_Y ≤ ∫ y, w y ∂P_Y :=
      integral_mono hint_p hint_w fun y ↦ by
        calc
          w y * ind y ≤ w y * 1 := mul_le_mul_of_nonneg_left (hind_mem y).2 (hw_nonneg y)
          _ = w y := mul_one _
    _ = 1 := hw_int

private lemma singleShot_random_coding_expectation {M : ℕ} (hM : 1 ≤ M)
    {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    (P_X : Measure X') [IsProbabilityMeasure P_X]
    (P_Y : Measure Y') [SigmaFinite P_Y]
    {W : X' → Y' → ℝ} (hW_meas : Measurable (Function.uncurry W))
    (hW_nonneg : ∀ x y, 0 ≤ W x y) (hW_int : ∀ x, ∫ y, W x y ∂P_Y = 1)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∫ c : Fin M → X',
      ((M : ℝ)⁻¹ * ∑ m : Fin M,
        ∫ y : Y', W (c m) y *
          (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0) ∂P_Y)
      ∂(Measure.pi fun _ : Fin M ↦ P_X) ≤
        (M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y := by
  classical
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin M ↦ P_X) :=
    Measure.pi.instIsProbabilityMeasure _
  have hdec_meas := measurable_mlDecoderOfDensity hM hW_meas
  obtain ⟨hae_int_y, _, _⟩ := integrable_row_and_swap_eq_one P_X P_Y hW_meas hW_nonneg hW_int
  obtain ⟨hint_gal, _⟩ :=
    integrable_gallagerInnerIntegral_rpow hρ₀.le P_X P_Y hW_meas hW_nonneg hW_int
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hs_pos : 0 < 1 / (1 + ρ) := one_div_pos.mpr h1ρ_pos
  have hs_le : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1ρ_pos.le
  have hcy_bound : ∀ (m : Fin M) (c : Fin M → X'),
      Integrable (fun y : Y' ↦
        W (c m) y * (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0)) P_Y ∧
      ∫ y : Y',
        W (c m) y * (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0) ∂P_Y ≤ 1 :=
    fun m c ↦ integral_channel_mul_ind_le_one P_Y
      (hW_meas.comp (measurable_const.prodMk measurable_id))
      (hW_nonneg (c m)) (hW_int (c m))
      (Measurable.ite (((hdec_meas.comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton m)).compl) measurable_const measurable_const)
      (fun y ↦ by by_cases hm : mlDecoderOfDensity hM W c y = m <;> simp [hm])
  have hper_m : ∀ m : Fin M,
      ∫ c : Fin M → X',
        (∫ y : Y', W (c m) y *
          (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0) ∂P_Y)
        ∂(Measure.pi fun _ : Fin M ↦ P_X) ≤
        (M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y := fun m ↦ by
    let ι_rem := {k : Fin M // k ≠ m}
    let P_r : Measure (ι_rem → X') := Measure.pi fun _ : ι_rem ↦ P_X
    have : IsProbabilityMeasure P_r := Measure.pi.instIsProbabilityMeasure _
    let indErr : (Fin M → X') → Y' → ℝ := fun c y ↦
      if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0
    let indPair : X' → X' → Y' → ℝ := fun x_m x' y ↦
      if W x_m y ≤ W x' y then (1 : ℝ) else 0
    let sumInd : X' → (ι_rem → X') → Y' → ℝ := fun x_m c_rem y ↦
      ∑ k ∈ Finset.univ.erase m,
        if hk : k = m then 0 else indPair x_m (c_rem ⟨k, hk⟩) y
    have hpt_bound : ∀ (x_m : X') (c_rem : ι_rem → X') (y : Y'),
        indErr (insertCodeword m x_m c_rem) y ≤ sumInd x_m c_rem y ^ ρ := fun x_m c_rem y ↦ by
      simp only [indErr]
      split_ifs with hne
      · have hle_dec := le_mlDecoderOfDensity hM W (insertCodeword m x_m c_rem) y m
        have hcm : insertCodeword m x_m c_rem m = x_m := by simp [insertCodeword]
        rw [hcm] at hle_dec
        set k₀ := mlDecoderOfDensity hM W (insertCodeword m x_m c_rem) y
        have hk₀_mem : k₀ ∈ Finset.univ.erase m :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₀⟩
        have hck₀ : insertCodeword m x_m c_rem k₀ = c_rem ⟨k₀, hne⟩ := by
          simp [insertCodeword, hne]
        rw [hck₀] at hle_dec
        let fsum : Fin M → ℝ := fun k ↦
          if hk : k = m then 0 else indPair x_m (c_rem ⟨k, hk⟩) y
        have hterm1 : fsum k₀ = 1 := by simp [fsum, hne, indPair, hle_dec]
        have hsum_ge_one : 1 ≤ sumInd x_m c_rem y := by
          change 1 ≤ ∑ k ∈ Finset.univ.erase m, fsum k
          rw [← hterm1]
          refine Finset.single_le_sum (fun k _ ↦ ?_) hk₀_mem
          simp only [fsum, indPair]
          split_ifs <;> norm_num
        calc
          (1 : ℝ) = (1 : ℝ) ^ ρ := (Real.one_rpow ρ).symm
          _ ≤ sumInd x_m c_rem y ^ ρ := Real.rpow_le_rpow zero_le_one hsum_ge_one hρ₀.le
      · exact Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ by
          split_ifs <;> [exact le_rfl; (simp only [indPair]; split_ifs <;> norm_num)]) ρ
    have hsumInd_meas : ∀ (x_m : X') (y : Y'),
        Measurable (fun c_rem : ι_rem → X' ↦ sumInd x_m c_rem y) := fun x_m y ↦ by
      refine Finset.measurable_sum (Finset.univ.erase m) fun k _ ↦ ?_
      by_cases hkm : k = m
      · simp [hkm]
      · simp only [dite_eq_right hkm, indPair]
        have hk_meas : Measurable (fun c_rem : ι_rem → X' ↦ W (c_rem (⟨k, hkm⟩ : ι_rem)) y) :=
          measurable_eval_channel_rem hW_meas (⟨k, hkm⟩ : ι_rem) y
        exact Measurable.ite (measurableSet_le measurable_const hk_meas)
          measurable_const measurable_const
    have hsumInd_nonneg : ∀ (x_m : X') (c_rem : ι_rem → X') (y : Y'),
        0 ≤ sumInd x_m c_rem y := fun x_m c_rem y ↦
      Finset.sum_nonneg fun k _ ↦ by
        split_ifs <;> [exact le_rfl; (simp only [indPair]; split_ifs <;> norm_num)]
    have hsumInd_int : ∀ (x_m : X') (y : Y'),
        Integrable (fun c_rem : ι_rem → X' ↦ sumInd x_m c_rem y) P_r := fun x_m y ↦ by
      refine Integrable.of_mem_Icc 0 (M : ℝ) (hsumInd_meas x_m y).aemeasurable
        (Filter.Eventually.of_forall fun c_rem ↦ ⟨hsumInd_nonneg x_m c_rem y, ?_⟩)
      calc
        sumInd x_m c_rem y ≤ ∑ _k ∈ Finset.univ.erase m, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by
            split_ifs <;> [exact zero_le_one; (simp only [indPair]; split_ifs <;> norm_num)]
        _ = ((M - 1 : ℕ) : ℝ) := by simp
        _ ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hindPair_meas : ∀ (x_m : X') (y : Y'),
        Measurable (fun x' : X' ↦ indPair x_m x' y) := fun x_m y ↦
      Measurable.ite
        (measurableSet_le measurable_const (hW_meas.comp (measurable_id.prodMk measurable_const)))
        measurable_const measurable_const
    have hrem_jensen : ∀ (x_m : X') (y : Y'),
        ∫ c_rem : ι_rem → X', sumInd x_m c_rem y ^ ρ ∂P_r ≤
          ((M : ℝ) * ∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ := fun x_m y ↦ by
      have hj := (integrable_and_integral_rpow_le (fun c_rem ↦ hsumInd_nonneg x_m c_rem y)
        (hsumInd_int x_m y) hρ₀ hρ₁).2
      have hlin : ∫ c_rem : ι_rem → X', sumInd x_m c_rem y ∂P_r =
          ((M - 1 : ℕ) : ℝ) * ∫ x' : X', indPair x_m x' y ∂P_X := by
        have hint_k : ∀ k ∈ Finset.univ.erase m,
            Integrable (fun c_rem : ι_rem → X' ↦
              if hk : k = m then (0 : ℝ) else indPair x_m (c_rem ⟨k, hk⟩) y) P_r :=
          fun k _ ↦ by
            by_cases hkm : k = m
            · simp [hkm]
            · simp only [dite_eq_right hkm]
              refine Integrable.of_mem_Icc 0 1
                ((hindPair_meas x_m y).comp
                  (measurable_pi_apply (⟨k, hkm⟩ : ι_rem))).aemeasurable
                (Filter.Eventually.of_forall fun c_rem ↦ ?_)
              simp only [indPair]
              split_ifs <;> norm_num
        rw [integral_finsetSum _ hint_k]
        have heach : ∀ k ∈ Finset.univ.erase m,
            (∫ c_rem : ι_rem → X',
              if hk : k = m then (0 : ℝ) else indPair x_m (c_rem ⟨k, hk⟩) y ∂P_r) =
              ∫ x' : X', indPair x_m x' y ∂P_X := fun k hk ↦ by
          have hkm : k ≠ m := Finset.ne_of_mem_erase hk
          simp only [dite_eq_right hkm]
          have hmp := measurePreserving_eval (fun _ : ι_rem ↦ P_X) (⟨k, hkm⟩ : ι_rem)
          rw [← hmp.map_eq,
            integral_map (measurable_pi_apply (⟨k, hkm⟩ : ι_rem)).aemeasurable
              (hindPair_meas x_m y).aestronglyMeasurable]
        rw [Finset.sum_congr rfl heach, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hle_M : ((M - 1 : ℕ) : ℝ) * ∫ x' : X', indPair x_m x' y ∂P_X ≤
          (M : ℝ) * ∫ x' : X', indPair x_m x' y ∂P_X := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x' ↦ by
          simp only [indPair]; split_ifs <;> norm_num)
        exact_mod_cast Nat.sub_le M 1
      exact hj.trans (Real.rpow_le_rpow (integral_nonneg fun c_rem ↦ hsumInd_nonneg x_m c_rem y)
        (hlin ▸ hle_M) hρ₀.le)
    have hmarkov_x : ∀ (x_m : X') {y : Y'},
        Integrable (fun x' : X' ↦ W x' y ^ (1 / (1 + ρ))) P_X →
        W x_m y * (∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ ≤
          W x_m y ^ (1 / (1 + ρ)) * gallagerInnerIntegral ρ P_X W y ^ ρ := fun x_m {y} hint_s ↦ by
      rcases (hW_nonneg x_m y).eq_or_lt with hw0 | hw_pos
      · simp only [← hw0, zero_mul]
        exact mul_nonneg (Real.rpow_nonneg le_rfl _)
          (Real.rpow_nonneg (gallagerInnerIntegral_nonneg ρ P_X y (fun x' ↦ hW_nonneg x' y)) ρ)
      · set s : ℝ := 1 / (1 + ρ)
        have hws_pos : 0 < W x_m y ^ s := Real.rpow_pos_of_pos hw_pos s
        have hind_le : ∀ x' : X', indPair x_m x' y ≤ W x' y ^ s / W x_m y ^ s := fun x' ↦ by
          simp only [indPair]
          split_ifs with hle
          · rw [one_le_div hws_pos]
            exact Real.rpow_le_rpow hw_pos.le hle hs_pos.le
          · exact div_nonneg (Real.rpow_nonneg (hW_nonneg x' y) s) hws_pos.le
        have hint_ind : Integrable (fun x' : X' ↦ indPair x_m x' y) P_X :=
          Integrable.of_mem_Icc 0 1 (hindPair_meas x_m y).aemeasurable
            (Filter.Eventually.of_forall fun x' ↦ by
              simp only [indPair]; split_ifs <;> norm_num)
        have hp_le : ∫ x' : X', indPair x_m x' y ∂P_X ≤
            gallagerInnerIntegral ρ P_X W y / W x_m y ^ s := by
          calc
            ∫ x' : X', indPair x_m x' y ∂P_X ≤
                ∫ x' : X', W x' y ^ s / W x_m y ^ s ∂P_X :=
              integral_mono hint_ind (hint_s.div_const _) hind_le
            _ = gallagerInnerIntegral ρ P_X W y / W x_m y ^ s := by
              rw [integral_div, gallagerInnerIntegral_def]
        have hp_rpow : (∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ ≤
            gallagerInnerIntegral ρ P_X W y ^ ρ / (W x_m y ^ s) ^ ρ := by
          rw [← Real.div_rpow
            (gallagerInnerIntegral_nonneg ρ P_X y (fun x' ↦ hW_nonneg x' y)) hws_pos.le]
          exact Real.rpow_le_rpow (integral_nonneg fun x' ↦ by
            simp only [indPair]; split_ifs <;> norm_num) hp_le hρ₀.le
        have hexp_eq : 1 - s * ρ = s := by
          simp only [s]
          field_simp [h1ρ_pos.ne']
          ring
        have hexp_ne : 1 - s * ρ ≠ 0 := by
          rw [hexp_eq]
          exact hs_pos.ne'
        calc
          W x_m y * (∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ
            ≤ W x_m y * (gallagerInnerIntegral ρ P_X W y ^ ρ / (W x_m y ^ s) ^ ρ) :=
              mul_le_mul_of_nonneg_left hp_rpow hw_pos.le
          _ = (W x_m y / (W x_m y ^ s) ^ ρ) * gallagerInnerIntegral ρ P_X W y ^ ρ := by ring
          _ = W x_m y ^ s * gallagerInnerIntegral ρ P_X W y ^ ρ := by
              congr 1
              rw [← Real.rpow_mul hw_pos.le, ← Real.rpow_one_sub' hw_pos.le hexp_ne, hexp_eq]
    have hinner_rem_meas : ∀ (x_m : X') (y : Y'),
        Measurable (fun c_rem : ι_rem → X' ↦ indErr (insertCodeword m x_m c_rem) y) :=
      fun x_m y ↦ by
        have hm1 : Measurable (fun c_rem : ι_rem → X' ↦ insertCodeword m x_m c_rem) := by
          refine Measurable.of_eval fun k ↦ ?_
          by_cases hkm : k = m
          · simp [insertCodeword, hkm]
          · simp only [insertCodeword, dite_eq_right hkm]
            exact measurable_pi_apply (⟨k, hkm⟩ : ι_rem)
        have hm2 : Measurable (fun c_rem : ι_rem → X' ↦
            mlDecoderOfDensity hM W (insertCodeword m x_m c_rem) y) :=
          hdec_meas.comp (hm1.prodMk measurable_const)
        exact Measurable.ite ((hm2 (measurableSet_singleton m)).compl)
          measurable_const measurable_const
    have hinner_rem_int : ∀ (x_m : X') (y : Y'),
        Integrable (fun c_rem : ι_rem → X' ↦ indErr (insertCodeword m x_m c_rem) y) P_r :=
      fun x_m y ↦
        Integrable.of_mem_Icc 0 1 (hinner_rem_meas x_m y).aemeasurable
          (Filter.Eventually.of_forall fun c_rem ↦ by
            simp only [indErr]; split_ifs <;> norm_num)
    have hrem_final : ∀ (x_m : X') {y : Y'},
        Integrable (fun x' : X' ↦ W x' y ^ (1 / (1 + ρ))) P_X →
        W x_m y * (∫ c_rem : ι_rem → X', indErr (insertCodeword m x_m c_rem) y ∂P_r) ≤
          (M : ℝ) ^ ρ * (W x_m y ^ (1 / (1 + ρ)) * gallagerInnerIntegral ρ P_X W y ^ ρ) :=
      fun x_m {y} hint_s ↦ by
        have hint_rpow := (integrable_and_integral_rpow_le (fun c_rem ↦ hsumInd_nonneg x_m c_rem y)
          (hsumInd_int x_m y) hρ₀ hρ₁).1
        have h1 : ∫ c_rem : ι_rem → X', indErr (insertCodeword m x_m c_rem) y ∂P_r ≤
            ((M : ℝ) * ∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ :=
          (integral_mono (hinner_rem_int x_m y) hint_rpow (fun c_rem ↦ hpt_bound x_m c_rem y)).trans
            (hrem_jensen x_m y)
        rw [Real.mul_rpow (Nat.cast_nonneg M) (integral_nonneg fun x' ↦ by
          simp only [indPair]; split_ifs <;> norm_num)] at h1
        calc
          W x_m y * (∫ c_rem : ι_rem → X', indErr (insertCodeword m x_m c_rem) y ∂P_r)
            ≤ W x_m y * ((M : ℝ) ^ ρ * (∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ) :=
              mul_le_mul_of_nonneg_left h1 (hW_nonneg x_m y)
          _ = (M : ℝ) ^ ρ * (W x_m y * (∫ x' : X', indPair x_m x' y ∂P_X) ^ ρ) := by ring
          _ ≤ (M : ℝ) ^ ρ * (W x_m y ^ (1 / (1 + ρ)) * gallagerInnerIntegral ρ P_X W y ^ ρ) :=
              mul_le_mul_of_nonneg_left (hmarkov_x x_m hint_s)
                (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
    let F : (Fin M → X') → Y' → ℝ≥0∞ := fun c y ↦
      ENNReal.ofReal (W (c m) y * indErr c y)
    have hF_meas : Measurable (Function.uncurry F) := by
      have h1 : Measurable (fun p : (Fin M → X') × Y' ↦ W (p.1 m) p.2) :=
        measurable_eval_channel hW_meas m
      have h2 : Measurable (fun p : (Fin M → X') × Y' ↦ indErr p.1 p.2) :=
        Measurable.ite ((hdec_meas (measurableSet_singleton m)).compl)
          measurable_const measurable_const
      exact ENNReal.measurable_ofReal.comp (h1.mul h2)
    have hlint_y : ∀ c : Fin M → X',
        ENNReal.ofReal (∫ y : Y', W (c m) y * indErr c y ∂P_Y) = ∫⁻ y : Y', F c y ∂P_Y := fun c ↦
      ofReal_integral_eq_lintegral_ofReal (hcy_bound m c).1 (Filter.Eventually.of_forall fun y ↦
        mul_nonneg (hW_nonneg (c m) y) (by simp only [indErr]; split_ifs <;> norm_num))
    have hlint_code_y : ∀ y : Y',
        ∫⁻ c : Fin M → X', F c y ∂(Measure.pi fun _ : Fin M ↦ P_X) =
          ∫⁻ x_m : X', ENNReal.ofReal (W x_m y *
            ∫ c_rem : ι_rem → X', indErr (insertCodeword m x_m c_rem) y ∂P_r) ∂P_X := fun y ↦ by
      have hmp_ins := measurePreserving_insertCodeword P_X m
      have hFy_meas : Measurable (fun c : Fin M → X' ↦ F c y) :=
        hF_meas.comp (measurable_id.prodMk measurable_const)
      rw [← hmp_ins.lintegral_comp hFy_meas,
        lintegral_prod (fun p : X' × (ι_rem → X') ↦ F (insertCodeword m p.1 p.2) y)
          (hFy_meas.comp hmp_ins.measurable).aemeasurable]
      refine lintegral_congr fun x_m ↦ ?_
      have hmul_eq : (fun c_rem : ι_rem → X' ↦ F (insertCodeword m x_m c_rem) y) =
          fun c_rem : ι_rem → X' ↦
            ENNReal.ofReal (W x_m y) * ENNReal.ofReal (indErr (insertCodeword m x_m c_rem) y) := by
        funext c_rem
        have hcm : insertCodeword m x_m c_rem m = x_m := by simp [insertCodeword]
        simp only [F, hcm]
        exact ENNReal.ofReal_mul (hW_nonneg x_m y)
      have hm_rem : Measurable
          (fun c_rem : ι_rem → X' ↦ ENNReal.ofReal (indErr (insertCodeword m x_m c_rem) y)) :=
        ENNReal.measurable_ofReal.comp (hinner_rem_meas x_m y)
      rw [hmul_eq, lintegral_const_mul _ hm_rem,
        ← ofReal_integral_eq_lintegral_ofReal (hinner_rem_int x_m y)
          (Filter.Eventually.of_forall fun c_rem ↦ by simp only [indErr]; split_ifs <;> norm_num),
        ← ENNReal.ofReal_mul (hW_nonneg x_m y)]
    have hae_y_bound : ∀ᵐ y ∂P_Y,
        ∫⁻ c : Fin M → X', F c y ∂(Measure.pi fun _ : Fin M ↦ P_X) ≤
          ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ (1 + ρ)) := by
      refine hae_int_y.mono fun y hy_int ↦ ?_
      have hint_s := (integrable_and_integral_rpow_le (fun x ↦ hW_nonneg x y) hy_int hs_pos hs_le).1
      rw [hlint_code_y y]
      have hstep1 : ∫⁻ x_m : X', ENNReal.ofReal (W x_m y *
          ∫ c_rem : ι_rem → X', indErr (insertCodeword m x_m c_rem) y ∂P_r) ∂P_X ≤
            ∫⁻ x_m : X', ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ ρ) *
              ENNReal.ofReal (W x_m y ^ (1 / (1 + ρ))) ∂P_X := by
        refine lintegral_mono fun x_m ↦ ?_
        have hle := hrem_final x_m hint_s
        have hrewrite :
            (M : ℝ) ^ ρ * (W x_m y ^ (1 / (1 + ρ)) * gallagerInnerIntegral ρ P_X W y ^ ρ) =
              ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ ρ) *
                W x_m y ^ (1 / (1 + ρ)) := by
          ring
        rw [hrewrite] at hle
        exact (ENNReal.ofReal_le_ofReal hle).trans_eq
          (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
            (Real.rpow_nonneg
              (gallagerInnerIntegral_nonneg ρ P_X y (fun x ↦ hW_nonneg x y)) ρ)))
      have hstep2 :
          ∫⁻ x_m : X', ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ ρ) *
            ENNReal.ofReal (W x_m y ^ (1 / (1 + ρ))) ∂P_X =
              ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ (1 + ρ)) := by
        have hm_x : Measurable (fun x_m : X' ↦ ENNReal.ofReal (W x_m y ^ (1 / (1 + ρ)))) :=
          ENNReal.measurable_ofReal.comp
            ((hW_meas.comp (measurable_id.prodMk measurable_const)).pow_const _)
        rw [lintegral_const_mul _ hm_x,
          ← ofReal_integral_eq_lintegral_ofReal hint_s
            (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hW_nonneg x y) _),
          ← gallagerInnerIntegral_def,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
            (Real.rpow_nonneg
              (gallagerInnerIntegral_nonneg ρ P_X y (fun x ↦ hW_nonneg x y)) ρ))]
        congr 1
        have hgi_nn := gallagerInnerIntegral_nonneg ρ P_X y (fun x ↦ hW_nonneg x y)
        calc
          ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ ρ) * gallagerInnerIntegral ρ P_X W y =
              (M : ℝ) ^ ρ * (gallagerInnerIntegral ρ P_X W y *
                gallagerInnerIntegral ρ P_X W y ^ ρ) := by ring
          _ = (M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ (1 + ρ) := by
              rw [← Real.rpow_one_add' hgi_nn (by linarith)]
      exact hstep1.trans_eq hstep2
    have hlint_total : ∫⁻ c : Fin M → X', ∫⁻ y : Y', F c y ∂P_Y ∂(Measure.pi fun _ : Fin M ↦ P_X) ≤
        ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y) := by
      rw [lintegral_lintegral_swap (f := F) hF_meas.aemeasurable]
      calc
        ∫⁻ y : Y', ∫⁻ c : Fin M → X', F c y ∂(Measure.pi fun _ : Fin M ↦ P_X) ∂P_Y ≤
            ∫⁻ y : Y', ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerInnerIntegral ρ P_X W y ^ (1 + ρ))
              ∂P_Y := lintegral_mono_ae hae_y_bound
        _ = ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_gal.const_mul _)
              (Filter.Eventually.of_forall fun y ↦
                mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
                  (Real.rpow_nonneg
                    (gallagerInnerIntegral_nonneg ρ P_X y (fun x ↦ hW_nonneg x y)) _)),
              integral_const_mul, ← gallagerIntegral_def]
    have hint_c : Integrable (fun c : Fin M → X' ↦ ∫ y : Y', W (c m) y * indErr c y ∂P_Y)
        (Measure.pi fun _ : Fin M ↦ P_X) := by
      have hind_p : Measurable (fun p : (Fin M → X') × Y' ↦ indErr p.1 p.2) :=
        Measurable.ite ((hdec_meas (measurableSet_singleton m)).compl)
          measurable_const measurable_const
      have h1 : Measurable (fun p : (Fin M → X') × Y' ↦ W (p.1 m) p.2 * indErr p.1 p.2) :=
        (measurable_eval_channel hW_meas m).mul hind_p
      exact Integrable.of_mem_Icc 0 1 h1.stronglyMeasurable.integral_prod_right'.aemeasurable
        (Filter.Eventually.of_forall fun c ↦
          ⟨integral_nonneg fun y ↦ mul_nonneg (hW_nonneg (c m) y)
            (by simp only [indErr]; split_ifs <;> norm_num), (hcy_bound m c).2⟩)
    have hofReal_lhs : ENNReal.ofReal
        (∫ c : Fin M → X', ∫ y : Y', W (c m) y * indErr c y ∂P_Y
          ∂(Measure.pi fun _ : Fin M ↦ P_X)) ≤
        ENNReal.ofReal ((M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_c (Filter.Eventually.of_forall fun c ↦
        integral_nonneg fun y ↦ mul_nonneg (hW_nonneg (c m) y)
          (by simp only [indErr]; split_ifs <;> norm_num))]
      simpa only [hlint_y] using hlint_total
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
      (gallagerIntegral_nonneg ρ P_X hW_nonneg P_Y))).mp hofReal_lhs
  have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun c : Fin M → X' ↦
        ∫ y : Y', W (c m) y *
          (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0) ∂P_Y)
        (Measure.pi fun _ : Fin M ↦ P_X) := fun m _ ↦ by
    have hind_p : Measurable (fun p : (Fin M → X') × Y' ↦
        if mlDecoderOfDensity hM W p.1 p.2 ≠ m then (1 : ℝ) else 0) :=
      Measurable.ite ((hdec_meas (measurableSet_singleton m)).compl)
        measurable_const measurable_const
    have h1 : Measurable (fun p : (Fin M → X') × Y' ↦
        W (p.1 m) p.2 * (if mlDecoderOfDensity hM W p.1 p.2 ≠ m then (1 : ℝ) else 0)) :=
      (measurable_eval_channel hW_meas m).mul hind_p
    refine Integrable.of_mem_Icc 0 1 h1.stronglyMeasurable.integral_prod_right'.aemeasurable
      (Filter.Eventually.of_forall fun c ↦ ?_)
    exact ⟨integral_nonneg fun y ↦ mul_nonneg (hW_nonneg (c m) y)
        (by by_cases hm : mlDecoderOfDensity hM W c y = m <;> simp [hm]),
      (hcy_bound m c).2⟩
  rw [integral_const_mul, integral_finsetSum _ hint_m]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    (M : ℝ)⁻¹ * ∑ m : Fin M,
        ∫ c : Fin M → X',
          (∫ y : Y', W (c m) y *
            (if mlDecoderOfDensity hM W c y ≠ m then (1 : ℝ) else 0) ∂P_Y)
          ∂(Measure.pi fun _ : Fin M ↦ P_X)
      ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, ((M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hper_m m) (inv_nonneg.mpr hM_pos.le)
    _ = (M : ℝ) ^ ρ * gallagerIntegral ρ P_X W P_Y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hM_pos.ne', one_mul]

/-- **Gallager's Random Coding Theorem**: for blocklength `n ≥ 1`, message count `M ≥ 1`, order
`0 ≤ ρ ≤ 1`, input probability measure `μX`, `σ`-finite output reference measure `ν`, and jointly
measurable normalized transition density `w : X → Y → ℝ`, there exist a codebook
`c : Fin M → (Fin n → X)` and a measurable decoder `g : (Fin n → Y) → Fin M` whose average
decoding error probability is at most
$\exp\bigl(-n\,(E_0(\rho, \mu_X, w, \nu) - \tfrac{\rho}{n}\log M)\bigr)$. -/
theorem exists_code_avgErr_le_gallager {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (μX : Measure X) [IsProbabilityMeasure μX] (ν : Measure Y) [SigmaFinite ν]
    {w : X → Y → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_int : ∀ x, ∫ y, w x y ∂ν = 1) :
    ∃ (c : Fin M → (Fin n → X)) (g : (Fin n → Y) → Fin M),
      Measurable g ∧
        (M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ y : Fin n → Y, wProd n w (c m) y * (if g y ≠ m then (1 : ℝ) else 0)
            ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
          Real.exp (-(n : ℝ) * (gallagerE0 ρ μX w ν - (ρ / (n : ℝ)) * Real.log (M : ℝ))) := by
  let P_X : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ μX
  let P_Y : Measure (Fin n → Y) := Measure.pi fun _ : Fin n ↦ ν
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · have hnonempty : Nonempty (Fin M → (Fin n → X)) := by
      by_contra hempty
      have h0 : (Measure.pi fun _ : Fin M ↦ P_X) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty), measure_empty]
      rw [measure_univ] at h0
      exact one_ne_zero h0
    obtain ⟨c₀⟩ := hnonempty
    let g₀ : (Fin n → Y) → Fin M := fun _ ↦ ⟨0, by omega⟩
    refine ⟨c₀, g₀, measurable_const, ?_⟩
    rw [gallagerE0_zero hw_meas hw_nonneg hw_int]
    simp only [zero_div, zero_mul, sub_self, mul_zero, Real.exp_zero]
    have hterm : ∀ m : Fin M,
        ∫ y : Fin n → Y, wProd n w (c₀ m) y * (if g₀ y ≠ m then (1 : ℝ) else 0) ∂P_Y ≤ 1 :=
      fun m ↦ (integral_channel_mul_ind_le_one P_Y
        ((measurable_wProd n hw_meas).comp (measurable_const.prodMk measurable_id))
        (wProd_nonneg n hw_nonneg (c₀ m)) (integral_wProd_eq_one hw_int n (c₀ m))
        (Measurable.ite ((measurable_const (measurableSet_singleton m)).compl)
          measurable_const measurable_const)
        (fun y ↦ by by_cases hm : (⟨0, by omega⟩ : Fin M) = m <;> simp [hm])).2
    calc
      (M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ y : Fin n → Y, wProd n w (c₀ m) y * (if g₀ y ≠ m then (1 : ℝ) else 0) ∂P_Y
        ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m)
            (inv_nonneg.mpr hM_pos.le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hM_pos.ne']
  · let avgErr : (Fin M → (Fin n → X)) → ℝ := fun c ↦
      (M : ℝ)⁻¹ * ∑ m : Fin M,
        ∫ y : Fin n → Y, wProd n w (c m) y *
          (if mlDecoderOfDensity hM (wProd n w) c y ≠ m then (1 : ℝ) else 0) ∂P_Y
    have hexp := singleShot_random_coding_expectation hM P_X P_Y (measurable_wProd n hw_meas)
      (wProd_nonneg n hw_nonneg) (integral_wProd_eq_one hw_int n) hρ_pos hρ₁
    rw [gallagerIntegral_wProd ρ μX ν hw_nonneg n] at hexp
    have hint_avg : Integrable avgErr (Measure.pi fun _ : Fin M ↦ P_X) := by
      have hdec_meas := measurable_mlDecoderOfDensity hM (measurable_wProd n hw_meas)
      refine (integrable_finsetSum Finset.univ fun m _ ↦ ?_).const_mul _
      have hm_prod : Measurable (fun p : (Fin M → (Fin n → X)) × (Fin n → Y) ↦
          wProd n w (p.1 m) p.2 *
            (if mlDecoderOfDensity hM (wProd n w) p.1 p.2 ≠ m then (1 : ℝ) else 0)) := by
        have hm_pair :
            Measurable (fun p : (Fin M → (Fin n → X)) × (Fin n → Y) ↦ (p.1 m, p.2)) :=
          ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
        refine Measurable.mul ?_ ?_
        · exact (measurable_wProd n hw_meas).comp hm_pair
        · exact Measurable.ite ((hdec_meas (measurableSet_singleton m)).compl)
            measurable_const measurable_const
      refine Integrable.of_mem_Icc 0 1 hm_prod.stronglyMeasurable.integral_prod_right'.aemeasurable
        (Filter.Eventually.of_forall fun c ↦ ?_)
      exact ⟨integral_nonneg fun y ↦ mul_nonneg (wProd_nonneg n hw_nonneg (c m) y)
        (by by_cases hm : mlDecoderOfDensity hM (wProd n w) c y = m <;> simp [hm]),
        (integral_channel_mul_ind_le_one P_Y
          ((measurable_wProd n hw_meas).comp (measurable_const.prodMk measurable_id))
          (wProd_nonneg n hw_nonneg (c m)) (integral_wProd_eq_one hw_int n (c m))
          (Measurable.ite (((hdec_meas.comp (measurable_const.prodMk measurable_id))
            (measurableSet_singleton m)).compl) measurable_const measurable_const)
          (fun y ↦ by by_cases hm : mlDecoderOfDensity hM (wProd n w) c y = m <;> simp [hm])).2⟩
    have hexists_c : ∃ c : Fin M → (Fin n → X),
        avgErr c ≤ (M : ℝ) ^ ρ * gallagerIntegral ρ μX w ν ^ n := by
      by_contra hnot
      push Not at hnot
      set B : ℝ := (M : ℝ) ^ ρ * gallagerIntegral ρ μX w ν ^ n
      have hnonneg : ∀ c, 0 ≤ avgErr c - B := fun c ↦ sub_nonneg.mpr (hnot c).le
      have hint_diff : Integrable (fun c ↦ avgErr c - B) (Measure.pi fun _ : Fin M ↦ P_X) :=
        hint_avg.sub (integrable_const B)
      have hint_le_zero : ∫ c, (avgErr c - B) ∂(Measure.pi fun _ : Fin M ↦ P_X) ≤ 0 := by
        rw [integral_sub hint_avg (integrable_const B), integral_const, probReal_univ, one_smul]
        linarith
      have hint_eq_zero : ∫ c, (avgErr c - B) ∂(Measure.pi fun _ : Fin M ↦ P_X) = 0 :=
        le_antisymm hint_le_zero (integral_nonneg hnonneg)
      have hae_zero : (fun c ↦ avgErr c - B) =ᵐ[Measure.pi fun _ : Fin M ↦ P_X] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hint_diff).mp
          hint_eq_zero
      obtain ⟨c, hc0⟩ := hae_zero.exists
      simp only [Pi.zero_apply, sub_eq_zero] at hc0
      exact (hnot c).ne' hc0
    obtain ⟨c, hc⟩ := hexists_c
    refine ⟨c, mlDecoderOfDensity hM (wProd n w) c,
      (measurable_mlDecoderOfDensity hM (measurable_wProd n hw_meas)).comp
        (measurable_const.prodMk measurable_id), ?_⟩
    refine hc.trans ?_
    rcases (gallagerIntegral_nonneg ρ μX hw_nonneg ν).eq_or_lt with hI0 | hI_pos
    · rw [← hI0, zero_pow (by omega : n ≠ 0), mul_zero]
      exact Real.exp_nonneg _
    · have hI_eq : gallagerIntegral ρ μX w ν = Real.exp (-gallagerE0 ρ μX w ν) := by
        rw [gallagerE0_def, neg_neg, Real.exp_log hI_pos]
      have hM_eq : (M : ℝ) ^ ρ = Real.exp (ρ * Real.log (M : ℝ)) := by
        rw [Real.rpow_def_of_pos hM_pos, mul_comm]
      rw [hI_eq, hM_eq, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have halg : ρ * Real.log (M : ℝ) + (n : ℝ) * -gallagerE0 ρ μX w ν =
          -(n : ℝ) * (gallagerE0 ρ μX w ν - (ρ / (n : ℝ)) * Real.log (M : ℝ)) := by
        field_simp [hn_ne]
        ring
      exact le_of_eq halg

end RandomCoding

/-! ### Discrete memoryless channel specialization and derivative at $\rho = 0$ -/

section DiscreteSpecialization

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have h1 : (q.toMeasure Set.univ).toReal = 1 := by simp
  rw [← Finset.coe_univ, ← sum_measure_singleton (μ := q.toMeasure) (s := Finset.univ),
    ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _)] at h1
  simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using h1

private lemma integral_pmf_toMeasure_eq_sum {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) (f : X → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑ x : X, (p x).toReal * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), smul_eq_mul]

private lemma integral_count_eq_sum {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (g : Y → ℝ) :
    ∫ y, g y ∂Measure.count = ∑ y : Y, g y := by
  rw [integral_fintype Integrable.of_finite]
  simp

private lemma integral_pi_count_eq_sum {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : ℕ) (h : (Fin n → Y) → ℝ) :
    ∫ y : Fin n → Y, h y ∂(Measure.pi fun _ : Fin n ↦ Measure.count) = ∑ y : Fin n → Y, h y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsing : ({y} : Set (Fin n → Y)) = Set.univ.pi fun i : Fin n ↦ ({y i} : Set Y) := by
    ext z
    simp [funext_iff]
  rw [measureReal_def, hsing, Measure.pi_pi]
  simp

/-- **Gallager's Random Coding Bound for Discrete Memoryless Channels**: for finite alphabets
`X, Y`, input `PMF` `p : PMF X`, discrete channel `W : DiscreteChannel X Y`, blocklength `n ≥ 1`,
message count `M ≥ 1`, and order `0 ≤ ρ ≤ 1`, there exists an `(n, M)` deterministic block code
`C : ChannelBlockCode X Y n M` whose average block error probability satisfies
`avgBlockError W C ≤ exp (-n * (E_0(ρ, p, W) - (ρ / n) * log M))`. -/
theorem exists_channelBlockCode_avgBlockError_le_gallager
    {X Y : Type*} [Finite X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    ∃ C : ChannelBlockCode X Y n M,
      avgBlockError W C ≤
        Real.exp (-(n : ℝ) *
          (gallagerE0 ρ p.toMeasure (fun x y ↦ (W x y).toReal) Measure.count -
            (ρ / (n : ℝ)) * Real.log (M : ℝ))) := by
  let _ : Fintype X := Fintype.ofFinite X
  let w : X → Y → ℝ := fun x y ↦ (W x y).toReal
  have hw_meas : Measurable (Function.uncurry w) := measurable_of_countable _
  have hw_nonneg : ∀ x y, 0 ≤ w x y := fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_int : ∀ x, ∫ y, w x y ∂Measure.count = 1 := fun x ↦ by
    rw [integral_count_eq_sum]
    exact pmf_sum_toReal_eq_one (W x)
  obtain ⟨c, g, _, hbound⟩ :=
    exists_code_avgErr_le_gallager hn hM hρ₀ hρ₁ p.toMeasure Measure.count hw_meas hw_nonneg hw_int
  refine ⟨⟨c, g⟩, ?_⟩
  have havg : avgBlockError W ⟨c, g⟩ =
      (M : ℝ)⁻¹ * ∑ m : Fin M,
        ∫ y : Fin n → Y, wProd n w (c m) y * (if g y ≠ m then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin n ↦ Measure.count) := by
    rw [avgBlockError_def, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [codeWordError_def, integral_pi_count_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hprod : wProd n w (c m) y = (dmcExtend n W (c m) y).toReal := by
      rw [wProd_apply, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    rw [hprod]
    split_ifs <;> ring
  rw [havg]
  exact hbound

/-- **Derivative of Gallager's error exponent at $\rho = 0$**: for a finite-alphabet discrete
channel `W : DiscreteChannel X Y` with strictly positive entries `(W x y).toReal > 0` and input
distribution `p : PMF X`, the derivative of $\rho \mapsto E_0(\rho, p, W)$ at $\rho = 0$ equals
`channelMutualInfo p W * Real.log 2` (mutual information in nats). -/
theorem hasDerivAt_gallagerE0_zero_discrete
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (hw_pos : ∀ x y, 0 < (W x y).toReal) :
    HasDerivAt
      (fun ρ ↦ gallagerE0 ρ p.toMeasure (fun x y ↦ (W x y).toReal) Measure.count)
      (channelMutualInfo p W * Real.log 2) 0 := by
  let w : X → Y → ℝ := fun x y ↦ (W x y).toReal
  let A : Y → ℝ → ℝ := fun y ρ ↦ ∑ x : X, (p x).toReal * w x y ^ (1 / (1 + ρ))
  let A' : Y → ℝ := fun y ↦ ∑ x : X, (p x).toReal * (-(w x y * Real.log (w x y)))
  have h1_deriv : HasDerivAt (fun ρ : ℝ ↦ 1 + ρ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hinv_deriv : HasDerivAt (fun ρ : ℝ ↦ 1 / (1 + ρ)) (-1) 0 := by
    have hi := h1_deriv.fun_inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)
    simpa only [one_div, add_zero, one_pow, div_one] using hi
  have hA_deriv : ∀ y : Y, HasDerivAt (A y) (A' y) 0 := fun y ↦ by
    have hterm : ∀ x : X,
        HasDerivAt (fun ρ : ℝ ↦ (p x).toReal * w x y ^ (1 / (1 + ρ)))
          ((p x).toReal * (-(w x y * Real.log (w x y)))) 0 := fun x ↦ by
      have hr := HasDerivAt.const_rpow (hw_pos x y) hinv_deriv
      convert hr.const_mul (p x).toReal using 1
      simp only [add_zero, div_one, Real.rpow_one]
      ring
    simpa [A, A'] using HasDerivAt.fun_sum fun x _ ↦ hterm x
  have hA_zero : ∀ y : Y, A y 0 = (channelOutputPMF p W y).toReal := fun y ↦ by
    simp [A, w, toReal_channelOutputPMF_apply]
  have hq_pos : ∀ y : Y, 0 < (channelOutputPMF p W y).toReal := fun y ↦ by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hp₀ : 0 < (p x₀).toReal := ENNReal.toReal_pos hx₀ (p.apply_ne_top x₀)
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hp₀ (hw_pos x₀ y))
      (Finset.single_le_sum (f := fun x : X ↦ (p x).toReal * (W x y).toReal)
        (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.mem_univ x₀))
  let B' : Y → ℝ := fun y ↦
    A' y + (channelOutputPMF p W y).toReal * Real.log (channelOutputPMF p W y).toReal
  have hB_deriv : ∀ y : Y, HasDerivAt (fun ρ : ℝ ↦ A y ρ ^ (1 + ρ)) (B' y) 0 := fun y ↦ by
    have hpos : 0 < A y 0 := by rw [hA_zero y]; exact hq_pos y
    have hr := (hA_deriv y).rpow h1_deriv hpos
    convert hr using 1
    simp only [B', hA_zero y, add_zero, sub_self, Real.rpow_zero, Real.rpow_one]
    ring
  have hI_eq : (fun ρ : ℝ ↦ gallagerIntegral ρ p.toMeasure w Measure.count) =
      fun ρ : ℝ ↦ ∑ y : Y, A y ρ ^ (1 + ρ) := by
    funext ρ
    rw [gallagerIntegral_def, integral_count_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [gallagerInnerIntegral_def, integral_pmf_toMeasure_eq_sum]
  have hI_zero : (∑ y : Y, A y 0 ^ (1 + (0 : ℝ))) = 1 := by
    simp only [hA_zero, add_zero, Real.rpow_one]
    exact pmf_sum_toReal_eq_one (channelOutputPMF p W)
  have hI_deriv : HasDerivAt (fun ρ : ℝ ↦ gallagerIntegral ρ p.toMeasure w Measure.count)
      (∑ y : Y, B' y) 0 := by
    rw [hI_eq]
    simpa using HasDerivAt.fun_sum fun y _ ↦ hB_deriv y
  have hE0_deriv : HasDerivAt
      (fun ρ : ℝ ↦ gallagerE0 ρ p.toMeasure w Measure.count)
      (-(∑ y : Y, B' y)) 0 := by
    have hI0_eq : gallagerIntegral 0 p.toMeasure w Measure.count = 1 :=
      (congr_fun hI_eq 0).trans hI_zero
    have hlog := hI_deriv.log (by rw [hI0_eq]; exact one_ne_zero)
    rw [hI0_eq, div_one] at hlog
    simpa [gallagerE0_def] using hlog.fun_neg
  have hval : -(∑ y : Y, B' y) = channelMutualInfo p W * Real.log 2 := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hB_sum : -(∑ y : Y, B' y) =
        ∑ x : X, ∑ y : Y,
          (p x).toReal * w x y *
            (Real.log (w x y) - Real.log (channelOutputPMF p W y).toReal) := by
      have hterm_y : ∀ y : Y,
          -B' y = ∑ x : X,
            (p x).toReal * w x y *
              (Real.log (w x y) - Real.log (channelOutputPMF p W y).toReal) := fun y ↦ by
        simp only [B', A', toReal_channelOutputPMF_apply, w, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      simp_rw [← Finset.sum_neg_distrib, hterm_y]
      rw [Finset.sum_comm]
    rw [hB_sum, channelMutualInfo_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.logb, Real.log_div (hw_pos x y).ne' (hq_pos y).ne', mul_div_assoc',
      div_mul_cancel₀ _ hlog2_ne]
  rwa [hval] at hE0_deriv

end DiscreteSpecialization

end

end InformationTheory
