module

public import PaperLib.Analysis.SineType.Basic
public import Mathlib.Analysis.Fourier.Convolution

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Fourier.Convolution

/-!
# Band-Limited Products and Levin's Lagrange Interpolation for Simple Sine-Type Functions

Building on the sine-type entire function infrastructure of `PaperLib.Analysis.SineType.Basic`,
the unitary angular-frequency Bochner–Plancherel framework of
`PaperLib.Analysis.Fourier.BandLimited`, and the circular residue theorem
`TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg`, this module proves:

1. **Product and truncated-filter bandwidth stability** (`MeasureTheory.IsBandLimited.mul`,
   `MeasureTheory.continuous_bochnerFourierInv_indicator_sub_left`,
   `MeasureTheory.isBandLimited_bochnerFourierInv_indicator_sub_left`,
   `MeasureTheory.IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_add`,
   `MeasureTheory.IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_of_bandwidth`):
   pointwise multiplication of angular band-limited functions adds bandwidths via the
   angular-frequency convolution identity `MeasureTheory.bochnerFourierInv_mul_convolution_eq`, and
   multiplying $f \in B_\delta$ by a reflected spectrally truncated $L^2$ kernel
   $x \mapsto G(t - x)$ supported in $[-\tau, \tau]$ (or $[\delta - \sigma, \sigma - \delta]$)
   produces a continuous function in $B_{\delta + \tau}(\mathbb{R})$ (respectively
   $B_\sigma(\mathbb{R})$), with the classical $\sigma = \pi$ specialization included.
2. **Angular-frequency Paley–Wiener entire extension** (`MeasureTheory.bochnerFourierExt`): the
   entire holomorphic continuation of any $f \in B_\delta(\mathbb{R})$ with exponential type
   $\delta$ and uniform circle decay
   $\int_0^{2\pi} e^{-\delta |R_k \sin\theta|} |F(R_k e^{i\theta})|\,d\theta \to 0$ as
   $R_k \to \infty$.
3. **Levin's Lagrange interpolation theorem**
   (`Complex.IsSimpleSineType.hasSum_lagrangeInterpolation` and
   `Complex.IsSimpleSineType.tsum_lagrangeInterpolation`): for every simple sine-type entire
   function $F$ of exponential type $\delta > 0$ with real zeros $(\lambda_j)_{j \in \mathbb{Z}}$
   and every continuous function $f \in B_\delta(\mathbb{R})$, the Lagrange interpolation series
   $$f(x) = \sum_{j \in \mathbb{Z}} f(\lambda_j)\, \frac{F(x)}{F'(\lambda_j)(x - \lambda_j)}$$
   converges unconditionally in $\mathbb{C}$ for every $x \in \mathbb{R}$, with uniform $\ell^1$
   norm bound controlled by $\|f\|_{L^2(\mathbb{R})}$
   (`Complex.IsSimpleSineType.exists_tsum_norm_mul_lagrangeKernel_le`).
4. **Classical Whittaker–Shannon–Kotelnikov theorem** (`Complex.hasSum_sin_pi_lagrangeKernel`):
   instantiation at $F(z) = \sin(\pi z)$ for continuous $\pi$-band-limited signals.

## Main declarations

* `MeasureTheory.bochnerFourierInv_mul_convolution_eq`,
  `MeasureTheory.IsBandLimited.integrable_mul`, `MeasureTheory.IsBandLimited.memLp_two_mul`,
  `MeasureTheory.IsBandLimited.mul`,
  `MeasureTheory.continuous_bochnerFourierInv_indicator_sub_left`,
  `MeasureTheory.isBandLimited_bochnerFourierInv_indicator_sub_left`,
  `MeasureTheory.bochnerFourierInv_indicator_sub_left_continuous_and_isBandLimited`,
  `MeasureTheory.continuous_mul_bochnerFourierInv_indicator_sub_left`,
  `MeasureTheory.IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_add`,
  `MeasureTheory.IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_of_bandwidth`,
  `MeasureTheory.IsBandLimited.mul_bochnerFourierInv_indicator_sub_left`: angular-frequency
  convolution theorem, band-limited product stability, and reflected spectral truncation.
* `MeasureTheory.bochnerFourierExt`, `MeasureTheory.bochnerFourierExt_def`,
  `MeasureTheory.bochnerFourierExt_apply`, `MeasureTheory.bochnerFourierExt_eq`,
  `MeasureTheory.differentiable_bochnerFourierExt`,
  `MeasureTheory.IsBandLimited.eq_bochnerFourierExt_of_continuous`: entire extension of angular
  band-limited functions.
* `Complex.IsSineType.finite_abs_le`, `Complex.IsSineType.exists_circle_avoiding`: uniform zero
  finiteness and radius-avoidance lemma for separated real zero sequences.
* `Complex.IsSimpleSineType.summable_norm_mul_lagrangeKernel`,
  `Complex.IsSimpleSineType.exists_tsum_norm_mul_lagrangeKernel_le`,
  `Complex.IsSimpleSineType.hasSum_lagrangeInterpolation`,
  `Complex.IsSimpleSineType.tsum_lagrangeInterpolation`,
  `Complex.IsSimpleSineType.hasSum_lagrangeInterpolation_of_isRealBandLimited`: unconditional
  Lagrange interpolation for simple sine-type entire functions.
* `Complex.hasSum_sin_pi_lagrangeKernel`: Whittaker–Shannon–Kotelnikov interpolation theorem.
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### 1. Angular-frequency convolution and band-limited products -/

section BandLimitedProducts

private lemma coeFn_bochnerFourier_eq_of_ae_eq_bochnerFourierInv
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : Lp (α := E) H 2 volume} {h : E → H} (hh : Integrable h volume)
    (hu : (u : E → H) =ᵐ[volume] bochnerFourierInv h) :
    (⇑(Lp.bochnerPlancherelEquiv E H u) : E → H) =ᵐ[volume] h := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hsDil_eq : |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) = c := by
    dsimp only [c]
    rw [abs_of_pos (inv_pos.mpr hpi_pos), Real.inv_rpow hpi_pos.le, ← Real.rpow_neg hpi_pos.le]
    congr 1; ring
  have hpi_c : (2 * Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * c = 1 := by
    rw [← Real.rpow_add hpi_pos,
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  let hScaled : E → H := fun η : E ↦
    ((2 * Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • h ((2 * Real.pi) • η)
  have hhScaled_int : Integrable hScaled volume := (hh.comp_smul hpi_ne).smul _
  have hu_inv : (u : E → H) =ᵐ[volume] 𝓕⁻ hScaled := by
    filter_upwards [hu] with x hx
    rw [hx, bochnerFourierInv_eq_smul_fourierInv]
    change c • 𝓕⁻ h ((2 * Real.pi)⁻¹ • x) = 𝓕⁻ hScaled x
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    have hinner_lhs : ∀ v : E, 2 * Real.pi * ⟪v, (2 * Real.pi)⁻¹ • x⟫_ℝ = ⟪v, x⟫_ℝ := fun v ↦ by
      rw [real_inner_smul_right]; field_simp [hpi_ne]
    simp_rw [hinner_lhs]
    have hchg := Measure.integral_comp_smul (volume : Measure E)
      (fun η : E ↦ Complex.exp ((⟪η, x⟫_ℝ : ℂ) * Complex.I) • h η) (2 * Real.pi)
    have hint_eq : ∫ η : E, Complex.exp ((⟪η, x⟫_ℝ : ℂ) * Complex.I) • h η =
        |(2 * Real.pi) ^ Module.finrank ℝ E| •
          ∫ η : E, Complex.exp ((⟪(2 * Real.pi) • η, x⟫_ℝ : ℂ) * Complex.I) •
            h ((2 * Real.pi) • η) := by
      have hnz : |(2 * Real.pi) ^ Module.finrank ℝ E| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero _ hpi_ne)
      have hmul := congrArg (|(2 * Real.pi) ^ Module.finrank ℝ E| • ·) hchg
      simpa [smul_smul, abs_inv, mul_inv_cancel₀ hnz] using hmul.symm
    have hcoeff : c * |(2 * Real.pi) ^ Module.finrank ℝ E| =
        (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [abs_pow, abs_of_pos hpi_pos, ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_add hpi_pos]
      congr 1; ring
    rw [hint_eq, smul_smul, hcoeff, ← integral_smul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only [hScaled]
    rw [smul_comm]
    congr 2
    have hsym : ⟪(2 * Real.pi) • η, x⟫_ℝ = 2 * Real.pi * ⟪η, x⟫_ℝ :=
      real_inner_smul_left η x (2 * Real.pi)
    rw [hsym]
  let fLp : Lp (α := E) H 2 volume := Lp.fourierTransformₗᵢ E H u
  have hF_eq : (fLp : E → H) =ᵐ[volume] hScaled := by
    have hF_dist :
        ((fLp : Lp (α := E) H 2 volume) : TemperedDistribution E H) =
          ((hhScaled_int.toL1 hScaled : Lp (α := E) H 1 volume) :
            TemperedDistribution E H) := by
      have hu_dist : (u : TemperedDistribution E H) =
          𝓕⁻ ((hhScaled_int.toL1 hScaled : Lp (α := E) H 1 volume) :
            TemperedDistribution E H) := by
        ext φ
        rw [Lp.fourierInv_toTemperedDistribution_apply _ hhScaled_int hhScaled_int.coeFn_toL1,
          Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (hu_inv.mono fun x hx ↦ by simp only [hx])
      change ((𝓕 u : Lp (α := E) H 2 volume) : TemperedDistribution E H) = _
      rw [← Lp.fourier_toTemperedDistribution_eq, hu_dist, FourierTransform.fourier_fourierInv_eq]
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hhScaled_int.locallyIntegrable fun φ ↦ ?_
    rw [hF_dist, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hhScaled_int.coeFn_toL1.mono fun x hx ↦ by simp only [hx])
  have hqmp := Measure.quasiMeasurePreserving_smul (E := E) volume (inv_ne_zero hpi_ne)
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ (inv_ne_zero hpi_ne) fLp
  filter_upwards [hdil, hqmp.ae_eq_comp hF_eq] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ2
  have hboch : Lp.bochnerPlancherelEquiv E H u =
      Lp.dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ (inv_ne_zero hpi_ne) fLp := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  rw [hboch, hξ1, hξ2, hsDil_eq]
  dsimp only [hScaled]
  rw [smul_smul, mul_comm c _, hpi_c, one_smul, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]

/-- **Angular-frequency convolution theorem for `bochnerFourierInv`**: for integrable
`f₁, f₂ : E → R`, `bochnerFourierInv (f₁ ⋆[mul ℂ R] f₂) x` equals
`(2π) ^ (dim E / 2) • (bochnerFourierInv f₁ x * bochnerFourierInv f₂ x)`. -/
theorem bochnerFourierInv_mul_convolution_eq
    {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedRing R] [NormedSpace ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [CompleteSpace R]
    {f₁ f₂ : E → R} (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (x : E) :
    bochnerFourierInv (f₁ ⋆[mul ℂ R] f₂) x =
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (bochnerFourierInv f₁ x * bochnerFourierInv f₂ x) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hc_mul : ((2 * Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (c * c) = c := by
    dsimp only [c]
    rw [← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos]
    congr 1; ring
  rw [bochnerFourierInv_eq_smul_fourierInv, Real.fourierInv_mul_convolution_eq hf₁ hf₂,
    bochnerFourierInv_eq_smul_fourierInv, bochnerFourierInv_eq_smul_fourierInv,
    smul_mul_smul_comm, smul_smul, hc_mul]

/-- The pointwise product of two angular `IsBandLimited` functions on `E` is integrable. -/
theorem IsBandLimited.integrable_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ₁ σ₂ : ℝ} {f g : E → ℂ} (hf : IsBandLimited σ₁ f) (hg : IsBandLimited σ₂ g) :
    Integrable (fun x ↦ f x * g x) volume :=
  hf.memLp_two.integrable_mul hg.memLp_two

/-- The pointwise product of two angular `IsBandLimited` functions on `E` belongs to `L²`. -/
theorem IsBandLimited.memLp_two_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ₁ σ₂ : ℝ} {f g : E → ℂ} (hf : IsBandLimited σ₁ f) (hg : IsBandLimited σ₂ g) :
    MemLp (fun x ↦ f x * g x) 2 volume := by
  set fHat : E → ℂ := (Lp.bochnerPlancherelEquiv E ℂ (hf.memLp_two.toLp f) : E → ℂ)
  have hfHat_int : Integrable fHat volume := hf.lp_isBandLimited.integrable_bochnerPlancherelEquiv
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let C : ℝ := c * ∫ ξ : E, ‖fHat ξ‖
  refine (hg.memLp_two.norm.const_mul C).mono'
    (hf.memLp_two.aestronglyMeasurable.mul hg.memLp_two.aestronglyMeasurable) ?_
  filter_upwards [hf.memLp_two.coeFn_toLp,
    hf.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv] with x hx1 hx2
  rw [norm_mul, ← hx1, hx2]
  have hbd : ‖bochnerFourierInv fHat x‖ ≤ C := by
    rw [bochnerFourierInv_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae ?_ hfHat_int.norm (.of_forall fun ξ ↦ ?_))) (by positivity)
    · have hexp_cont : Continuous (fun ξ : E ↦ Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)) := by
        fun_prop
      refine hfHat_int.norm.mono'
        ((hexp_cont.aestronglyMeasurable.smul hfHat_int.aestronglyMeasurable).norm)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_norm, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · dsimp only [smul_eq_mul]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_right hbd (norm_nonneg (g x))

/-- **Bandwidth addition under pointwise multiplication**: if `f` is `σ₁`-band-limited and `g` is
`σ₂`-band-limited (in angular frequency), then `x ↦ f x * g x` is `(σ₁ + σ₂)`-band-limited. -/
theorem IsBandLimited.mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ₁ σ₂ : ℝ} {f g : E → ℂ} (hf : IsBandLimited σ₁ f) (hg : IsBandLimited σ₂ g) :
    IsBandLimited (σ₁ + σ₂) (fun x ↦ f x * g x) := by
  have hmem := hf.memLp_two_mul hg
  refine (isBandLimited_iff_lp hmem).mpr ?_
  set fHat : E → ℂ := (Lp.bochnerPlancherelEquiv E ℂ (hf.memLp_two.toLp f) : E → ℂ)
  set gHat : E → ℂ := (Lp.bochnerPlancherelEquiv E ℂ (hg.memLp_two.toLp g) : E → ℂ)
  have hfHat_int : Integrable fHat volume := hf.lp_isBandLimited.integrable_bochnerPlancherelEquiv
  have hgHat_int : Integrable gHat volume := hg.lp_isBandLimited.integrable_bochnerPlancherelEquiv
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let h : E → ℂ := fun ξ ↦ c • (fHat ⋆[ContinuousLinearMap.mul ℂ ℂ] gHat) ξ
  have hh_int : Integrable h volume :=
    (hfHat_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgHat_int).smul c
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hcancel : c * (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    dsimp only [c]; rw [← Real.rpow_add hpi_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  have hae : (hmem.toLp (fun x ↦ f x * g x) : E → ℂ) =ᵐ[volume] bochnerFourierInv h := by
    filter_upwards [hmem.coeFn_toLp, hf.memLp_two.coeFn_toLp, hg.memLp_two.coeFn_toLp,
      hf.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv,
      hg.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv] with x hx hfx hgx hfext hgext
    rw [hx, ← hfx, ← hgx, hfext, hgext]
    have hinv_smul : bochnerFourierInv h x =
        c • bochnerFourierInv (fHat ⋆[ContinuousLinearMap.mul ℂ ℂ] gHat) x := by
      simp only [h, bochnerFourierInv_def]
      rw [integral_congr_ae (.of_forall fun ξ ↦ smul_comm _ c _), integral_smul, smul_comm]
    rw [hinv_smul, bochnerFourierInv_mul_convolution_eq hfHat_int hgHat_int x,
      smul_smul, hcancel, one_smul]
  have hF := coeFn_bochnerFourier_eq_of_ae_eq_bochnerFourierInv hh_int hae
  rw [Lp.isBandLimited_iff]
  filter_upwards [hF] with ξ hξ hlt
  rw [hξ]
  have hsub_qmp :=
    (Measure.measurePreserving_sub_left (volume : Measure E) ξ).quasiMeasurePreserving
  have hzero_ae : (fun t : E ↦ fHat t * gHat (ξ - t)) =ᵐ[volume] 0 := by
    filter_upwards [Lp.isBandLimited_iff.mp hf.lp_isBandLimited,
      hsub_qmp.ae (Lp.isBandLimited_iff.mp hg.lp_isBandLimited)] with t hft hgt
    have htri : ‖ξ‖ ≤ ‖t‖ + ‖ξ - t‖ := by
      simpa [add_sub_cancel] using norm_add_le t (ξ - t)
    by_cases ht : σ₁ < ‖t‖
    · simp only [Pi.zero_apply, fHat, hft ht, zero_mul]
    · have hst : σ₂ < ‖ξ - t‖ := by linarith
      simp only [Pi.zero_apply, gHat, hgt hst, mul_zero]
  have hint0 : (fHat ⋆[ContinuousLinearMap.mul ℂ ℂ] gHat) ξ = 0 := by
    simpa only [convolution_def, mul_apply', Pi.zero_apply, integral_zero] using
      integral_congr_ae hzero_ae
  simp only [h, hint0, smul_zero]

private lemma bochnerFourierInv_indicator_sub_left_aux
    (τ : ℝ) {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    Continuous (fun x : ℝ ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) ∧
      IsBandLimited τ (fun x : ℝ ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) := by
  let G : ℝ → ℂ := fun y ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) y
  have hIcc_fin : volume (Icc (-τ) τ) < ⊤ := isCompact_Icc.measure_lt_top
  have hmem_neg : MemLp (fun u : ℝ ↦ gHat (-u)) 2 volume :=
    hg₂.comp_measurePreserving (Measure.measurePreserving_neg volume)
  let h : ℝ → ℂ := fun u : ℝ ↦
    (Icc (-τ) τ).indicator
      (fun u ↦ gHat (-u) * Complex.exp (-((u : ℂ) * (t : ℂ)) * Complex.I)) u
  have hcont_exp : Continuous (fun u : ℝ ↦ Complex.exp (-((u : ℂ) * (t : ℂ)) * Complex.I)) := by
    fun_prop
  have hh_aesm : AEStronglyMeasurable h volume :=
    (hmem_neg.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable).indicator measurableSet_Icc
  have hh_mem : MemLp h 2 volume := by
    refine hmem_neg.norm.mono' hh_aesm (.of_forall fun u ↦ ?_)
    dsimp only [h]
    by_cases hu : u ∈ Icc (-τ) τ
    · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_exp,
        show (-((u : ℂ) * (t : ℂ)) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
    · rw [Set.indicator_of_notMem hu, norm_zero]
      exact norm_nonneg _
  have hh_int : Integrable h volume := by
    have : Fact (volume (Icc (-τ) τ) < ⊤) := ⟨hIcc_fin⟩
    have hh_on : IntegrableOn h (Icc (-τ) τ) volume := (hh_mem.restrict (Icc (-τ) τ)).integrable
      one_le_two
    exact hh_on.integrable_indicator measurableSet_Icc |>.congr (.of_forall fun u ↦ by
      dsimp only [h]
      by_cases hu : u ∈ Icc (-τ) τ
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu])
  have hG_eq : ∀ x : ℝ, G (t - x) = bochnerFourierInv h x := fun x ↦ by
    dsimp only [G]
    rw [bochnerFourierInv_def, bochnerFourierInv_def]
    congr 1
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [h]
    have hmem_iff : -u ∈ Icc (-τ) τ ↔ u ∈ Icc (-τ) τ := by
      simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ Icc (-τ) τ
    · have hnu : -u ∈ Icc (-τ) τ := hmem_iff.mpr hu
      rw [Set.indicator_of_mem hnu, Set.indicator_of_mem hu, smul_eq_mul, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, mul_comm (gHat (-u))]
      congr 2
      push_cast; ring
    · have hnu : -u ∉ Icc (-τ) τ := mt hmem_iff.mp hu
      rw [Set.indicator_of_notMem hnu, Set.indicator_of_notMem hu, smul_zero, smul_zero]
  have hG_cont : Continuous (fun x : ℝ ↦ G (t - x)) := by
    rw [funext hG_eq, funext (bochnerFourierInv_eq_smul_fourierInv h)]
    exact (hh_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  have hG_bl : IsBandLimited τ (fun x : ℝ ↦ G (t - x)) := by
    rw [funext hG_eq]
    have hinv_ae := hh_int.coeFn_bochnerPlancherelEquiv_symm_toLp hh_mem
    have hu_mem : MemLp (bochnerFourierInv h) 2 volume :=
      (Lp.memLp ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hh_mem.toLp h))).ae_eq hinv_ae
    rw [isBandLimited_iff_lp hu_mem, Lp.isBandLimited_iff]
    have hto : hu_mem.toLp (bochnerFourierInv h) =
        (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hh_mem.toLp h) :=
      Lp.ext (hu_mem.coeFn_toLp.trans hinv_ae.symm)
    rw [hto, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
    filter_upwards [hh_mem.coeFn_toLp] with ξ hξ hlt
    rw [hξ]
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    have habs : ‖ξ‖ ≤ τ := by rw [Real.norm_eq_abs, abs_le]; exact hm
    linarith
  exact ⟨hG_cont, hG_bl⟩

/-- On `ℝ`, the reflected spectrally truncated kernel
`x ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)` is continuous for every
`τ t : ℝ` and `gHat ∈ L²(ℝ)`. -/
theorem continuous_bochnerFourierInv_indicator_sub_left
    (τ : ℝ) {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    Continuous (fun x : ℝ ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) :=
  (bochnerFourierInv_indicator_sub_left_aux τ hg₂ t).1

/-- On `ℝ`, the reflected spectrally truncated kernel
`x ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)` is `τ`-band-limited for every
`τ t : ℝ` and `gHat ∈ L²(ℝ)`. -/
theorem isBandLimited_bochnerFourierInv_indicator_sub_left
    (τ : ℝ) {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    IsBandLimited τ (fun x : ℝ ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) :=
  (bochnerFourierInv_indicator_sub_left_aux τ hg₂ t).2

/-- On `ℝ`, the reflected spectrally truncated kernel
`x ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)` is continuous and
`τ`-band-limited for every `τ t : ℝ` and `gHat ∈ L²(ℝ)`. -/
theorem bochnerFourierInv_indicator_sub_left_continuous_and_isBandLimited
    (τ : ℝ) {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    let G : ℝ → ℂ := fun y ↦ bochnerFourierInv ((Icc (-τ) τ).indicator gHat) y
    Continuous (fun x : ℝ ↦ G (t - x)) ∧ IsBandLimited τ (fun x : ℝ ↦ G (t - x)) :=
  ⟨continuous_bochnerFourierInv_indicator_sub_left τ hg₂ t,
    isBandLimited_bochnerFourierInv_indicator_sub_left τ hg₂ t⟩

/-- Multiplying a continuous function `f` by the reflected spectral truncation of an `L²` transform
supported in `[-τ, τ]` yields a continuous function. -/
theorem continuous_mul_bochnerFourierInv_indicator_sub_left
    (τ : ℝ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    Continuous (fun x : ℝ ↦ f x * bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) :=
  hf_cont.mul (continuous_bochnerFourierInv_indicator_sub_left τ hg₂ t)

/-- Multiplying a `δ`-band-limited function by the reflected spectral truncation of an `L²`
transform supported in `[-τ, τ]` yields a `(δ + τ)`-band-limited function. -/
theorem IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_add
    {δ : ℝ} (τ : ℝ) {f : ℝ → ℂ} (hf : IsBandLimited δ f)
    {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    IsBandLimited (δ + τ)
      (fun x : ℝ ↦ f x * bochnerFourierInv ((Icc (-τ) τ).indicator gHat) (t - x)) :=
  hf.mul (isBandLimited_bochnerFourierInv_indicator_sub_left τ hg₂ t)

/-- Multiplying a `δ`-band-limited function by the reflected spectral truncation of an `L²`
transform supported in `[δ - σ, σ - δ]` yields a `σ`-band-limited function. -/
theorem IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_of_bandwidth
    {δ : ℝ} (σ : ℝ) {f : ℝ → ℂ} (hf : IsBandLimited δ f)
    {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    IsBandLimited σ
      (fun x : ℝ ↦ f x * bochnerFourierInv ((Icc (δ - σ) (σ - δ)).indicator gHat) (t - x)) := by
  have hIcc_eq : Icc (-(σ - δ)) (σ - δ) = Icc (δ - σ) (σ - δ) := by
    ext w; simp only [mem_Icc, neg_sub]
  have hbl := hf.mul_bochnerFourierInv_indicator_sub_left_add (σ - δ) hg₂ t
  rw [hIcc_eq, add_sub_cancel] at hbl
  exact hbl

/-- Multiplying a continuous `δ`-band-limited function by the reflected spectral truncation of an
`L²` transform supported in `[δ - π, π - δ]` yields a continuous `π`-band-limited function.
Special case of `IsBandLimited.mul_bochnerFourierInv_indicator_sub_left_of_bandwidth`
at `σ = π`. -/
theorem IsBandLimited.mul_bochnerFourierInv_indicator_sub_left
    (δ : ℝ) {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandLimited δ f)
    {gHat : ℝ → ℂ} (hg₂ : MemLp gHat 2 volume) (t : ℝ) :
    let G : ℝ → ℂ := fun y ↦
      bochnerFourierInv ((Icc (δ - Real.pi) (Real.pi - δ)).indicator gHat) y
    Continuous (fun x : ℝ ↦ f x * G (t - x)) ∧
      IsBandLimited Real.pi (fun x : ℝ ↦ f x * G (t - x)) := by
  intro G
  have hIcc_eq : Icc (-(Real.pi - δ)) (Real.pi - δ) = Icc (δ - Real.pi) (Real.pi - δ) := by
    ext w; simp only [mem_Icc, neg_sub]
  have hcont := continuous_mul_bochnerFourierInv_indicator_sub_left (Real.pi - δ) hf_cont hg₂ t
  rw [hIcc_eq] at hcont
  exact ⟨hcont, hf.mul_bochnerFourierInv_indicator_sub_left_of_bandwidth Real.pi hg₂ t⟩

end BandLimitedProducts

/-! ### 2. Entire angular Paley–Wiener extension and circle decay -/

section AngularPaleyWienerExt

private lemma integrableOn_bochnerPlancherelEquiv_Icc (σ : ℝ)
    (f : Lp (α := ℝ) ℂ 2 volume) :
    IntegrableOn (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) (Icc (-σ) σ) volume := by
  have : Fact (volume (Icc (-σ) σ) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact ((Lp.memLp (Lp.bochnerPlancherelEquiv ℝ ℂ f)).restrict (Icc (-σ) σ)).integrable one_le_two

private lemma norm_exp_I_mul_le {σ : ℝ} {z : ℂ} {ξ : ℝ} (hξ : ξ ∈ Icc (-σ) σ) :
    ‖Complex.exp (Complex.I * z * (ξ : ℂ))‖ ≤ Real.exp (σ * |z.im|) := by
  rw [Complex.norm_exp,
    show (Complex.I * z * (ξ : ℂ)).re = -(z.im * ξ) by simp [Complex.mul_re, Complex.mul_im]]
  refine Real.exp_le_exp.mpr ?_
  have habs : |ξ| ≤ σ := abs_le.mpr hξ
  have h1 : -(z.im * ξ) ≤ |-(z.im * ξ)| := le_abs_self _
  have h2 : |-(z.im * ξ)| = |z.im| * |ξ| := by rw [abs_neg, abs_mul]
  calc -(z.im * ξ) ≤ |z.im| * |ξ| := h2 ▸ h1
    _ ≤ |z.im| * σ := by gcongr
    _ = σ * |z.im| := by ring

private lemma integrableOn_bochnerFourier_mul_exp (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) (z : ℂ) :
    Integrable (fun ξ : ℝ ↦
      (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ)))
      (volume.restrict (Icc (-σ) σ)) := by
  have hf := integrableOn_bochnerPlancherelEquiv_Icc σ f
  refine (hf.norm.const_mul (Real.exp (σ * |z.im|))).mono'
    (hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [norm_mul, mul_comm (Real.exp _)]
  gcongr
  exact norm_exp_I_mul_le hξ

/-- Canonical entire extension of an `L²(ℝ, ℂ)` function truncated to angular bandwidth `σ`:
`z ↦ (2π)^(-1/2) • ∫ ξ in [-σ, σ], (bochnerPlancherelEquiv ℝ ℂ f)(ξ) * exp (i z ξ)`. -/
@[expose]
def bochnerFourierExt (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) (z : ℂ) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
    ∫ ξ in Icc (-σ) σ,
      (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ))

/-- Definitional unfolding of `MeasureTheory.bochnerFourierExt`. -/
theorem bochnerFourierExt_def (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    bochnerFourierExt σ f = fun z : ℂ ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ∫ ξ in Icc (-σ) σ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.bochnerFourierExt`. -/
theorem bochnerFourierExt_apply (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) (z : ℂ) :
    bochnerFourierExt σ f z =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ∫ ξ in Icc (-σ) σ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ)) :=
  rfl

/-- Simplified pointwise evaluation formula for `MeasureTheory.bochnerFourierExt`, using
`Module.finrank ℝ ℝ = 1`. -/
theorem bochnerFourierExt_eq (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) (z : ℂ) :
    bochnerFourierExt σ f z =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ ξ in Icc (-σ) σ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ)) := by
  simp only [bochnerFourierExt_apply, Module.finrank_self, Nat.cast_one]

/-- `MeasureTheory.bochnerFourierExt σ f` is an entire function on `ℂ`. -/
@[fun_prop]
theorem differentiable_bochnerFourierExt (σ : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    Differentiable ℂ (bochnerFourierExt σ f) := by
  by_cases hσ : 0 ≤ σ
  · have hdiff_int : Differentiable ℂ (fun z : ℂ ↦
        ∫ ξ in Icc (-σ) σ,
          (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ))) := by
      intro z₀
      set μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
      set fHat : ℝ → ℂ := (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)
      set F : ℂ → ℝ → ℂ := fun z ξ ↦ fHat ξ * Complex.exp (Complex.I * z * (ξ : ℂ))
      set F' : ℂ → ℝ → ℂ := fun z ξ ↦
        fHat ξ * (Complex.exp (Complex.I * z * (ξ : ℂ)) * (Complex.I * (ξ : ℂ)))
      have hfHat_int : Integrable fHat μ := integrableOn_bochnerPlancherelEquiv_Icc σ f
      have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
        .of_forall fun z ↦ (integrableOn_bochnerFourier_mul_exp σ f z).aestronglyMeasurable
      have hF_int : Integrable (F z₀) μ := integrableOn_bochnerFourier_mul_exp σ f z₀
      have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
        hfHat_int.aestronglyMeasurable.mul
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      let C : ℝ := σ * Real.exp (σ * (‖z₀‖ + 1))
      have h_bound : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z ξ‖ ≤ C * ‖fHat ξ‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ z hz
        have hξ_le : |ξ| ≤ σ := abs_le.mpr hξ
        have hzim : |z.im| ≤ ‖z₀‖ + 1 := by
          have hd : dist z z₀ < 1 := Metric.mem_ball.mp hz
          calc |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
            _ = dist z 0 := (dist_zero_right z).symm
            _ ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
            _ ≤ ‖z₀‖ + 1 := by rw [dist_zero_right]; linarith
        have hexp : ‖Complex.exp (Complex.I * z * (ξ : ℂ))‖ ≤ Real.exp (σ * (‖z₀‖ + 1)) :=
          (norm_exp_I_mul_le hξ).trans (Real.exp_le_exp.mpr (by gcongr))
        have hcoeff : ‖Complex.I * (ξ : ℂ)‖ ≤ σ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hξ_le
        dsimp only [F', C]
        rw [norm_mul, norm_mul]
        calc ‖fHat ξ‖ * (‖Complex.exp (Complex.I * z * (ξ : ℂ))‖ * ‖Complex.I * (ξ : ℂ)‖)
            ≤ ‖fHat ξ‖ * (Real.exp (σ * (‖z₀‖ + 1)) * σ) := by gcongr
          _ = σ * Real.exp (σ * (‖z₀‖ + 1)) * ‖fHat ξ‖ := by ring
      have h_diff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · ξ) (F' z ξ) z := by
        refine .of_forall fun ξ z _ ↦ ?_
        have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (ξ : ℂ)) (Complex.I * (ξ : ℂ)) z := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            (hasDerivAt_id z).const_mul (Complex.I * (ξ : ℂ))
        exact (hlin.cexp).const_mul (fHat ξ)
      exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        hF_meas hF_int hF'_meas h_bound (hfHat_int.norm.const_mul C) h_diff).2).differentiableAt
    have hconst : Differentiable ℂ (fun z : ℂ ↦
        (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
          ∫ ξ in Icc (-σ) σ,
            (Lp.bochnerPlancherelEquiv ℝ ℂ f ξ) * Complex.exp (Complex.I * z * (ξ : ℂ))) :=
      hdiff_int.const_mul _
    simpa only [bochnerFourierExt_def, Complex.real_smul] using hconst
  · have hempty : Icc (-σ) σ = ∅ := Icc_eq_empty (by linarith)
    have hzero : bochnerFourierExt σ f = 0 := by ext z; simp [bochnerFourierExt_apply, hempty]
    rw [hzero]; exact differentiable_const 0

private lemma bochnerFourierExt_real_eq_bochnerFourierInv {σ : ℝ}
    {f : Lp (α := ℝ) ℂ 2 volume} (hf : Lp.IsBandLimited σ f) (x : ℝ) :
    bochnerFourierExt σ f (x : ℂ) =
      bochnerFourierInv (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) x := by
  rw [bochnerFourierExt_apply, bochnerFourierInv_def, ← integral_indicator measurableSet_Icc]
  congr 1
  refine integral_congr_ae ?_
  rw [Lp.isBandLimited_iff] at hf
  filter_upwards [hf] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-σ) σ
  · rw [Set.indicator_of_mem hmem, smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  · have hlt : σ < ‖ξ‖ := by
      by_cases hσ : 0 ≤ σ
      · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
      · exact lt_of_lt_of_le (lt_of_not_ge hσ) (norm_nonneg ξ)
    rw [Set.indicator_of_notMem hmem, hξ hlt, smul_zero]

/-- Every continuous angular `σ`-band-limited function coincides everywhere on `ℝ` with its
canonical entire extension `bochnerFourierExt`. -/
theorem IsBandLimited.eq_bochnerFourierExt_of_continuous {σ : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandLimited σ f) (x : ℝ) :
    f x = bochnerFourierExt σ (hf.memLp_two.toLp f) (x : ℂ) := by
  have hae : f =ᵐ[volume] fun t : ℝ ↦ bochnerFourierExt σ (hf.memLp_two.toLp f) (t : ℂ) := by
    refine hf.memLp_two.coeFn_toLp.symm.trans ?_
    refine hf.lp_isBandLimited.coeFn_ae_eq_bochnerFourierInv.trans (.of_forall fun t ↦ ?_)
    exact (bochnerFourierExt_real_eq_bochnerFourierInv hf.lp_isBandLimited t).symm
  have hcont_ext : Continuous fun t : ℝ ↦ bochnerFourierExt σ (hf.memLp_two.toLp f) (t : ℂ) :=
    (differentiable_bochnerFourierExt σ _).continuous.comp Complex.continuous_ofReal
  exact congrFun ((hf_cont.ae_eq_iff_eq volume hcont_ext).mp hae) x

private lemma tendsto_circle_exp_neg_mul_bochnerFourierExt {σ : ℝ} (hσ : 0 < σ)
    (f : Lp (α := ℝ) ℂ 2 volume) {R : ℕ → ℝ} (hR_top : Tendsto R atTop atTop) :
    Tendsto (fun k : ℕ ↦
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-σ * |R k * Real.sin θ|) *
          ‖bochnerFourierExt σ f (R k * Complex.exp (θ * Complex.I))‖)
      atTop (𝓝 0) := by
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc_nn : 0 ≤ c := by positivity
  let fHat : ℝ → ℂ := (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ)
  let μ_ξ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  have hfHat_int : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖) μ_ξ :=
    (integrableOn_bochnerPlancherelEquiv_Icc σ f).norm
  let M : ℝ := c * ∫ ξ in Icc (-σ) σ, ‖fHat ξ‖
  let ψ : ℝ → ℝ := fun v ↦
    c * ∫ ξ in Icc (-σ) σ, ‖fHat ξ‖ * Real.exp (-(σ * |v| + v * ξ))
  have hψ_bound : ∀ v : ℝ, 0 ≤ ψ v ∧ ψ v ≤ M := fun v ↦ by
    have hpt : ∀ ξ ∈ Icc (-σ) σ,
        0 ≤ ‖fHat ξ‖ * Real.exp (-(σ * |v| + v * ξ)) ∧
          ‖fHat ξ‖ * Real.exp (-(σ * |v| + v * ξ)) ≤ ‖fHat ξ‖ := fun ξ hξ ↦ by
      have habs : |ξ| ≤ σ := abs_le.mpr hξ
      have harg : -(σ * |v| + v * ξ) ≤ 0 := by
        have hvξ : -(v * ξ) ≤ |v| * |ξ| := (neg_le_abs _).trans_eq (abs_mul _ _)
        have hmul : |v| * |ξ| ≤ |v| * σ := mul_le_mul_of_nonneg_left habs (abs_nonneg v)
        linarith
      exact ⟨mul_nonneg (norm_nonneg _) (Real.exp_pos _).le,
        mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr harg)⟩
    have hint_v : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (-(σ * |v| + v * ξ))) μ_ξ := by
      refine hfHat_int.mono'
        (hfHat_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-(σ * |v| + v * ξ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [Real.norm_of_nonneg (hpt ξ hξ).1]
      exact (hpt ξ hξ).2
    refine ⟨mul_nonneg hc_nn (setIntegral_nonneg measurableSet_Icc fun ξ hξ ↦ (hpt ξ hξ).1),
      mul_le_mul_of_nonneg_left (integral_mono_ae hint_v hfHat_int
        ((ae_restrict_mem measurableSet_Icc).mono fun ξ hξ ↦ (hpt ξ hξ).2)) hc_nn⟩
  have hψ_cont : Continuous ψ := by
    refine continuous_iff_seqContinuous.mpr fun u v₀ hu ↦ ?_
    have hF_meas : ∀ n, AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (-(σ * |u n| + u n * ξ))) μ_ξ := fun n ↦
      hfHat_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (-(σ * |u n| + u n * ξ))).aestronglyMeasurable
    have hF_bound : ∀ n, ∀ᵐ ξ ∂μ_ξ,
        ‖‖fHat ξ‖ * Real.exp (-(σ * |u n| + u n * ξ))‖ ≤ ‖fHat ξ‖ := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      have habs : |ξ| ≤ σ := abs_le.mpr hξ
      have harg : -(σ * |u n| + u n * ξ) ≤ 0 := by
        have hvξ : -(u n * ξ) ≤ |u n| * |ξ| := (neg_le_abs _).trans_eq (abs_mul _ _)
        have hmul : |u n| * |ξ| ≤ |u n| * σ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr harg)
    have hF_lim : ∀ᵐ ξ ∂μ_ξ, Tendsto
        (fun n ↦ ‖fHat ξ‖ * Real.exp (-(σ * |u n| + u n * ξ))) atTop
        (𝓝 (‖fHat ξ‖ * Real.exp (-(σ * |v₀| + v₀ * ξ)))) := by
      refine .of_forall fun ξ ↦ ?_
      have h1 : Tendsto (fun n ↦ -(σ * |u n| + u n * ξ)) atTop (𝓝 (-(σ * |v₀| + v₀ * ξ))) :=
        (((tendsto_const_nhds.mul hu.abs).add (hu.mul tendsto_const_nhds))).neg
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp h1)
    exact (tendsto_const_nhds (x := c)).mul
      (tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖fHat ξ‖) hF_meas hfHat_int hF_bound
        hF_lim)
  have hψ_tendsto : ∀ {v : ℕ → ℝ}, Tendsto (fun k ↦ |v k|) atTop atTop →
      Tendsto (fun k ↦ ψ (v k)) atTop (𝓝 0) := fun {v} hv_top ↦ by
    have hF_meas : ∀ k, AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (-(σ * |v k| + v k * ξ))) μ_ξ := fun k ↦
      hfHat_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-(σ * |v k| + v k * ξ))).aestronglyMeasurable
    have hF_bound : ∀ k, ∀ᵐ ξ ∂μ_ξ,
        ‖‖fHat ξ‖ * Real.exp (-(σ * |v k| + v k * ξ))‖ ≤ ‖fHat ξ‖ := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      have habs : |ξ| ≤ σ := abs_le.mpr hξ
      have harg : -(σ * |v k| + v k * ξ) ≤ 0 := by
        have hvξ : -(v k * ξ) ≤ |v k| * |ξ| := (neg_le_abs _).trans_eq (abs_mul _ _)
        have hmul : |v k| * |ξ| ≤ |v k| * σ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr harg)
    have hnull_end : μ_ξ ({-σ, σ} : Set ℝ) = 0 :=
      measure_mono_null (fun _ hx ↦ hx) (Set.Finite.measure_zero (by simp) _)
    have hF_lim : ∀ᵐ ξ ∂μ_ξ,
        Tendsto (fun k ↦ ‖fHat ξ‖ * Real.exp (-(σ * |v k| + v k * ξ))) atTop (𝓝 0) := by
      have hae_not : ∀ᵐ ξ ∂μ_ξ, ξ ∉ ({-σ, σ} : Set ℝ) := by
        rw [ae_iff, show {ξ : ℝ | ¬ ξ ∉ ({-σ, σ} : Set ℝ)} = {-σ, σ} by
          ext ξ; simp only [Set.mem_ofPred_eq, Classical.not_not]]
        exact hnull_end
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_not] with ξ hξ hnot
      have hlt_abs : |ξ| < σ := by
        refine lt_of_le_of_ne (abs_le.mpr hξ) fun heq ↦ hnot ?_
        rcases (abs_eq hσ.le).mp heq with rfl | rfl <;> simp
      have hrate : 0 < σ - |ξ| := sub_pos.mpr hlt_abs
      have hneg_top : Tendsto (fun k ↦ -(σ * |v k| + v k * ξ)) atTop atBot := by
        refine tendsto_atBot_mono (fun k ↦ ?_)
          ((hv_top.atTop_mul_const hrate).const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))
        have hvξ : -(v k * ξ) ≤ |v k| * |ξ| := (neg_le_abs _).trans_eq (abs_mul _ _)
        linarith
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg_top)
    have hint0 := tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖fHat ξ‖)
      hF_meas hfHat_int hF_bound hF_lim
    simpa [ψ] using (tendsto_const_nhds (x := c)).mul hint0
  have hpt_ext : ∀ (k : ℕ) (θ : ℝ),
      Real.exp (-σ * |R k * Real.sin θ|) *
          ‖bochnerFourierExt σ f (R k * Complex.exp (θ * Complex.I))‖ ≤
        ψ (R k * Real.sin θ) := fun k θ ↦ by
    set z : ℂ := (R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hzim : z.im = R k * Real.sin θ := by
      simp [z, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hint_exp : Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * Real.exp (-(z.im * ξ))) μ_ξ := by
      refine (hfHat_int.const_mul (Real.exp (σ * |z.im|))).mono'
        (hfHat_int.aestronglyMeasurable.mul
          (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-(z.im * ξ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      have harg : -(z.im * ξ) ≤ σ * |z.im| := by
        have h1 : -(z.im * ξ) ≤ |z.im| * |ξ| := (neg_le_abs _).trans_eq (abs_mul _ _)
        have h2 : |z.im| * |ξ| ≤ |z.im| * σ := mul_le_mul_of_nonneg_left (abs_le.mpr hξ)
          (abs_nonneg _)
        linarith
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (norm_nonneg _)
    have hnorm_ext : ‖bochnerFourierExt σ f z‖ ≤
        c * ∫ ξ in Icc (-σ) σ, ‖fHat ξ‖ * Real.exp (-(z.im * ξ)) := by
      rw [bochnerFourierExt_eq, norm_smul, Real.norm_of_nonneg hc_nn]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (integral_mono_ae (integrableOn_bochnerFourier_mul_exp σ f z).norm hint_exp ?_)) hc_nn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ _
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * z * (ξ : ℂ)).re = -(z.im * ξ) by simp [Complex.mul_re, Complex.mul_im]]
    rw [← hzim]
    calc Real.exp (-σ * |z.im|) * ‖bochnerFourierExt σ f z‖
        ≤ Real.exp (-σ * |z.im|) *
            (c * ∫ ξ in Icc (-σ) σ, ‖fHat ξ‖ * Real.exp (-(z.im * ξ))) :=
          mul_le_mul_of_nonneg_left hnorm_ext (Real.exp_pos _).le
      _ = c * ∫ ξ in Icc (-σ) σ,
            Real.exp (-σ * |z.im|) * (‖fHat ξ‖ * Real.exp (-(z.im * ξ))) := by
          rw [mul_left_comm, ← integral_const_mul]
      _ = ψ z.im := by
          dsimp only [ψ]; congr 1
          refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
  have hint_lhs : ∀ k : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ Real.exp (-σ * |R k * Real.sin θ|) *
        ‖bochnerFourierExt σ f (R k * Complex.exp (θ * Complex.I))‖) volume 0 (2 * Real.pi) :=
    fun k ↦ (by
      have hcont : Continuous (fun θ : ℝ ↦ Real.exp (-σ * |R k * Real.sin θ|) *
          ‖bochnerFourierExt σ f ((R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_abs.comp (continuous_const.mul Real.continuous_sin)))).mul
          (continuous_norm.comp ((differentiable_bochnerFourierExt σ f).continuous.comp
            (continuous_const.mul (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const))))))
      exact hcont.intervalIntegrable 0 (2 * Real.pi))
  have hint_rhs : ∀ k : ℕ,
      IntervalIntegrable (fun θ : ℝ ↦ ψ (R k * Real.sin θ)) volume 0 (2 * Real.pi) :=
    fun k ↦ (hψ_cont.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable 0
      (2 * Real.pi)
  have hbound_int : ∀ k : ℕ,
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.exp (-σ * |R k * Real.sin θ|) *
            ‖bochnerFourierExt σ f (R k * Complex.exp (θ * Complex.I))‖ ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, ψ (R k * Real.sin θ) := fun k ↦
    intervalIntegral.integral_mono_on Real.two_pi_pos.le (hint_lhs k) (hint_rhs k)
      fun θ _ ↦ hpt_ext k θ
  have hnonneg_int : ∀ k : ℕ,
      0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-σ * |R k * Real.sin θ|) *
          ‖bochnerFourierExt σ f (R k * Complex.exp (θ * Complex.I))‖ := fun k ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ψ (R k * Real.sin θ))
      atTop (𝓝 0) := by
    let μ_θ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
    have hsin_null : μ_θ ({0, Real.pi, 2 * Real.pi} : Set ℝ) = 0 :=
      measure_mono_null (fun _ hx ↦ hx) (Set.Finite.measure_zero (by simp) _)
    have hθ_meas : ∀ k : ℕ, AEStronglyMeasurable (fun θ : ℝ ↦ ψ (R k * Real.sin θ)) μ_θ :=
      fun k ↦ (hψ_cont.comp (continuous_const.mul Real.continuous_sin)).aestronglyMeasurable
    have hθ_bound : ∀ k : ℕ, ∀ᵐ θ ∂μ_θ, ‖ψ (R k * Real.sin θ)‖ ≤ M := fun k ↦
      .of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (hψ_bound _).1]; exact (hψ_bound _).2
    have hθ_lim : ∀ᵐ θ ∂μ_θ, Tendsto (fun k : ℕ ↦ ψ (R k * Real.sin θ)) atTop (𝓝 0) := by
      have hae_not : ∀ᵐ θ ∂μ_θ, θ ∉ ({0, Real.pi, 2 * Real.pi} : Set ℝ) := by
        rw [ae_iff, show {θ : ℝ | ¬ θ ∉ ({0, Real.pi, 2 * Real.pi} : Set ℝ)} =
          {0, Real.pi, 2 * Real.pi} by ext θ; simp only [Set.mem_ofPred_eq, Classical.not_not]]
        exact hsin_null
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_not] with θ hθ hnot
      have hsin_ne : Real.sin θ ≠ 0 := by
        intro hsin0
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hm_pos : 0 < (m : ℝ) := by
          have : 0 < (m : ℝ) * Real.pi := hm ▸ hθ.1
          exact (mul_pos_iff_of_pos_right Real.pi_pos).mp this
        have hm_le : (m : ℝ) ≤ 2 := by
          have : (m : ℝ) * Real.pi ≤ 2 * Real.pi := hm ▸ hθ.2
          exact (mul_le_mul_iff_left₀ Real.pi_pos).mp this
        have hm_int : 1 ≤ m ∧ m ≤ 2 := by
          constructor
          · exact_mod_cast (by exact_mod_cast hm_pos : (0 : ℤ) < m)
          · exact_mod_cast hm_le
        rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
        · exact hnot (by simp [← hm])
        · exact hnot (by simp [← hm])
      have hv_top : Tendsto (fun k : ℕ ↦ |R k * Real.sin θ|) atTop atTop := by
        have habs_top : Tendsto (fun k : ℕ ↦ |R k| * |Real.sin θ|) atTop atTop :=
          (tendsto_abs_atTop_atTop.comp hR_top).atTop_mul_const (abs_pos.mpr hsin_ne)
        simpa [abs_mul] using habs_top
      exact hψ_tendsto hv_top
    have hconst_int : Integrable (fun _ : ℝ ↦ M) μ_θ :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ M) hθ_meas hconst_int hθ_bound hθ_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hnonneg_int hbound_int

end AngularPaleyWienerExt

end MeasureTheory

namespace Complex

/-! ### 3. Levin's Lagrange interpolation theorem for simple sine-type functions -/

section LagrangeInterpolation

private lemma card_separated_mem_Icc_le {lam : ℤ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hsep : ∀ i j : ℤ, i ≠ j → μ ≤ |lam i - lam j|) (a b : ℝ) :
    {j : ℤ | lam j ∈ Set.Icc a b}.Finite ∧
      ({j : ℤ | lam j ∈ Set.Icc a b}.ncard ≤ Nat.floor (max (b - a) 0 / μ) + 1) := by
  let S_nat : Finset ℕ := Finset.range (Nat.floor (max (b - a) 0 / μ) + 1)
  let φ : ℤ → ℕ := fun j ↦ Nat.floor ((lam j - a) / μ)
  have hmaps : ∀ j ∈ {j : ℤ | lam j ∈ Set.Icc a b}, φ j ∈ (S_nat : Set ℕ) := fun j hj ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hj
    simp only [S_nat, Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      ((sub_le_sub_right hj.2 a).trans (le_max_left _ _)) hμ.le))
  have hinj : Set.InjOn φ {j : ℤ | lam j ∈ Set.Icc a b} := fun i hi j hj hij ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hi hj
    by_contra hne
    have h1 : |lam i - lam j| < μ := by
      have hi1 : (φ i : ℝ) ≤ (lam i - a) / μ :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hi.1) hμ.le)
      have hi2 : (lam i - a) / μ < (φ i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (φ j : ℝ) ≤ (lam j - a) / μ :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hj.1) hμ.le)
      have hj2 : (lam j - a) / μ < (φ j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hij] at hi1 hi2
      have hdiv : |(lam i - lam j) / μ| < 1 := by
        rw [show (lam i - lam j) / μ = (lam i - a) / μ - (lam j - a) / μ by ring, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hμ] at hdiv
      exact (div_lt_one hμ).mp hdiv
    linarith [hsep i j hne]
  have hfin : {j : ℤ | lam j ∈ Set.Icc a b}.Finite :=
    Set.Finite.of_finite_image (S_nat.finite_toSet.subset (Set.image_subset_iff.mpr hmaps)) hinj
  have hcard : {j : ℤ | lam j ∈ Set.Icc a b}.ncard ≤ S_nat.card := by
    rw [← Set.ncard_coe_finset S_nat]
    exact Set.ncard_le_ncard_of_injOn φ hmaps hinj S_nat.finite_toSet
  exact ⟨hfin, hcard.trans_eq (Finset.card_range _)⟩

/-- For any sine-type function `F` with zero sequence `lam : ℤ → ℝ` and any radius `R : ℝ`, the
set of indices `{j : ℤ | |lam j| ≤ R}` is finite. -/
theorem IsSineType.finite_abs_le {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSineType δ F lam) (R : ℝ) : {j : ℤ | |lam j| ≤ R}.Finite := by
  obtain ⟨μ, hμ, hsep⟩ := hF.separated
  have hsub : {j : ℤ | |lam j| ≤ R} ⊆ {j : ℤ | lam j ∈ Set.Icc (-R) R} := fun j hj ↦ by
    simpa [abs_le] using hj
  exact (card_separated_mem_Icc_le hμ hsep (-R) R).1.subset hsub

private lemma exists_gap_in_unit_interval (R₀ : ℝ) (S : Finset ℝ) (m : ℕ) (hS : S.card ≤ m) :
    ∃ r ∈ Set.Icc R₀ (R₀ + 1), ∀ s ∈ S, (2 * ((m : ℝ) + 1))⁻¹ ≤ |r - s| := by
  let w : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  let x : Fin (m + 1) → ℝ := fun k ↦ R₀ + (2 * (k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1))
  have hx_mem : ∀ k : Fin (m + 1), x k ∈ Set.Icc R₀ (R₀ + 1) := fun k ↦ by
    have hk : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    refine ⟨by
        dsimp only [x]
        linarith [div_nonneg (show 0 ≤ 2 * (k.1 : ℝ) + 1 by positivity) hd.le],
      by dsimp only [x]; linarith [(div_le_one hd).mpr (by linarith : 2 * (k.1 : ℝ) + 1 ≤
        2 * ((m : ℝ) + 1))]⟩
  by_contra hall; push Not at hall
  choose φ hφ_mem hφ_lt using fun k ↦ hall (x k) (hx_mem k)
  have hφ_inj : Function.Injective (fun k : Fin (m + 1) ↦ (⟨φ k, hφ_mem k⟩ : S)) := by
    intro k j hkj; have heq : φ k = φ j := congrArg Subtype.val hkj; by_contra hne
    have hsep : 2 * w ≤ |x k - x j| := by
      have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      rw [show x k - x j = (2 * ((k.1 : ℝ) - (j.1 : ℝ))) / (2 * ((m : ℝ) + 1)) by
        dsimp [x]; ring, abs_div, abs_of_pos hd, abs_mul, abs_two, div_eq_mul_inv]
      have h1 : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        have hne_z : (k.1 : ℤ) - (j.1 : ℤ) ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
        exact_mod_cast Int.one_le_abs hne_z
      have hw_pos : 0 < w := inv_pos.mpr hd
      dsimp only [w]; nlinarith
    have htri : |x k - x j| ≤ |x k - φ k| + |x j - φ j| := by
      rw [heq, show x k - x j = (x k - φ j) - (x j - φ j) by ring]; exact abs_sub _ _
    linarith [hφ_lt k, hφ_lt j]
  have hcard := Fintype.card_le_of_injective _ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

/-- **Uniform circle avoidance for sine-type zeros**: for any sine-type function `F` with zero
sequence `lam : ℤ → ℝ`, there exists `η > 0` such that every unit interval `[R₀, R₀ + 1]`
contains a radius `R` whose circle `‖ζ‖ = R` stays at distance at least `η` from every `lam j`. -/
theorem IsSineType.exists_circle_avoiding {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSineType δ F lam) :
    ∃ η > 0, ∀ R₀ : ℝ, 1 ≤ R₀ →
      ∃ R ∈ Set.Icc R₀ (R₀ + 1),
        (∀ j : ℤ, η ≤ |R - (|lam j|)|) ∧
        (∀ (j : ℤ) (ζ : ℂ), ‖ζ‖ = R → η ≤ ‖ζ - (lam j : ℂ)‖) := by
  classical
  obtain ⟨μ, hμ, hsep⟩ := hF.separated
  let m : ℕ := 2 * (Nat.floor (3 / μ) + 1)
  let η : ℝ := min 1 ((2 * ((m : ℝ) + 1))⁻¹)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  refine ⟨η, hη_pos, fun R₀ _ ↦ ?_⟩
  have hpos_fin := card_separated_mem_Icc_le hμ hsep (R₀ - 1) (R₀ + 2)
  have hneg_fin := card_separated_mem_Icc_le hμ hsep (-(R₀ + 2)) (-(R₀ - 1))
  let S_pos := hpos_fin.1.toFinset
  let S_neg := hneg_fin.1.toFinset
  let S_rad : Finset ℝ := (S_pos ∪ S_neg).image (fun j : ℤ ↦ |lam j|)
  have hS_card : S_rad.card ≤ m := by
    have hm1 : S_pos.card ≤ Nat.floor (3 / μ) + 1 := by
      have hnc := hpos_fin.2
      have hdiff1 : R₀ + 2 - (R₀ - 1) = 3 := by ring
      rw [hdiff1, max_eq_left (by norm_num : (0 : ℝ) ≤ 3)] at hnc
      rw [← Set.ncard_coe_finset S_pos]
      dsimp only [S_pos]
      rwa [Set.Finite.coe_toFinset]
    have hm2 : S_neg.card ≤ Nat.floor (3 / μ) + 1 := by
      have hnc := hneg_fin.2
      have hdiff2 : -(R₀ - 1) - -(R₀ + 2) = 3 := by ring
      rw [hdiff2, max_eq_left (by norm_num : (0 : ℝ) ≤ 3)] at hnc
      rw [← Set.ncard_coe_finset S_neg]
      dsimp only [S_neg]
      rwa [Set.Finite.coe_toFinset]
    calc S_rad.card ≤ (S_pos ∪ S_neg).card := Finset.card_image_le
      _ ≤ S_pos.card + S_neg.card := Finset.card_union_le _ _
      _ ≤ (Nat.floor (3 / μ) + 1) + (Nat.floor (3 / μ) + 1) := add_le_add hm1 hm2
      _ = m := by dsimp only [m]; ring
  obtain ⟨R, hR_mem, hR_gap⟩ := exists_gap_in_unit_interval R₀ S_rad m hS_card
  have habs_gap : ∀ j : ℤ, η ≤ |R - (|lam j|)| := fun j ↦ by
    by_cases hmem : |lam j| ∈ Set.Icc (R₀ - 1) (R₀ + 2)
    · have hj_mem : j ∈ S_pos ∪ S_neg := by
        rcases le_total 0 (lam j) with hj0 | hj0
        · rw [abs_of_nonneg hj0] at hmem
          exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hpos_fin.1).mpr hmem)
        · rw [abs_of_nonpos hj0] at hmem
          exact Finset.mem_union_right _
            ((Set.Finite.mem_toFinset hneg_fin.1).mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
      exact (min_le_right _ _).trans (hR_gap |lam j| (Finset.mem_image_of_mem _ hj_mem))
    · simp only [Set.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with hlt | hgt
      · have hle1 : (1 : ℝ) ≤ R - |lam j| := by linarith [hR_mem.1]
        have h1 : (1 : ℝ) ≤ |R - (|lam j|)| := hle1.trans (le_abs_self (R - |lam j|))
        exact (min_le_left _ _).trans h1
      · have hle1 : (1 : ℝ) ≤ -(R - |lam j|) := by linarith [hR_mem.2]
        have h1 : (1 : ℝ) ≤ |R - (|lam j|)| := hle1.trans (neg_le_abs (R - |lam j|))
        exact (min_le_left _ _).trans h1
  refine ⟨R, hR_mem, habs_gap, fun j ζ hζ ↦ ?_⟩
  have htri := abs_norm_sub_norm_le ζ (lam j : ℂ)
  rw [hζ, Complex.norm_real, Real.norm_eq_abs] at htri
  exact (habs_gap j).trans htri

/-- Absolute summability of the Lagrange interpolation series at every real point `x : ℝ` for any
continuous `δ`-band-limited function `f` and simple sine-type function `F` of bandwidth `δ`. -/
theorem IsSimpleSineType.summable_norm_mul_lagrangeKernel {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsBandLimited δ f) (x : ℝ) :
    Summable (fun j : ℤ ↦ ‖f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖) := by
  obtain ⟨C₁, _, hC₁⟩ := hF.exists_tsum_norm_eval_sq_le
  obtain ⟨C₂, _, hC₂⟩ := hF.exists_tsum_norm_lagrangeKernel_sq_le
  have hs1 := (hC₁ f hf_cont hf_bl).1
  have hs2 := (hC₂ x).1
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ((hs1.add hs2).div_const 2)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f (lam j)‖ - ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖)]

/-- Uniform `ℓ¹` bound for the Lagrange interpolation coefficients against `‖f‖_{L²}`:
there exists `C > 0` depending only on `F` (and `δ, lam`) such that
`∑' j, ‖f (lam j) * lagrangeKernel F (lam j) x‖ ≤ C * ‖hf.memLp_two.toLp f‖` for every
continuous `δ`-band-limited `f` and `x : ℝ`. -/
theorem IsSimpleSineType.exists_tsum_norm_mul_lagrangeKernel_le {δ : ℝ} {F : ℂ → ℂ}
    {lam : ℤ → ℝ} (hF : IsSimpleSineType δ F lam) :
    ∃ C > 0, ∀ (f : ℝ → ℂ), Continuous f → ∀ (hf : MeasureTheory.IsBandLimited δ f) (x : ℝ),
      Summable (fun j : ℤ ↦ ‖f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖) ∧
        ∑' j : ℤ, ‖f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ≤
          C * ‖hf.memLp_two.toLp f‖ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hF.exists_tsum_norm_eval_sq_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hF.exists_tsum_norm_lagrangeKernel_sq_le
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_pos.mpr (mul_pos hC₁_pos hC₂_pos),
    fun f hf_cont hf x ↦ ?_⟩
  have hsum := hF.summable_norm_mul_lagrangeKernel hf_cont hf x
  refine ⟨hsum, ?_⟩
  obtain ⟨hs1, hle1⟩ := hC₁ f hf_cont hf
  obtain ⟨hs2, hle2⟩ := hC₂ x
  have hfin : ∀ S : Finset ℤ,
      ∑ j ∈ S, ‖f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ≤
        Real.sqrt (C₁ * C₂) * ‖hf.memLp_two.toLp f‖ := fun S ↦ by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun j ↦ ‖f (lam j)‖)
      (fun j ↦ ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖)
    have hS1 : ∑ j ∈ S, ‖f (lam j)‖ ^ 2 ≤ C₁ * ‖hf.memLp_two.toLp f‖ ^ 2 :=
      (hs1.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans hle1
    have hS2 : ∑ j ∈ S, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2 ≤ C₂ :=
      (hs2.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans hle2
    calc ∑ j ∈ S, ‖f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖
        = ∑ j ∈ S, ‖f (lam j)‖ * ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ Real.sqrt (∑ j ∈ S, ‖f (lam j)‖ ^ 2) *
            Real.sqrt (∑ j ∈ S, ‖lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ^ 2) := h1
      _ ≤ Real.sqrt (C₁ * ‖hf.memLp_two.toLp f‖ ^ 2) * Real.sqrt C₂ :=
          mul_le_mul (Real.sqrt_le_sqrt hS1) (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (C₁ * C₂) * ‖hf.memLp_two.toLp f‖ := by
          rw [← Real.sqrt_mul (mul_nonneg hC₁_pos.le (sq_nonneg _)),
            show C₁ * ‖hf.memLp_two.toLp f‖ ^ 2 * C₂ = (C₁ * C₂) * ‖hf.memLp_two.toLp f‖ ^ 2 by
              ring,
            Real.sqrt_mul (mul_pos hC₁_pos hC₂_pos).le, Real.sqrt_sq (norm_nonneg _)]
  exact hsum.tsum_le_of_sum_le hfin

/-- **Levin's Lagrange Interpolation Theorem for simple sine-type entire functions**:
if `F : ℂ → ℂ` is of simple sine type `δ` with real zero sequence `lam : ℤ → ℝ` and
`f : ℝ → ℂ` is continuous and `δ`-band-limited, then for every `x : ℝ`, the Lagrange series
`∑_{j ∈ ℤ} f(lam j) * lagrangeKernel F (lam j) x` converges unconditionally (`HasSum`) to `f x`. -/
theorem IsSimpleSineType.hasSum_lagrangeInterpolation {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsBandLimited δ f) (x : ℝ) :
    HasSum (fun j : ℤ ↦ f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)) (f x) := by
  classical
  have hs_norm := hF.summable_norm_mul_lagrangeKernel hf_cont hf_bl x
  have hs := hs_norm.of_norm
  by_cases hFx : F (x : ℂ) = 0
  · obtain ⟨k, hkx⟩ := (hF.toIsSineType.zero_iff (x : ℂ)).mp hFx
    have hkx_r : x = lam k := ofReal_injective hkx
    subst hkx_r
    have hsingle : HasSum (fun j : ℤ ↦ f (lam j) * lagrangeKernel F (lam j : ℂ) (lam k : ℂ))
        (f (lam k) * lagrangeKernel F (lam k : ℂ) (lam k : ℂ)) :=
      hasSum_single k fun j hjk ↦ by
        rw [lagrangeKernel_zero_of_ne hF hjk.symm, mul_zero]
    rwa [lagrangeKernel_self (hF.deriv_ne_zero k), mul_one] at hsingle
  have hF_an : ∀ z : ℂ, AnalyticAt ℂ F z := fun z ↦
    (analyticOnNhd_univ_iff_differentiable.mpr hF.toIsSineType.differentiable) z (mem_univ z)
  let fLp : Lp (α := ℝ) ℂ 2 volume := hf_bl.memLp_two.toLp f
  let H : ℂ → ℂ := MeasureTheory.bochnerFourierExt δ fLp
  have hH_an : ∀ z : ℂ, AnalyticAt ℂ H z := fun z ↦
    (analyticOnNhd_univ_iff_differentiable.mpr
      (MeasureTheory.differentiable_bochnerFourierExt δ fLp)) z (mem_univ z)
  have hH_real : ∀ t : ℝ, H (t : ℂ) = f t := fun t ↦
    (hf_bl.eq_bochnerFourierExt_of_continuous hf_cont t).symm
  let Φ : ℂ → ℂ := fun ζ ↦ H ζ / (F ζ * (ζ - (x : ℂ)))
  obtain ⟨η, hη_pos, hcirc⟩ := hF.toIsSineType.exists_circle_avoiding
  obtain ⟨cη, hcη_pos, hlow⟩ := hF.toIsSineType.lower_bound hη_pos
  let R₀ : ℕ → ℝ := fun k ↦ max (2 * |x| + 2) ((k : ℝ) + 1)
  have hR₀_ge1 : ∀ k : ℕ, 1 ≤ R₀ k := fun k ↦
    le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let R : ℕ → ℝ := fun k ↦ (hcirc (R₀ k) (hR₀_ge1 k)).choose
  have hR_mem : ∀ k : ℕ, R k ∈ Set.Icc (R₀ k) (R₀ k + 1) := fun k ↦
    (hcirc (R₀ k) (hR₀_ge1 k)).choose_spec.1
  have hR_abs : ∀ k : ℕ, ∀ j : ℤ, η ≤ |R k - (|lam j|)| := fun k ↦
    (hcirc (R₀ k) (hR₀_ge1 k)).choose_spec.2.1
  have hR_dist : ∀ k : ℕ, ∀ (j : ℤ) (ζ : ℂ), ‖ζ‖ = R k → η ≤ ‖ζ - (lam j : ℂ)‖ := fun k ↦
    (hcirc (R₀ k) (hR₀_ge1 k)).choose_spec.2.2
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦
    lt_of_lt_of_le zero_lt_one ((hR₀_ge1 k).trans (hR_mem k).1)
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_right _ _).trans (hR_mem k).1)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let J : ℕ → Finset ℤ := fun k ↦ (hF.toIsSineType.finite_abs_le (R k)).toFinset
  have hJ_iff : ∀ k (j : ℤ), j ∈ J k ↔ |lam j| ≤ R k := fun k j ↦
    (hF.toIsSineType.finite_abs_le (R k)).mem_toFinset
  have hJ_lt : ∀ k {j : ℤ}, j ∈ J k → |lam j| < R k := fun k j hj ↦
    lt_of_le_of_ne ((hJ_iff k j).mp hj) fun heq ↦ by
      have hgap := hR_abs k j; rw [heq, sub_self, abs_zero] at hgap; linarith
  have hJ_cov : ∀ j : ℤ, ∃ K : ℕ, ∀ k ≥ K, j ∈ J k := fun j ↦ by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hR_top |lam j|)
    exact ⟨K, fun k hk ↦ (hJ_iff k j).mpr (hK k hk)⟩
  have hres_eq : ∀ k : ℕ,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(0, R k), Φ ζ) =
        f x / F (x : ℂ) -
          ∑ j ∈ J k, f (lam j) / (deriv F (lam j : ℂ) * ((x : ℂ) - (lam j : ℂ))) := by
    intro k
    let S : Finset ℂ := insert (x : ℂ) ((J k).image (fun j : ℤ ↦ (lam j : ℂ)))
    have hΦ_mero : MeromorphicOn Φ (closedBall (0 : ℂ) (R k)) := fun z _ ↦
      (hH_an z).meromorphicAt.fun_div
        ((hF_an z).meromorphicAt.fun_mul (analyticAt_id.sub analyticAt_const).meromorphicAt)
    have hS_ball : (S : Set ℂ) ⊆ ball (0 : ℂ) (R k) := by
      intro z hz
      simp only [S, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
        Finset.mem_coe] at hz
      rcases hz with rfl | ⟨j, hj, rfl⟩
      · have hx_lt : |x| < R k := by
          have : 2 * |x| + 2 ≤ R k := (le_max_left _ _).trans (hR_mem k).1
          linarith [abs_nonneg x]
        simpa [mem_ball, dist_zero_right] using hx_lt
      · simpa [mem_ball, dist_zero_right] using hJ_lt k hj
    have hS_supp : ∀ z ∈ closedBall (0 : ℂ) (R k), meromorphicOrderAt Φ z < 0 → z ∈ S := by
      intro z hz hlt
      by_contra hzS
      have hzx : z ≠ (x : ℂ) := fun h ↦ hzS (by simp [S, h])
      have hFz : F z ≠ 0 := fun h0 ↦ by
        obtain ⟨j, rfl⟩ := (hF.toIsSineType.zero_iff z).mp h0
        have hj_le : |lam j| ≤ R k := by simpa [mem_closedBall, dist_zero_right] using hz
        exact hzS (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ ((hJ_iff k j).mpr hj_le)))
      have hΦ_an : AnalyticAt ℂ Φ z :=
        (hH_an z).fun_div ((hF_an z).fun_mul (analyticAt_id.sub analyticAt_const))
          (mul_ne_zero hFz (sub_ne_zero.mpr hzx))
      exact not_lt_of_ge hΦ_an.meromorphicOrderAt_nonneg hlt
    have hthm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      (hR_pos k) S hΦ_mero hS_ball hS_supp
    have hres_x : TauCeti.Contour.residue Φ (x : ℂ) = f x / F (x : ℂ) := by
      have heq : Φ =ᶠ[𝓝[≠] (x : ℂ)] fun ζ ↦ (H ζ / F ζ) / (ζ - (x : ℂ)) := by
        refine .of_forall fun ζ ↦ ?_
        dsimp only [Φ]; rw [div_div, mul_comm (F ζ)]
      have hg : AnalyticAt ℂ (fun ζ ↦ H ζ / F ζ) (x : ℂ) :=
        (hH_an (x : ℂ)).fun_div (hF_an (x : ℂ)) hFx
      have hh : AnalyticAt ℂ (fun ζ ↦ ζ - (x : ℂ)) (x : ℂ) := analyticAt_id.sub analyticAt_const
      have hd : HasDerivAt (fun ζ ↦ ζ - (x : ℂ)) 1 (x : ℂ) := (hasDerivAt_id (x : ℂ)).sub_const _
      rw [TauCeti.Contour.residue_congr_nhdsNE heq,
        TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh (sub_self _)
          (hd.deriv ▸ one_ne_zero),
        hd.deriv, div_one, hH_real]
    have hres_lam : ∀ j ∈ J k, TauCeti.Contour.residue Φ (lam j : ℂ) =
        -(f (lam j) / (deriv F (lam j : ℂ) * ((x : ℂ) - (lam j : ℂ)))) := fun j _ ↦ by
      have hne : (lam j : ℂ) ≠ (x : ℂ) := fun heq ↦ hFx (heq ▸ hF.toIsSineType.apply_eq_zero j)
      have heq : Φ =ᶠ[𝓝[≠] (lam j : ℂ)] fun ζ ↦ (H ζ / (ζ - (x : ℂ))) / F ζ := by
        refine .of_forall fun ζ ↦ ?_
        dsimp only [Φ]; rw [div_div, mul_comm (F ζ)]
      have hg : AnalyticAt ℂ (fun ζ ↦ H ζ / (ζ - (x : ℂ))) (lam j : ℂ) :=
        (hH_an (lam j : ℂ)).fun_div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)
      rw [TauCeti.Contour.residue_congr_nhdsNE heq,
        TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg (hF_an (lam j : ℂ))
          (hF.toIsSineType.apply_eq_zero j) (hF.deriv_ne_zero j),
        hH_real, div_div, mul_comm ((lam j : ℂ) - (x : ℂ)) (deriv F _)]
      rw [show (lam j : ℂ) - (x : ℂ) = -((x : ℂ) - (lam j : ℂ)) by ring, mul_neg, div_neg]
    have hx_notMem : (x : ℂ) ∉ (J k).image (fun j : ℤ ↦ (lam j : ℂ)) := by
      simp only [Finset.mem_image]
      rintro ⟨j, _, heq⟩
      exact hFx (heq ▸ hF.toIsSineType.apply_eq_zero j)
    have hsum_S : ∑ s ∈ S, TauCeti.Contour.residue Φ s =
        f x / F (x : ℂ) -
          ∑ j ∈ J k, f (lam j) / (deriv F (lam j : ℂ) * ((x : ℂ) - (lam j : ℂ))) := by
      rw [Finset.sum_insert hx_notMem, hres_x,
        Finset.sum_image (fun i _ j _ hij ↦ hF.toIsSineType.injective (ofReal_injective hij)),
        Finset.sum_congr rfl hres_lam, Finset.sum_neg_distrib, sub_eq_add_neg]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [hthm, hsum_S, inv_mul_cancel_left₀ h2piI]
  have hdiff_norm : ∀ k : ℕ,
      ‖f x - ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖ ≤
        (‖F (x : ℂ)‖ / (Real.pi * cη)) *
          ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
            Real.exp (-δ * |R k * Real.sin θ|) *
              ‖H (R k * Complex.exp (θ * Complex.I))‖ := fun k ↦ by
    have hker_sum :
        ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ) =
          F (x : ℂ) *
            ∑ j ∈ J k, f (lam j) / (deriv F (lam j : ℂ) * ((x : ℂ) - (lam j : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (x : ℂ) ≠ (lam j : ℂ) := fun h ↦ hFx (h ▸ hF.toIsSineType.apply_eq_zero j)
      rw [lagrangeKernel_of_ne (hF.toIsSineType.apply_eq_zero j) hne]
      ring
    have hfx_eq :
        f x - ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ) =
          F (x : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(0, R k), Φ ζ)) := by
      rw [hres_eq k, hker_sum, mul_sub, mul_div_cancel₀ _ hFx]
    have hc_int_le : ‖∮ ζ in C(0, R k), Φ ζ‖ ≤
        (2 / cη) * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
          Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖ := by
      let g : ℝ → ℂ := fun θ ↦
        deriv (circleMap 0 (R k)) θ • Φ (circleMap 0 (R k) θ)
      have hg_cont : Continuous g := by
        have hF_ne_sph : ∀ θ : ℝ, F (circleMap 0 (R k) θ) ≠ 0 := fun θ ↦ by
          have hdist : ‖circleMap (0 : ℂ) (R k) θ‖ = R k := by
            simp [circleMap, abs_of_pos (hR_pos k)]
          have hge := hlow (circleMap 0 (R k) θ) fun j ↦ hR_dist k j _ hdist
          have hpos : 0 < cη * Real.exp (δ * |(circleMap (0 : ℂ) (R k) θ).im|) := by positivity
          exact norm_pos_iff.mp (hpos.trans_le hge)
        have hsub_ne_sph : ∀ θ : ℝ, circleMap (0 : ℂ) (R k) θ - (x : ℂ) ≠ 0 := fun θ h ↦ by
          have hnorm : ‖circleMap (0 : ℂ) (R k) θ‖ = |x| := by
            rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs]
          have hR_ge : 2 * |x| + 2 ≤ R k := (le_max_left _ _).trans (hR_mem k).1
          have hnorm' : ‖circleMap (0 : ℂ) (R k) θ‖ = R k := by
            simp [circleMap, abs_of_pos (hR_pos k)]
          linarith [abs_nonneg x]
        have hg_eq : g = fun θ : ℝ ↦
            ((R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              Φ (circleMap 0 (R k) θ) := by
          ext θ; dsimp only [g, smul_eq_mul]; rw [deriv_circleMap]; simp [circleMap]
        rw [hg_eq]
        have hH_cont : Continuous H :=
          (MeasureTheory.differentiable_bochnerFourierExt δ fLp).continuous
        have hF_cont : Continuous F := hF.toIsSineType.differentiable.continuous
        have hfac_cont : Continuous (fun θ : ℝ ↦
            (R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) :=
          (continuous_const.mul
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul
            continuous_const
        refine hfac_cont.mul (Continuous.div
          (hH_cont.comp (continuous_circleMap 0 (R k)))
          ((hF_cont.comp (continuous_circleMap 0 (R k))).mul
            ((continuous_circleMap 0 (R k)).sub continuous_const))
          fun θ ↦ mul_ne_zero (hF_ne_sph θ) (hsub_ne_sph θ))
      have hrhs_cont : Continuous (fun θ : ℝ ↦
          (2 / cη) * (Real.exp (-δ * |R k * Real.sin θ|) *
            ‖H (R k * Complex.exp (θ * Complex.I))‖)) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_abs.comp (continuous_const.mul Real.continuous_sin)))).mul
          (continuous_norm.comp
            ((MeasureTheory.differentiable_bochnerFourierExt δ fLp).continuous.comp
              (continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))))))
      have hpt : ∀ θ : ℝ, ‖g θ‖ ≤
          (2 / cη) * (Real.exp (-δ * |R k * Real.sin θ|) *
            ‖H (R k * Complex.exp (θ * Complex.I))‖) := fun θ ↦ by
        let ζ : ℂ := circleMap 0 (R k) θ
        have hζ_eq : ζ = (R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          simp [ζ, circleMap]
        have hζ_norm : ‖ζ‖ = R k := by
          simp [ζ, circleMap, abs_of_pos (hR_pos k)]
        have hζ_im : ζ.im = R k * Real.sin θ := by
          rw [hζ_eq, Complex.exp_mul_I]
          simp [Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hderiv_norm : ‖deriv (circleMap 0 (R k)) θ‖ = R k := by
          rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos (hR_pos k), Complex.norm_I,
            mul_one]
        have hsub_ge : R k / 2 ≤ ‖ζ - (x : ℂ)‖ := by
          have htri := norm_sub_norm_le ζ (x : ℂ)
          have hR_ge : 2 * |x| + 2 ≤ R k := (le_max_left _ _).trans (hR_mem k).1
          rw [hζ_norm, Complex.norm_real, Real.norm_eq_abs] at htri
          linarith
        have hF_ge : cη * Real.exp (δ * |R k * Real.sin θ|) ≤ ‖F ζ‖ := by
          rw [← hζ_im]
          exact hlow ζ fun j ↦ hR_dist k j ζ hζ_norm
        have hsub_pos : 0 < ‖ζ - (x : ℂ)‖ := lt_of_lt_of_le (half_pos (hR_pos k)) hsub_ge
        have hR_sub_le : R k / ‖ζ - (x : ℂ)‖ ≤ 2 :=
          (div_le_iff₀ hsub_pos).mpr (by linarith)
        have hF_inv_le : ‖F ζ‖⁻¹ ≤ (1 / cη) * Real.exp (-δ * |R k * Real.sin θ|) := by
          have h1 : ‖F ζ‖⁻¹ ≤ (cη * Real.exp (δ * |R k * Real.sin θ|))⁻¹ :=
            inv_anti₀ (by positivity) hF_ge
          rw [mul_inv, ← one_div cη, ← Real.exp_neg, ← neg_mul] at h1
          exact h1
        rw [show g θ = deriv (circleMap 0 (R k)) θ • Φ ζ from rfl, smul_eq_mul, norm_mul,
          hderiv_norm, show Φ ζ = H ζ / (F ζ * (ζ - (x : ℂ))) from rfl, norm_div, norm_mul,
          ← hζ_eq]
        calc R k * (‖H ζ‖ / (‖F ζ‖ * ‖ζ - (x : ℂ)‖))
            = (R k / ‖ζ - (x : ℂ)‖) * (‖F ζ‖⁻¹ * ‖H ζ‖) := by ring
          _ ≤ 2 * (((1 / cη) * Real.exp (-δ * |R k * Real.sin θ|)) * ‖H ζ‖) :=
              mul_le_mul hR_sub_le (mul_le_mul_of_nonneg_right hF_inv_le (norm_nonneg _))
                (by positivity) zero_le_two
          _ = (2 / cη) * (Real.exp (-δ * |R k * Real.sin θ|) * ‖H ζ‖) := by ring
      have hcirc_le : ‖∮ ζ in C(0, R k), Φ ζ‖ ≤
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (2 / cη) * (Real.exp (-δ * |R k * Real.sin θ|) *
              ‖H (R k * Complex.exp (θ * Complex.I))‖) :=
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
          (intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hg_cont.norm.intervalIntegrable 0 (2 * Real.pi))
            (hrhs_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ hpt θ)
      rwa [intervalIntegral.integral_const_mul] at hcirc_le
    rw [hfx_eq, norm_mul, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc ‖F (x : ℂ)‖ * ((2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, R k), Φ ζ‖)
        ≤ ‖F (x : ℂ)‖ * ((2 * Real.pi)⁻¹ *
            ((2 / cη) * ∫ θ in (0 : ℝ)..2 * Real.pi,
              Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc_int_le (by positivity)) (norm_nonneg _)
      _ = (‖F (x : ℂ)‖ / (Real.pi * cη)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
            Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖ := by
          have hcoeff : ‖F (x : ℂ)‖ * (2 * Real.pi)⁻¹ * (2 / cη) =
              ‖F (x : ℂ)‖ / (Real.pi * cη) := by
            field_simp [Real.pi_pos.ne', hcη_pos.ne']
          linear_combination hcoeff * ∫ θ in (0 : ℝ)..2 * Real.pi,
            Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖
  have htend_int : Tendsto (fun k : ℕ ↦
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖)
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_circle_exp_neg_mul_bochnerFourierExt hF.toIsSineType.pos fLp hR_top
  have htend_rhs : Tendsto (fun k : ℕ ↦
      (‖F (x : ℂ)‖ / (Real.pi * cη)) *
        ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
          Real.exp (-δ * |R k * Real.sin θ|) * ‖H (R k * Complex.exp (θ * Complex.I))‖)
      atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := ‖F (x : ℂ)‖ / (Real.pi * cη))).mul htend_int
    rwa [mul_zero] at hmul
  have htend_norm : Tendsto (fun k : ℕ ↦
      ‖f x - ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ norm_nonneg _) hdiff_norm
  have htend_sub : Tendsto (fun k : ℕ ↦
      f x - ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
  have htend_sum : Tendsto (fun k : ℕ ↦
      ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)) atTop (𝓝 (f x)) := by
    simpa using (tendsto_const_nhds (x := f x)).sub htend_sub
  have htend_J : Tendsto J atTop (atTop : Filter (Finset ℤ)) := by
    rw [Filter.tendsto_atTop]
    intro T
    rw [Filter.eventually_atTop]
    choose K hK using fun j : T ↦ hJ_cov j.1
    refine ⟨Finset.univ.sup K, fun k hk j hjT ↦ hK ⟨j, hjT⟩ k (le_trans (Finset.le_sup (f := K)
      (Finset.mem_univ (⟨j, hjT⟩ : T))) hk)⟩
  have hhas := hs.hasSum
  have htend_tsum : Tendsto (fun k : ℕ ↦
      ∑ j ∈ J k, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ)) atTop
      (𝓝 (∑' j : ℤ, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ))) :=
    hhas.comp htend_J
  have heq_fx : ∑' j : ℤ, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ) = f x :=
    tendsto_nhds_unique htend_tsum htend_sum
  rwa [heq_fx] at hhas

/-- Unconditional `tsum` form of Levin's Lagrange interpolation theorem for simple sine-type
entire functions. -/
theorem IsSimpleSineType.tsum_lagrangeInterpolation {δ : ℝ} {F : ℂ → ℂ} {lam : ℤ → ℝ}
    (hF : IsSimpleSineType δ F lam) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsBandLimited δ f) (x : ℝ) :
    ∑' j : ℤ, f (lam j) * lagrangeKernel F (lam j : ℂ) (x : ℂ) = f x :=
  (hF.hasSum_lagrangeInterpolation hf_cont hf_bl x).tsum_eq

/-- Real band-limited specialization of Levin's Lagrange interpolation theorem. -/
theorem IsSimpleSineType.hasSum_lagrangeInterpolation_of_isRealBandLimited {δ : ℝ} {F : ℂ → ℂ}
    {lam : ℤ → ℝ} (hF : IsSimpleSineType δ F lam) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsRealBandLimited δ f) (x : ℝ) :
    HasSum (fun j : ℤ ↦ (f (lam j) : ℂ) * lagrangeKernel F (lam j : ℂ) (x : ℂ)) (f x : ℂ) :=
  hF.hasSum_lagrangeInterpolation (Complex.continuous_ofReal.comp hf_cont) hf_bl.toIsBandLimited x

end LagrangeInterpolation

/-! ### 4. Canonical Whittaker–Shannon–Kotelnikov witness -/

section Witnesses

/-- **Whittaker–Shannon–Kotelnikov sampling expansion**: applying
`IsSimpleSineType.hasSum_lagrangeInterpolation` to `isSimpleSineType_sin_pi_mul` yields the
unconditional cardinal series expansion for every continuous `π`-band-limited function `f`. -/
theorem hasSum_sin_pi_lagrangeKernel {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsBandLimited Real.pi f) (x : ℝ) :
    HasSum (fun j : ℤ ↦
        f (j : ℝ) * lagrangeKernel (fun z ↦ Complex.sin (Real.pi * z)) (j : ℂ) (x : ℂ))
      (f x) :=
  isSimpleSineType_sin_pi_mul.hasSum_lagrangeInterpolation hf_cont hf_bl x

end Witnesses

end Complex
