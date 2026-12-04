module

public import PaperLib.Analysis.Gabor.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.Fourier.Uncertainty.Support
import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Time-Frequency Localization Operators and Prolate Spheroidal Singular Values

Spatial projection $P_T$, frequency projection $Q_\Omega = \mathcal{F}^{-1} P_\Omega \mathcal{F}$,
and the self-adjoint positive time-frequency localization operator
$S_{T, \Omega} = P_T Q_\Omega P_T$ on $L^2(\mathbb{R}, \mathbb{C})$, following Landau, Pollak,
and Slepian. All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.TimeFrequencyLocalization.spatialProj`: spatial orthogonal projection $P_T$ on
  $L^2(\mathbb{R}, \mathbb{C})$ onto a measurable set $T \subseteq \mathbb{R}$.
- `PaperLib.TimeFrequencyLocalization.freqProj`: frequency orthogonal projection
  $Q_\Omega = \mathcal{F}^{-1} P_\Omega \mathcal{F}$ onto a measurable set
  $\Omega \subseteq \mathbb{R}$.
- `PaperLib.TimeFrequencyLocalization.timeFreqLocOp`: time-frequency localization operator
  $S_{T, \Omega} = P_T Q_\Omega P_T$.
- `PaperLib.TimeFrequencyLocalization.timeFreqEigenvalueZero`,
  `PaperLib.TimeFrequencyLocalization.timeFreqEigenvalue`: $0$-indexed and $1$-indexed eigenvalues
  of $S_{T, \Omega}$ via approximation numbers.
- `PaperLib.TimeFrequencyLocalization.sincEigenvalueZero`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue`: $0$-indexed and $1$-indexed prolate
  spheroidal eigenvalues $\lambda_n(c)$ on $[-\sqrt{c}/2, \sqrt{c}/2]^2$.

## Main results

- Projection properties and phase-space covariance:
  `PaperLib.TimeFrequencyLocalization.spatialProj_def`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_ae`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_idempotent`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_adjoint`,
  `PaperLib.TimeFrequencyLocalization.norm_spatialProj_le`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_translateLp`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_modulateLp`,
  `PaperLib.TimeFrequencyLocalization.spatialProj_dilate`,
  `PaperLib.TimeFrequencyLocalization.freqProj_def`,
  `PaperLib.TimeFrequencyLocalization.freqProj_apply`,
  `PaperLib.TimeFrequencyLocalization.freqProj_idempotent`,
  `PaperLib.TimeFrequencyLocalization.freqProj_adjoint`,
  `PaperLib.TimeFrequencyLocalization.norm_freqProj_le`,
  `PaperLib.TimeFrequencyLocalization.freqProj_translateLp`,
  `PaperLib.TimeFrequencyLocalization.freqProj_modulateLp`,
  `PaperLib.TimeFrequencyLocalization.freqProj_dilate`.
- Positivity, concentration bounds, covariance, compactness, and strict contraction:
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_def`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_apply`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_isPositive`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_isSymmetric`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_isSelfAdjoint`,
  `PaperLib.TimeFrequencyLocalization.norm_timeFreqLocOp_le_one`,
  `PaperLib.TimeFrequencyLocalization.norm_sub_freqProj_comp_spatialProj_le`,
  `PaperLib.TimeFrequencyLocalization.norm_sub_timeFreqLocOp_le`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_conj_translateLp`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_conj_modulateLp`,
  `PaperLib.TimeFrequencyLocalization.timeFreqLocOp_conj_dilate`,
  `PaperLib.TimeFrequencyLocalization.isCompactOperator_timeFreqLocOp`,
  `PaperLib.TimeFrequencyLocalization.norm_timeFreqLocOp_lt_one_of_isCompact`.
- Prolate spheroidal eigenvalue invariance, bounds, and Courant–Fischer min-max:
  `PaperLib.TimeFrequencyLocalization.timeFreqEigenvalueZero_def`,
  `PaperLib.TimeFrequencyLocalization.timeFreqEigenvalue_def`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalueZero_def`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue_def`,
  `PaperLib.TimeFrequencyLocalization.timeFreqEigenvalue_Icc_eq_sincEigenvalue`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue_antitone`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue_nonneg`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue_le_one`,
  `PaperLib.TimeFrequencyLocalization.sincEigenvalue_lt_one`,
  `PaperLib.TimeFrequencyLocalization.le_sincEigenvalueZero_of_linearIndependent`,
  `PaperLib.TimeFrequencyLocalization.le_sincEigenvalue_of_linearIndependent`.

## References

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: `10.1007/978-1-4612-0003-1`.
- A. Osipov, V. Rokhlin, H. Xiao, *Prolate Spheroidal Wave Functions of Order Zero*,
  Springer, 2013. DOI: `10.1007/978-1-4614-8259-8`.
- D. Slepian, H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and
  Uncertainty - I*, Bell Syst. Tech. J. 40 (1961), 43–63.
  DOI: `10.1002/j.1538-7305.1961.tb03976.x`.
- H. J. Landau, H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and
  Uncertainty - II*, Bell Syst. Tech. J. 40 (1961), 65–84.
  DOI: `10.1002/j.1538-7305.1961.tb03977.x`.
- H. J. Landau, H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and
  Uncertainty - III: The Dimension of the Space of Essentially Time- and Band-Limited Signals*,
  Bell Syst. Tech. J. 41 (1962), 1295–1336. DOI: `10.1002/j.1538-7305.1962.tb03279.x`.
- I. Daubechies, *Time-frequency localization operators: a geometric phase space approach*,
  IEEE Trans. Inf. Theory 34 (1988), 605–612. DOI: `10.1109/18.9761`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate

namespace PaperLib.TimeFrequencyLocalization

/-! ### 1. Spatial and Frequency Projections on `L²(ℝ, ℂ)` -/

private lemma memLp_top_indicator_one {T : Set ℝ} (hT : MeasurableSet T) :
    MemLp (T.indicator (fun _ : ℝ ↦ (1 : ℂ))) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator hT) 1 (.of_forall fun x ↦ by
    by_cases hx : x ∈ T <;> simp [hx])

private def spatialSymbol (T : Set ℝ) (hT : MeasurableSet T) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_indicator_one hT).toLp (T.indicator (fun _ : ℝ ↦ (1 : ℂ)))

private lemma coeFn_spatialSymbol (T : Set ℝ) (hT : MeasurableSet T) :
    (⇑(spatialSymbol T hT) : ℝ → ℂ) =ᵐ[volume] T.indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
  (memLp_top_indicator_one hT).coeFn_toLp

private lemma norm_spatialSymbol_le_one (T : Set ℝ) (hT : MeasurableSet T) :
    ‖spatialSymbol T hT‖ ≤ 1 := by
  rw [spatialSymbol, Lp.norm_def, eLpNorm_exponent_top]
  · have h : eLpNormEssSup
        (⇑((memLp_top_indicator_one hT).toLp (T.indicator (fun _ : ℝ ↦ (1 : ℂ)))) : ℝ → ℂ)
        volume ≤ ENNReal.ofReal 1 :=
      eLpNormEssSup_le_of_ae_bound ((memLp_top_indicator_one hT).coeFn_toLp.mono fun x hx ↦ by
        rw [hx]; by_cases hxT : x ∈ T <;> simp [hxT])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal zero_le_one)
  · exact Lp.aestronglyMeasurable _

private lemma adjoint_linearIsometryEquiv_toCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    ContinuousLinearMap.adjoint U.toContinuousLinearEquiv.toContinuousLinearMap =
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simpa using (U.inner_map_map (U.symm x) y).symm

private lemma fourierTransformₗᵢ_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
        (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) =
        Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
          (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  let ψ : ℝ → ℂ := fun x ↦ (|c| ^ ((1 : ℝ) / 2) : ℝ) • (φ : ℝ → ℂ) (c * x)
  have hψ1 : Integrable ψ volume := (hφ1.comp_mul_left' hc).smul (|c| ^ ((1 : ℝ) / 2) : ℝ)
  have hψ2 : MemLp ψ 2 volume := by
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    simpa only [ψ, hfin, smul_eq_mul] using hφ2.unitaryDilate hc
  have hdil_toLp : Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (hφ2.toLp (φ : ℝ → ℂ)) =
      hψ2.toLp ψ := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (hφ2.toLp (φ : ℝ → ℂ)),
      hqmp.ae_eq_comp hφ2.coeFn_toLp, hψ2.coeFn_toLp] with x h1 h2 h3
    simp only [Function.comp_apply, hfin, smul_eq_mul] at h1 h2; rw [h1, h2, h3]
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp (φ : ℝ → ℂ) from rfl, hdil_toLp]
  have hqmp_inv := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  filter_upwards [hψ1.coeFn_fourier_toLp hψ2,
    Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      (Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp (φ : ℝ → ℂ))),
    hqmp_inv.ae_eq_comp (hφ1.coeFn_fourier_toLp hφ2)] with ξ h1 h2 h3
  simp only [Function.comp_apply, hfin, smul_eq_mul] at h2 h3
  change (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hψ2.toLp ψ)) : ℝ → ℂ) ξ = _ at h1
  change (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
    (Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp (φ : ℝ → ℂ)))) : ℝ → ℂ) ξ = _ at h2
  change (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp (φ : ℝ → ℂ))) : ℝ → ℂ) (c⁻¹ * ξ) = _ at h3
  rw [h1, h2, h3]
  simp only [Real.fourier_eq', ψ, smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.real_smul]
  have hpull : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
        (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * φ (c * v))) =
      (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) * φ (c * v) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  rw [hpull]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (c⁻¹ * ξ * y)) * Complex.I) * φ y) c
  have heq_int : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) * φ (c * v)) =
      ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (c⁻¹ * ξ * (c * v))) * Complex.I) *
        φ (c * v) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; congr 3; push_cast
    have hmul : ((c : ℂ))⁻¹ * (ξ : ℂ) * ((c : ℂ) * (x : ℂ)) = (ξ : ℂ) * (x : ℂ) := by
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      field_simp [hcC]
    rw [hmul]
  rw [heq_int, hcov, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [abs_inv, Real.inv_rpow habs.le, ← Real.rpow_neg habs.le, ← Real.rpow_neg_one,
    ← Real.rpow_add habs]
  congr 1; ring

/-- Spatial orthogonal projection `P_T : L²(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ)` onto a measurable set `T ⊆ ℝ`,
defined as multiplication by `T.indicator 1`. -/
def spatialProj (T : Set ℝ) (hT : MeasurableSet T) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator (spatialSymbol T hT)

theorem spatialProj_def (T : Set ℝ) (hT : MeasurableSet T) :
    spatialProj T hT = Lp.multiplicationOperator
      (((memLp_top_const (1 : ℂ)).indicator hT.nullMeasurableSet).toLp
        (T.indicator (fun _ : ℝ ↦ (1 : ℂ)))) := by rfl

/-- Almost-everywhere evaluation formula for `spatialProj T hT`:
`spatialProj T hT f =ᵐ[volume] T.indicator f`. -/
theorem spatialProj_ae (T : Set ℝ) (hT : MeasurableSet T) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(spatialProj T hT f) : ℝ → ℂ) =ᵐ[volume] T.indicator (⇑f : ℝ → ℂ) := by
  rw [spatialProj]
  filter_upwards [Lp.multiplicationOperator_ae (spatialSymbol T hT) f,
    coeFn_spatialSymbol T hT] with x hx hs
  rw [hx, hs, smul_eq_mul]; by_cases hxT : x ∈ T <;> simp [hxT]

/-- `spatialProj T hT` is idempotent: `P_T ∘L P_T = P_T`. -/
@[simp] theorem spatialProj_idempotent (T : Set ℝ) (hT : MeasurableSet T) :
    spatialProj T hT ∘L spatialProj T hT = spatialProj T hT := by
  ext f
  filter_upwards [spatialProj_ae T hT (spatialProj T hT f), spatialProj_ae T hT f] with x h1 h2
  rw [comp_apply, h1]; by_cases hxT : x ∈ T <;> simp [hxT, h2]

/-- `spatialProj T hT` is self-adjoint: `(P_T)† = P_T`. -/
@[simp] theorem spatialProj_adjoint (T : Set ℝ) (hT : MeasurableSet T) :
    ContinuousLinearMap.adjoint (spatialProj T hT) = spatialProj T hT := by
  rw [spatialProj, Lp.adjoint_multiplicationOperator]; congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (spatialSymbol T hT), coeFn_spatialSymbol T hT] with x h1 h2
  rw [h1, Pi.star_apply, h2]; by_cases hxT : x ∈ T <;> simp [hxT]

/-- Operator norm contraction bound `‖spatialProj T hT‖ ≤ 1`. -/
theorem norm_spatialProj_le (T : Set ℝ) (hT : MeasurableSet T) : ‖spatialProj T hT‖ ≤ 1 := by
  rw [spatialProj]
  exact (Lp.norm_multiplicationOperator_le (spatialSymbol T hT)).trans
    (norm_spatialSymbol_le_one T hT)

/-- Translation covariance of `spatialProj`: `T_a (P_T f) = P_{(· - a) ⁻¹' T} (T_a f)`. -/
theorem spatialProj_translateLp (a : ℝ) (T : Set ℝ) (hT : MeasurableSet T)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.translateLp a (spatialProj T hT f) =
      spatialProj ((fun x : ℝ ↦ x - a) ⁻¹' T) (hT.preimage (measurable_sub_const a))
        (Gabor.translateLp a f) := by
  apply Lp.ext
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving
  filter_upwards [Gabor.coeFn_translateLp a (spatialProj T hT f),
    hqmp.ae_eq_comp (spatialProj_ae T hT f),
    spatialProj_ae ((fun x : ℝ ↦ x - a) ⁻¹' T) (hT.preimage (measurable_sub_const a))
      (Gabor.translateLp a f),
    Gabor.coeFn_translateLp a f] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Gabor.translateFun_apply] at h1 h2 h4
  rw [h1, h2, h3]; by_cases hx : x - a ∈ T <;> simp [hx, h4]

/-- Modulation invariance of `spatialProj`: `M_b (P_T f) = P_T (M_b f)`. -/
theorem spatialProj_modulateLp (b : ℝ) (T : Set ℝ) (hT : MeasurableSet T)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.modulateLp b (spatialProj T hT f) = spatialProj T hT (Gabor.modulateLp b f) := by
  apply Lp.ext
  filter_upwards [Gabor.coeFn_modulateLp b (spatialProj T hT f), spatialProj_ae T hT f,
    spatialProj_ae T hT (Gabor.modulateLp b f), Gabor.coeFn_modulateLp b f] with x h1 h2 h3 h4
  simp only [Gabor.modulateFun_apply] at h1 h4
  rw [h1, h2, h3]; by_cases hx : x ∈ T <;> simp [hx, h4]

/-- Dilation covariance of `spatialProj`: `D_c (P_T f) = P_{(c * ·) ⁻¹' T} (D_c f)`. -/
theorem spatialProj_dilate {c : ℝ} (hc : c ≠ 0) (T : Set ℝ) (hT : MeasurableSet T)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (spatialProj T hT f) =
      spatialProj ((fun x : ℝ ↦ c * x) ⁻¹' T) (hT.preimage (measurable_const_mul c))
        (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := by
  apply Lp.ext
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (spatialProj T hT f),
    hqmp.ae_eq_comp (spatialProj_ae T hT f),
    spatialProj_ae ((fun x : ℝ ↦ c * x) ⁻¹' T) (hT.preimage (measurable_const_mul c))
      (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f),
    Lp.coeFn_dilateLinearIsometryEquiv c hc f] with x h1 h2 h3 h4
  simp only [Function.comp_apply, smul_eq_mul] at h1 h2 h4
  rw [h1, h2, h3]; by_cases hx : c * x ∈ T <;> simp [hx, h4]

/-- Frequency orthogonal projection `Q_Ω = 𝓕⁻¹ ∘L P_Ω ∘L 𝓕` on `L²(ℝ, ℂ)` onto a measurable
frequency set `Ω ⊆ ℝ`. -/
def freqProj (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    spatialProj Ω hΩ ∘L (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem freqProj_def (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    freqProj Ω hΩ =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        spatialProj Ω hΩ ∘L
        (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Pointwise evaluation formula for `freqProj Ω hΩ`: `freqProj Ω hΩ f = 𝓕⁻¹ (P_Ω (𝓕 f))`. -/
@[simp] theorem freqProj_apply (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqProj Ω hΩ f =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (spatialProj Ω hΩ (Lp.fourierTransformₗᵢ ℝ ℂ f)) := by
  rfl

/-- `freqProj Ω hΩ` is idempotent: `Q_Ω ∘L Q_Ω = Q_Ω`. -/
@[simp] theorem freqProj_idempotent (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    freqProj Ω hΩ ∘L freqProj Ω hΩ = freqProj Ω hΩ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [comp_apply, freqProj_apply, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (DFunLike.congr_fun (spatialProj_idempotent Ω hΩ) _)

/-- `freqProj Ω hΩ` is self-adjoint: `(Q_Ω)† = Q_Ω`. -/
@[simp] theorem freqProj_adjoint (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    ContinuousLinearMap.adjoint (freqProj Ω hΩ) = freqProj Ω hΩ := by
  rw [freqProj, adjoint_comp, adjoint_comp, adjoint_linearIsometryEquiv_toCLM,
    adjoint_linearIsometryEquiv_toCLM, LinearIsometryEquiv.symm_symm, spatialProj_adjoint,
    comp_assoc]

/-- Operator norm contraction bound `‖freqProj Ω hΩ‖ ≤ 1`. -/
theorem norm_freqProj_le (Ω : Set ℝ) (hΩ : MeasurableSet Ω) : ‖freqProj Ω hΩ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, freqProj_apply, LinearIsometryEquiv.norm_map]
  exact ((le_opNorm (spatialProj Ω hΩ) _).trans
    (mul_le_mul_of_nonneg_right (norm_spatialProj_le Ω hΩ) (norm_nonneg _))).trans_eq
    (by rw [one_mul, LinearIsometryEquiv.norm_map])

/-- Translation invariance of `freqProj`: `T_a (Q_Ω f) = Q_Ω (T_a f)`. -/
theorem freqProj_translateLp (a : ℝ) (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.translateLp a (freqProj Ω hΩ f) = freqProj Ω hΩ (Gabor.translateLp a f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  have htr : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp a g) =
        Gabor.modulateLp (-a) (Lp.fourierTransformₗᵢ ℝ ℂ g) := fun g ↦ by
    simpa [Gabor.timeFreqShiftLp_apply] using Gabor.fourierTransform_timeFreqShiftLp a 0 g
  rw [htr, freqProj_apply, freqProj_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, spatialProj_modulateLp, htr]

/-- Modulation covariance of `freqProj`: `M_b (Q_Ω f) = Q_{(· - b) ⁻¹' Ω} (M_b f)`. -/
theorem freqProj_modulateLp (b : ℝ) (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.modulateLp b (freqProj Ω hΩ f) =
      freqProj ((fun ξ : ℝ ↦ ξ - b) ⁻¹' Ω) (hΩ.preimage (measurable_sub_const b))
        (Gabor.modulateLp b f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  have hmod : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp b g) =
        Gabor.translateLp b (Lp.fourierTransformₗᵢ ℝ ℂ g) := fun g ↦ by
    simpa [Gabor.timeFreqShiftLp_apply] using Gabor.fourierTransform_timeFreqShiftLp 0 b g
  rw [hmod, freqProj_apply, freqProj_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, spatialProj_translateLp, hmod]

/-- Dilation covariance of `freqProj`: `D_c (Q_Ω f) = Q_{(c⁻¹ * ·) ⁻¹' Ω} (D_c f)`. -/
theorem freqProj_dilate {c : ℝ} (hc : c ≠ 0) (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (freqProj Ω hΩ f) =
      freqProj ((fun ξ : ℝ ↦ c⁻¹ * ξ) ⁻¹' Ω) (hΩ.preimage (measurable_const_mul c⁻¹))
        (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [fourierTransformₗᵢ_dilateLinearIsometryEquiv hc, freqProj_apply, freqProj_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    spatialProj_dilate (inv_ne_zero hc), fourierTransformₗᵢ_dilateLinearIsometryEquiv hc]

/-! ### 2. Time-Frequency Localization Operator `S_{T, Ω} = P_T Q_Ω P_T` -/

/-- The time-frequency localization operator `S_{T, Ω} = P_T ∘L Q_Ω ∘L P_T` on `L²(ℝ, ℂ)`
associated with measurable spatial set `T ⊆ ℝ` and frequency set `Ω ⊆ ℝ`. -/
def timeFreqLocOp (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  spatialProj T hT ∘L freqProj Ω hΩ ∘L spatialProj T hT

theorem timeFreqLocOp_def (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    timeFreqLocOp T Ω hT hΩ = spatialProj T hT ∘L freqProj Ω hΩ ∘L spatialProj T hT := by rfl

/-- Pointwise evaluation formula for `timeFreqLocOp`. -/
@[simp] theorem timeFreqLocOp_apply (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqLocOp T Ω hT hΩ f = spatialProj T hT (freqProj Ω hΩ (spatialProj T hT f)) := by
  rfl

private lemma timeFreqLocOp_eq_adjoint_comp_self (T Ω : Set ℝ) (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) :
    timeFreqLocOp T Ω hT hΩ =
      ContinuousLinearMap.adjoint (freqProj Ω hΩ ∘L spatialProj T hT) ∘L
        (freqProj Ω hΩ ∘L spatialProj T hT) := by
  rw [adjoint_comp, spatialProj_adjoint, freqProj_adjoint, timeFreqLocOp, comp_assoc,
    ← comp_assoc (freqProj Ω hΩ), freqProj_idempotent]

/-- `timeFreqLocOp T Ω hT hΩ` is a positive operator on `L²(ℝ, ℂ)`. -/
theorem timeFreqLocOp_isPositive (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    (timeFreqLocOp T Ω hT hΩ).IsPositive := by
  rw [timeFreqLocOp_eq_adjoint_comp_self]; exact isPositive_adjoint_comp_self _

/-- `timeFreqLocOp T Ω hT hΩ` is a symmetric linear operator on `L²(ℝ, ℂ)`. -/
theorem timeFreqLocOp_isSymmetric (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    (timeFreqLocOp T Ω hT hΩ :
      Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)).IsSymmetric :=
  (timeFreqLocOp_isPositive T Ω hT hΩ).isSymmetric

/-- `timeFreqLocOp T Ω hT hΩ` is self-adjoint on `L²(ℝ, ℂ)`. -/
theorem timeFreqLocOp_isSelfAdjoint (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    IsSelfAdjoint (timeFreqLocOp T Ω hT hΩ) :=
  (timeFreqLocOp_isPositive T Ω hT hΩ).isSelfAdjoint

/-- Operator norm contraction bound `‖timeFreqLocOp T Ω hT hΩ‖ ≤ 1`. -/
theorem norm_timeFreqLocOp_le_one (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω) :
    ‖timeFreqLocOp T Ω hT hΩ‖ ≤ 1 := by
  rw [timeFreqLocOp]
  calc ‖spatialProj T hT ∘L (freqProj Ω hΩ ∘L spatialProj T hT)‖
      ≤ ‖spatialProj T hT‖ * ‖freqProj Ω hΩ ∘L spatialProj T hT‖ := opNorm_comp_le _ _
    _ ≤ ‖spatialProj T hT‖ * (‖freqProj Ω hΩ‖ * ‖spatialProj T hT‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul (norm_spatialProj_le T hT)
          (mul_le_mul (norm_freqProj_le Ω hΩ) (norm_spatialProj_le T hT) (norm_nonneg _)
            zero_le_one)
          (by positivity) zero_le_one
    _ = 1 := by norm_num

/-- Approximate time-frequency concentration error for `Q_Ω P_T`:
`‖f - Q_Ω (P_T f)‖ ≤ ‖f - Q_Ω f‖ + ‖f - P_T f‖`. -/
theorem norm_sub_freqProj_comp_spatialProj_le (T Ω : Set ℝ) (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f - freqProj Ω hΩ (spatialProj T hT f)‖ ≤
      ‖f - freqProj Ω hΩ f‖ + ‖f - spatialProj T hT f‖ := by
  have hsplit : f - freqProj Ω hΩ (spatialProj T hT f) =
      (f - freqProj Ω hΩ f) + freqProj Ω hΩ (f - spatialProj T hT f) := by rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖freqProj Ω hΩ (f - spatialProj T hT f)‖ ≤ ‖f - spatialProj T hT f‖ :=
    (le_opNorm (freqProj Ω hΩ) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_freqProj_le Ω hΩ))
  linarith [norm_add_le (f - freqProj Ω hΩ f) (freqProj Ω hΩ (f - spatialProj T hT f))]

/-- Landau-Pollak-Slepian localization error bound for `S_{T, Ω} = P_T Q_Ω P_T`:
`‖f - S_{T, Ω} f‖ ≤ ‖f - Q_Ω f‖ + 2 * ‖f - P_T f‖`. -/
theorem norm_sub_timeFreqLocOp_le (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f - timeFreqLocOp T Ω hT hΩ f‖ ≤ ‖f - freqProj Ω hΩ f‖ + 2 * ‖f - spatialProj T hT f‖ := by
  have hsplit : f - timeFreqLocOp T Ω hT hΩ f =
      (f - spatialProj T hT f) + spatialProj T hT (f - freqProj Ω hΩ (spatialProj T hT f)) := by
    rw [timeFreqLocOp_apply, map_sub]; abel
  rw [hsplit]
  have h1 : ‖spatialProj T hT (f - freqProj Ω hΩ (spatialProj T hT f))‖ ≤
      ‖f - freqProj Ω hΩ (spatialProj T hT f)‖ :=
    (le_opNorm (spatialProj T hT) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_spatialProj_le T hT))
  linarith [norm_add_le (f - spatialProj T hT f)
    (spatialProj T hT (f - freqProj Ω hΩ (spatialProj T hT f))),
    norm_sub_freqProj_comp_spatialProj_le T Ω hT hΩ f]

/-- Unitary conjugation of `timeFreqLocOp` by translation `T_a` shifts the spatial window by `a`:
`T_a S_{T, Ω} T_a⁻¹ = S_{(· - a) ⁻¹' T, Ω}`. -/
theorem timeFreqLocOp_conj_translateLp (a : ℝ) (T Ω : Set ℝ) (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) :
    (Gabor.translateLp a).conjStarAlgEquiv (timeFreqLocOp T Ω hT hΩ) =
      timeFreqLocOp ((fun x : ℝ ↦ x - a) ⁻¹' T) Ω (hT.preimage (measurable_sub_const a)) hΩ := by
  ext f; simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, timeFreqLocOp_apply]
  rw [spatialProj_translateLp, freqProj_translateLp, spatialProj_translateLp,
    LinearIsometryEquiv.apply_symm_apply]

/-- Unitary conjugation of `timeFreqLocOp` by modulation `M_b` shifts the frequency window by `b`:
`M_b S_{T, Ω} M_b⁻¹ = S_{T, (· - b) ⁻¹' Ω}`. -/
theorem timeFreqLocOp_conj_modulateLp (b : ℝ) (T Ω : Set ℝ) (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) :
    (Gabor.modulateLp b).conjStarAlgEquiv (timeFreqLocOp T Ω hT hΩ) =
      timeFreqLocOp T ((fun ξ : ℝ ↦ ξ - b) ⁻¹' Ω) hT (hΩ.preimage (measurable_sub_const b)) := by
  ext f; simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, timeFreqLocOp_apply]
  rw [spatialProj_modulateLp, freqProj_modulateLp, spatialProj_modulateLp,
    LinearIsometryEquiv.apply_symm_apply]

/-- Unitary conjugation of `timeFreqLocOp` by dilation `D_c` rescales spatial and frequency
windows reciprocally: `D_c S_{T, Ω} D_c⁻¹ = S_{(c * ·) ⁻¹' T, (c⁻¹ * ·) ⁻¹' Ω}`. -/
theorem timeFreqLocOp_conj_dilate {c : ℝ} (hc : c ≠ 0) (T Ω : Set ℝ) (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) :
    (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).conjStarAlgEquiv (timeFreqLocOp T Ω hT hΩ) =
      timeFreqLocOp ((fun x : ℝ ↦ c * x) ⁻¹' T) ((fun ξ : ℝ ↦ c⁻¹ * ξ) ⁻¹' Ω)
        (hT.preimage (measurable_const_mul c)) (hΩ.preimage (measurable_const_mul c⁻¹)) := by
  ext f; simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, timeFreqLocOp_apply]
  rw [spatialProj_dilate hc, freqProj_dilate hc, spatialProj_dilate hc,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### 3. Compactness and Strict Norm Contraction for Bounded Windows -/

private lemma memLp_prod_locKernel {T Ω : Set ℝ} (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (hT_fin : volume T ≠ ∞) (hΩ_fin : volume Ω ≠ ∞) :
    MemLp (fun p : ℝ × ℝ ↦
      Ω.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.1 *
        (Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) *
          T.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.2)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ω.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (aestronglyMeasurable_const.indicator hΩ).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ T.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (aestronglyMeasurable_const.indicator hT).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hexp : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm (h1.mul (hexp.aestronglyMeasurable.mul h2))).mpr ?_
  have hintΩ : Integrable (Ω.indicator (fun _ : ℝ ↦ (1 : ℝ))) (volume : Measure ℝ) :=
    (integrableOn_const (hs := hΩ_fin)).integrable_indicator hΩ
  have hintT : Integrable (T.indicator (fun _ : ℝ ↦ (1 : ℝ))) (volume : Measure ℝ) :=
    (integrableOn_const (hs := hT_fin)).integrable_indicator hT
  refine (hintΩ.mul_prod hintT).congr (.of_forall fun p ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hnorm_exp : ‖Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (p.2 : ℂ) =
      ((-2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hnorm_exp, one_mul, mul_pow]
  by_cases hp1 : p.1 ∈ Ω <;> by_cases hp2 : p.2 ∈ T <;> simp [hp1, hp2]

private lemma integrable_indicator_of_memLp_two {T : Set ℝ} (hT : MeasurableSet T)
    (hT_fin : volume T ≠ ∞) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (T.indicator (⇑f : ℝ → ℂ)) (volume : Measure ℝ) := by
  refine (memLp_one_iff_integrable.mp
    ((Lp.memLp (indicatorConstLp 2 hT hT_fin (1 : ℂ))).mul (Lp.memLp f))).congr ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := hT_fin) (c := (1 : ℂ))]
    with x hx
  simp only [Pi.mul_apply, hx]
  by_cases hxT : x ∈ T <;> simp [hxT]

/-- For finite-measure sets `T, Ω ⊆ ℝ`, `timeFreqLocOp T Ω hT hΩ` is a compact operator on
`L²(ℝ, ℂ)`. -/
theorem isCompactOperator_timeFreqLocOp {T Ω : Set ℝ} (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (hT_fin : volume T ≠ ∞) (hΩ_fin : volume Ω ≠ ∞) :
    IsCompactOperator (timeFreqLocOp T Ω hT hΩ) := by
  let k : ℝ × ℝ → ℂ := fun p ↦
    Ω.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.1 *
      (Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) *
        T.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.2)
  have hk_mem := memLp_prod_locKernel hT hΩ hT_fin hΩ_fin
  let K : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hk_mem.toLp k
  have hmid : spatialProj Ω hΩ ∘L
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      spatialProj T hT = hilbertSchmidtIntegralCLM K := by
    ext f
    let g₁ : ℝ → ℂ := T.indicator (⇑f : ℝ → ℂ)
    have hg₁_mem : MemLp g₁ 2 (volume : Measure ℝ) := (Lp.memLp f).indicator hT.nullMeasurableSet
    have hg₁_int : Integrable g₁ (volume : Measure ℝ) :=
      integrable_indicator_of_memLp_two hT hT_fin f
    have hPf : spatialProj T hT f = hg₁_mem.toLp g₁ :=
      Lp.ext ((spatialProj_ae T hT f).trans hg₁_mem.coeFn_toLp.symm)
    have hae_prod := Measure.ae_ae_of_ae_prod (p := fun p : ℝ × ℝ ↦ (K : ℝ × ℝ → ℂ) p = k p)
      hk_mem.coeFn_toLp
    filter_upwards [spatialProj_ae Ω hΩ (Lp.fourierTransformₗᵢ ℝ ℂ (spatialProj T hT f)),
      hg₁_int.coeFn_fourier_toLp hg₁_mem, coeFn_hilbertSchmidtIntegralCLM K f, hae_prod]
      with ξ h1 h2 h3 hKξ
    rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1, hPf]
    change Ω.indicator (⇑(𝓕 (hg₁_mem.toLp g₁) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
      (⇑(hilbertSchmidtIntegralCLM K f) : ℝ → ℂ) ξ
    rw [h3, show Ω.indicator (⇑(𝓕 (hg₁_mem.toLp g₁) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
      Ω.indicator (𝓕 g₁) ξ by by_cases hξ : ξ ∈ Ω <;> simp [hξ, h2],
      show (∫ x : ℝ, (K : ℝ × ℝ → ℂ) (ξ, x) * f x) = ∫ x : ℝ, k (ξ, x) * f x from
        integral_congr_ae (hKξ.mono fun x hx ↦ by dsimp only; rw [hx])]
    by_cases hξ : ξ ∈ Ω
    · simp only [Set.indicator_of_mem hξ, Real.fourier_eq', k, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, one_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [g₁]
      by_cases hx : x ∈ T
      · simp only [hx, Set.indicator_of_mem, mul_one, mul_assoc]; congr 2; push_cast; ring
      · simp [hx]
    · simp [hξ, k]
  have hcomp : timeFreqLocOp T Ω hT hΩ =
      (spatialProj T hT ∘L
        (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap) *
      (spatialProj Ω hΩ ∘L
        (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        spatialProj T hT) := by ext f; rfl
  rw [hcomp, hmid]; exact (isCompactOperator_hilbertSchmidtIntegralCLM K).mul_left _

private lemma eq_of_proj_norm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : H →L[ℂ] H) (hP_idem : P ∘L P = P)
    (hP_adj : ContinuousLinearMap.adjoint P = P) {x : H} (hx : ‖P x‖ = ‖x‖) : P x = x := by
  have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [inner_sub_right, ← adjoint_inner_left, hP_adj,
      show P (P x) = (P ∘L P) x from rfl, hP_idem, sub_self]
  have hpyth := norm_add_sq (𝕜 := ℂ) (P x) (x - P x)
  rw [add_sub_cancel, horth, map_zero, mul_zero, add_zero, hx] at hpyth
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

private lemma eq_zero_of_timeFreqLocOp_fixed {T Ω : Set ℝ} (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) (hT_cpt : IsCompact T) (hΩ_cpt : IsCompact Ω)
    {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : timeFreqLocOp T Ω hT hΩ y = y) : y = 0 := by
  have hy_norm : ‖y‖ ≤ ‖freqProj Ω hΩ (spatialProj T hT y)‖ := by
    calc ‖y‖ = ‖spatialProj T hT (freqProj Ω hΩ (spatialProj T hT y))‖ := by
          rw [← timeFreqLocOp_apply, hy]
      _ ≤ ‖freqProj Ω hΩ (spatialProj T hT y)‖ :=
        (le_opNorm (spatialProj T hT) _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_spatialProj_le T hT))
  have hQP_norm : ‖freqProj Ω hΩ (spatialProj T hT y)‖ ≤ ‖spatialProj T hT y‖ :=
    (le_opNorm (freqProj Ω hΩ) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_freqProj_le Ω hΩ))
  have hP_norm : ‖spatialProj T hT y‖ ≤ ‖y‖ :=
    (le_opNorm (spatialProj T hT) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_spatialProj_le T hT))
  have hP_eq : spatialProj T hT y = y :=
    eq_of_proj_norm_eq (spatialProj T hT) (spatialProj_idempotent T hT) (spatialProj_adjoint T hT)
      (le_antisymm hP_norm (hy_norm.trans hQP_norm))
  have hQ_eq : freqProj Ω hΩ y = y := by
    have hy_norm' : ‖y‖ ≤ ‖freqProj Ω hΩ y‖ := by rwa [hP_eq] at hy_norm
    have hQP_norm' : ‖freqProj Ω hΩ y‖ ≤ ‖y‖ := by rwa [hP_eq] at hQP_norm
    exact eq_of_proj_norm_eq (freqProj Ω hΩ) (freqProj_idempotent Ω hΩ) (freqProj_adjoint Ω hΩ)
      (le_antisymm hQP_norm' hy_norm')
  let g : ℝ → ℂ := T.indicator (⇑y : ℝ → ℂ)
  have hg_ae : (⇑y : ℝ → ℂ) =ᵐ[volume] g :=
    (show (⇑(spatialProj T hT y) : ℝ → ℂ) = (⇑y : ℝ → ℂ) by rw [hP_eq]) ▸ spatialProj_ae T hT y
  have hg_mem : MemLp g 2 (volume : Measure ℝ) := (Lp.memLp y).indicator hT.nullMeasurableSet
  have hg_int : Integrable g (volume : Measure ℝ) :=
    integrable_indicator_of_memLp_two hT hT_cpt.measure_lt_top.ne y
  have hg_supp : HasCompactSupport g := hT_cpt.of_isClosed_subset (isClosed_tsupport g)
    (closure_minimal (fun x hx ↦ by by_contra hxT; simp [g, hxT] at hx) hT_cpt.isClosed)
  have hFy_ae : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ y) : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
    rw [Lp.ext (hg_ae.trans hg_mem.coeFn_toLp.symm)]; exact hg_int.coeFn_fourier_toLp hg_mem
  have hPFy : spatialProj Ω hΩ (Lp.fourierTransformₗᵢ ℝ ℂ y) = Lp.fourierTransformₗᵢ ℝ ℂ y := by
    rw [freqProj_apply] at hQ_eq
    have h2 := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) hQ_eq
    rwa [LinearIsometryEquiv.apply_symm_apply] at h2
  have hFg_ae_zero : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∈ Ωᶜ → 𝓕 g ξ = 0 := by
    have h1 : (⇑(spatialProj Ω hΩ (Lp.fourierTransformₗᵢ ℝ ℂ y)) : ℝ → ℂ) =
        (⇑(Lp.fourierTransformₗᵢ ℝ ℂ y) : ℝ → ℂ) := by rw [hPFy]
    filter_upwards [spatialProj_ae Ω hΩ (Lp.fourierTransformₗᵢ ℝ ℂ y), hFy_ae]
      with ξ hξ1 hξ2 hξ_not
    rw [h1, hξ2] at hξ1; rw [hξ1]; exact Set.indicator_of_notMem hξ_not _
  have hFg_zero_compl : ∀ ξ ∈ Ωᶜ, 𝓕 g ξ = 0 := fun ξ hξ ↦ by
    by_contra hne
    have hopen : IsOpen (Ωᶜ ∩ {ζ : ℝ | 𝓕 g ζ ≠ 0}) :=
      hΩ_cpt.isClosed.isOpen_compl.inter (isOpen_ne.preimage hg_int.continuous_fourier)
    have hsub : Ωᶜ ∩ {ζ : ℝ | 𝓕 g ζ ≠ 0} ⊆ {ζ : ℝ | ¬(ζ ∈ Ωᶜ → 𝓕 g ζ = 0)} :=
      fun ζ hζ imp ↦ hζ.2 (imp hζ.1)
    exact (hopen.measure_pos volume ⟨ξ, hξ, hne⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hFg_ae_zero))
  have hFg_supp : HasCompactSupport (𝓕 g) := hΩ_cpt.of_isClosed_subset (isClosed_tsupport (𝓕 g))
    (closure_minimal (fun ξ hξ ↦ by by_contra hξΩ; exact hξ (hFg_zero_compl ξ hξΩ)) hΩ_cpt.isClosed)
  exact Lp.ext (hg_ae.trans ((ae_eq_zero_of_hasCompactSupport_of_hasCompactSupport_fourier
    hg_int hg_supp hFg_supp).trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-- For compact windows `T, Ω ⊆ ℝ`, `timeFreqLocOp T Ω hT hΩ` is a strict contraction:
`‖timeFreqLocOp T Ω hT hΩ‖ < 1`. -/
theorem norm_timeFreqLocOp_lt_one_of_isCompact {T Ω : Set ℝ} (hT : MeasurableSet T)
    (hΩ : MeasurableSet Ω) (hT_cpt : IsCompact T) (hΩ_cpt : IsCompact Ω) :
    ‖timeFreqLocOp T Ω hT hΩ‖ < 1 := by
  let S := timeFreqLocOp T Ω hT hΩ
  refine lt_of_le_of_ne (norm_timeFreqLocOp_le_one T Ω hT hΩ) fun hnorm1 ↦ ?_
  have hex : ∀ k : ℕ, ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      ‖f‖ = 1 ∧ 1 - ((k + 1 : ℝ))⁻¹ ≤ ‖S f‖ := fun k ↦ by
    by_contra hno; push Not at hno
    have hk_le : ((k + 1 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hle : ‖S‖ ≤ 1 - ((k + 1 : ℝ))⁻¹ :=
      opNorm_le_bound _ (by linarith) fun g ↦ by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
          let c : ℂ := ((‖g‖⁻¹ : ℝ) : ℂ)
          have hcn : ‖c‖ = ‖g‖⁻¹ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le)]
          have hu : ‖c • g‖ = 1 := by rw [norm_smul, hcn, inv_mul_cancel₀ hgn.ne']
          have hlt := hno (c • g) hu
          rw [map_smul, norm_smul, hcn, inv_mul_eq_div, div_lt_iff₀ hgn] at hlt; exact hlt.le
    have hpos : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
    linarith
  choose f hf_norm hf_lb using hex
  have hcomp := isCompactOperator_timeFreqLocOp hT hΩ hT_cpt.measure_lt_top.ne
    hΩ_cpt.measure_lt_top.ne
  obtain ⟨y, ψ, hψ_mono, hy_lim⟩ :=
    hcomp.exists_subseq_tendsto (R := 1) fun k ↦ (hf_norm k).le
  have hSf_lim : Tendsto (fun k ↦ ‖S (f (ψ k))‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ 1 - ((ψ k + 1 : ℝ))⁻¹) (h := fun _ : ℕ ↦ (1 : ℝ))
      ?_ tendsto_const_nhds (fun k ↦ hf_lb (ψ k))
      (fun k ↦ ((le_opNorm S _).trans_eq (by rw [hnorm1, hf_norm, one_mul])))
    have hinv : Tendsto (fun k : ℕ ↦ ((ψ k + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hy_norm : ‖y‖ = 1 := tendsto_nhds_unique hy_lim.norm hSf_lim
  have hdiff_lim : Tendsto (fun k ↦ ‖S (f (ψ k)) - f (ψ k)‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k ↦ ‖S (f (ψ k)) - f (ψ k)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ (0 : ℝ)) (h := fun k : ℕ ↦ 1 - ‖S (f (ψ k))‖ ^ 2)
        tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hSf_lim.pow 2))
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      let g := f (ψ k)
      have h1 : ‖S g‖ ^ 2 ≤ RCLike.re ⟪S g, g⟫_ℂ := by
        have hSg : ‖S g‖ ≤ ‖freqProj Ω hΩ (spatialProj T hT g)‖ :=
          (le_opNorm (spatialProj T hT) _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_spatialProj_le T hT))
        calc ‖S g‖ ^ 2 ≤ ‖freqProj Ω hΩ (spatialProj T hT g)‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hSg 2
          _ = RCLike.re ⟪freqProj Ω hΩ (spatialProj T hT g),
                freqProj Ω hΩ (spatialProj T hT g)⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          _ = RCLike.re ⟪S g, g⟫_ℂ := by
              congr 1
              rw [← adjoint_inner_left, ← adjoint_inner_left, freqProj_adjoint,
                spatialProj_adjoint]
              dsimp only [S]; rw [timeFreqLocOp_apply]; congr 2
              rw [← comp_apply (f := freqProj Ω hΩ), freqProj_idempotent]
      have hpyth := norm_sub_sq (𝕜 := ℂ) (S g) g
      rw [hf_norm (ψ k)] at hpyth; linarith
    have h0 : Tendsto (fun k ↦ Real.sqrt (‖S (f (ψ k)) - f (ψ k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    simpa [Real.sqrt_sq (norm_nonneg _)] using h0
  have hf_lim : Tendsto (fun k ↦ f (ψ k)) atTop (𝓝 y) := by
    have hy_lim' : Tendsto (fun k ↦ S (f (ψ k))) atTop (𝓝 y) := hy_lim
    simpa only [sub_sub_cancel, sub_zero] using
      hy_lim'.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim)
  have hSy : S y = y := tendsto_nhds_unique (S.continuous.continuousAt.tendsto.comp hf_lim) hy_lim
  have hy0 : y = 0 := eq_zero_of_timeFreqLocOp_fixed hT hΩ hT_cpt hΩ_cpt hSy
  rw [hy0, norm_zero] at hy_norm; exact zero_ne_one hy_norm

/-! ### 4. Prolate Spheroidal Eigenvalues and Courant-Fischer Bounds -/

private lemma singularValue_conjStarAlgEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) (n : ℕ) :
    (U.conjStarAlgEquiv T).singularValue n = T.singularValue n := by
  have hU : ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hUs : ‖U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  refine le_antisymm ?_ ?_
  · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    calc (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).singularValue n
        ≤ ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖₊ * T.singularValue n *
            ‖U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le _ T _ n
      _ ≤ 1 * T.singularValue n * 1 := by gcongr
      _ = T.singularValue n := by rw [one_mul, mul_one]
  · have hback : T = U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (U.conjStarAlgEquiv T) ∘L U.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    conv_lhs => rw [hback]
    calc (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((U.conjStarAlgEquiv T).comp
              U.toContinuousLinearEquiv.toContinuousLinearMap)).singularValue n
        ≤ ‖U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖₊ *
            (U.conjStarAlgEquiv T).singularValue n *
            ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le _ (U.conjStarAlgEquiv T) _ n
      _ ≤ 1 * (U.conjStarAlgEquiv T).singularValue n * 1 := by gcongr
      _ = (U.conjStarAlgEquiv T).singularValue n := by rw [one_mul, mul_one]

private lemma preimage_mul_Icc_symm {c a : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ c * x) ⁻¹' Set.Icc (-a) a = Set.Icc (-a / c) (a / c) := by
  ext x; simp only [mem_preimage, mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc, mul_comm x c]

/-- `0`-indexed `n`-th eigenvalue `λ_n(T, Ω)` of `timeFreqLocOp T Ω hT hΩ`, realized via
`ContinuousLinearMap.singularValue`. -/
def timeFreqEigenvalueZero (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (n : ℕ) : ℝ :=
  ((timeFreqLocOp T Ω hT hΩ).singularValue n : ℝ)

theorem timeFreqEigenvalueZero_def (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (n : ℕ) :
    timeFreqEigenvalueZero T Ω hT hΩ n = ((timeFreqLocOp T Ω hT hΩ).singularValue n : ℝ) := by rfl

/-- `1`-indexed `n`-th eigenvalue `λ_{n - 1}(T, Ω)` of `timeFreqLocOp T Ω hT hΩ` (`n ≥ 1`). -/
def timeFreqEigenvalue (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (n : ℕ) : ℝ :=
  timeFreqEigenvalueZero T Ω hT hΩ (n - 1)

theorem timeFreqEigenvalue_def (T Ω : Set ℝ) (hT : MeasurableSet T) (hΩ : MeasurableSet Ω)
    (n : ℕ) :
    timeFreqEigenvalue T Ω hT hΩ n = timeFreqEigenvalueZero T Ω hT hΩ (n - 1) := by rfl

/-- `0`-indexed `n`-th prolate spheroidal eigenvalue `λ_n(c)` for the symmetric square
`[-√c / 2, √c / 2] × [-√c / 2, √c / 2]`. -/
def sincEigenvalueZero (c : ℝ) (n : ℕ) : ℝ :=
  timeFreqEigenvalueZero
    (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
    (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
    measurableSet_Icc measurableSet_Icc n

theorem sincEigenvalueZero_def (c : ℝ) (n : ℕ) :
    sincEigenvalueZero c n = timeFreqEigenvalueZero
      (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
      (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
      measurableSet_Icc measurableSet_Icc n := by rfl

/-- `1`-indexed `n`-th prolate spheroidal eigenvalue `λ_{n - 1}(c)` (`n ≥ 1`). -/
def sincEigenvalue (c : ℝ) (n : ℕ) : ℝ :=
  sincEigenvalueZero c (n - 1)

theorem sincEigenvalue_def (c : ℝ) (n : ℕ) :
    sincEigenvalue c n = sincEigenvalueZero c (n - 1) := by rfl

/-- Translation, modulation, and dilation invariance of prolate spheroidal eigenvalues:
for intervals `I = [a, a + L]` and `J = [b, b + M]` with `0 < L` and `0 < M`, the `n`-th
eigenvalue depends only on the space-bandwidth product `c = L * M`. -/
theorem timeFreqEigenvalue_Icc_eq_sincEigenvalue {a b L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (n : ℕ) :
    timeFreqEigenvalue (Set.Icc a (a + L)) (Set.Icc b (b + M))
        measurableSet_Icc measurableSet_Icc n =
      sincEigenvalue (L * M) n := by
  simp only [timeFreqEigenvalue, sincEigenvalue, timeFreqEigenvalueZero, sincEigenvalueZero]
  congr 1
  let a₀ : ℝ := -(a + L / 2)
  let b₀ : ℝ := -(b + M / 2)
  let r : ℝ := Real.sqrt (L / M)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hL hM)
  have htr_set : (fun x : ℝ ↦ x - a₀) ⁻¹' Set.Icc a (a + L) = Set.Icc (-L / 2) (L / 2) := by
    ext x; simp only [mem_preimage, mem_Icc, a₀]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmod_set : (fun ξ : ℝ ↦ ξ - b₀) ⁻¹' Set.Icc b (b + M) = Set.Icc (-M / 2) (M / 2) := by
    ext ξ; simp only [mem_preimage, mem_Icc, b₀]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hdiv_r : L / 2 / r = Real.sqrt (L * M) / 2 := by
    rw [div_right_comm]; congr 1
    have hprod : r * Real.sqrt (L * M) = L := by
      dsimp only [r]
      rw [← Real.sqrt_mul (div_pos hL hM).le,
        show L / M * (L * M) = L ^ 2 by field_simp [hM.ne'], Real.sqrt_sq hL.le]
    exact (div_eq_iff hr_pos.ne').mpr (by linarith [mul_comm r (Real.sqrt (L * M))])
  have hdiv_rinv : M / 2 / r⁻¹ = Real.sqrt (L * M) / 2 := by
    rw [div_inv_eq_mul, div_mul_eq_mul_div]; congr 1
    dsimp only [r]
    conv_lhs => lhs; rw [← Real.sqrt_sq hM.le]
    rw [← Real.sqrt_mul (by positivity), show M ^ 2 * (L / M) = L * M by field_simp [hM.ne']]
  have hdil_x : (fun x : ℝ ↦ r * x) ⁻¹' Set.Icc (-L / 2) (L / 2) =
      Set.Icc (-Real.sqrt (L * M) / 2) (Real.sqrt (L * M) / 2) := by
    rw [show -L / 2 = -(L / 2) by ring, preimage_mul_Icc_symm hr_pos, neg_div, hdiv_r,
      neg_div]
  have hdil_ξ : (fun ξ : ℝ ↦ r⁻¹ * ξ) ⁻¹' Set.Icc (-M / 2) (M / 2) =
      Set.Icc (-Real.sqrt (L * M) / 2) (Real.sqrt (L * M) / 2) := by
    rw [show -M / 2 = -(M / 2) by ring, preimage_mul_Icc_symm (inv_pos.mpr hr_pos), neg_div,
      hdiv_rinv, neg_div]
  have h1 := singularValue_conjStarAlgEquiv (Gabor.translateLp a₀)
    (timeFreqLocOp (Set.Icc a (a + L)) (Set.Icc b (b + M)) measurableSet_Icc measurableSet_Icc)
    (n - 1)
  have h2 := singularValue_conjStarAlgEquiv (Gabor.modulateLp b₀)
    (timeFreqLocOp (Set.Icc (-L / 2) (L / 2)) (Set.Icc b (b + M))
      measurableSet_Icc measurableSet_Icc) (n - 1)
  have h3 := singularValue_conjStarAlgEquiv (Lp.dilateLinearIsometryEquiv ℝ ℂ r hr_pos.ne')
    (timeFreqLocOp (Set.Icc (-L / 2) (L / 2)) (Set.Icc (-M / 2) (M / 2))
      measurableSet_Icc measurableSet_Icc) (n - 1)
  rw [timeFreqLocOp_conj_translateLp] at h1; simp only [htr_set] at h1
  rw [timeFreqLocOp_conj_modulateLp] at h2; simp only [hmod_set] at h2
  rw [timeFreqLocOp_conj_dilate hr_pos.ne'] at h3; simp only [hdil_x, hdil_ξ] at h3
  exact h1.symm.trans (h2.symm.trans h3.symm)

/-- Monotonicity of `1`-indexed prolate spheroidal eigenvalues:
`sincEigenvalue c n ≤ sincEigenvalue c m` for `1 ≤ m ≤ n`. -/
theorem sincEigenvalue_antitone (c : ℝ) {m n : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n) :
    sincEigenvalue c n ≤ sincEigenvalue c m :=
  NNReal.coe_le_coe.mpr
    ((timeFreqLocOp _ _ measurableSet_Icc measurableSet_Icc).antitone_singularValue
      (Nat.sub_le_sub_right hmn 1))

/-- Nonnegativity of prolate spheroidal eigenvalues: `0 ≤ sincEigenvalue c n`. -/
theorem sincEigenvalue_nonneg (c : ℝ) (n : ℕ) : 0 ≤ sincEigenvalue c n :=
  NNReal.coe_nonneg _

/-- Upper bound `sincEigenvalue c n ≤ 1` for all `c : ℝ` and `n : ℕ`. -/
theorem sincEigenvalue_le_one (c : ℝ) (n : ℕ) : sincEigenvalue c n ≤ 1 :=
  (NNReal.coe_le_coe.mpr
    ((timeFreqLocOp _ _ measurableSet_Icc measurableSet_Icc).singularValue_le_nnnorm
      (n - 1))).trans (norm_timeFreqLocOp_le_one _ _ measurableSet_Icc measurableSet_Icc)

/-- Strict upper bound `sincEigenvalue c n < 1` for all `0 < c` and `1 ≤ n`. -/
theorem sincEigenvalue_lt_one {c : ℝ} (_hc : 0 < c) {n : ℕ} (_hn : 1 ≤ n) :
    sincEigenvalue c n < 1 :=
  (NNReal.coe_le_coe.mpr
    ((timeFreqLocOp _ _ measurableSet_Icc measurableSet_Icc).singularValue_le_nnnorm
      (n - 1))).trans_lt
    (norm_timeFreqLocOp_lt_one_of_isCompact measurableSet_Icc measurableSet_Icc
      isCompact_Icc isCompact_Icc)

/-- Courant-Fischer min-max lower bound (`0`-indexed): if `v : Fin (n + 1) → L²(ℝ, ℂ)` is
`ℂ`-linearly independent and `r * ‖x‖ ≤ ‖S_{c} x‖` on `span ℂ (range v)`, then
`r ≤ sincEigenvalueZero c n`. -/
theorem le_sincEigenvalueZero_of_linearIndependent (c : ℝ) (n : ℕ)
    {v : Fin (n + 1) → Lp ℂ 2 (volume : Measure ℝ)} (hv : LinearIndependent ℂ v) {r : ℝ}
    (hr : ∀ x ∈ Submodule.span ℂ (Set.range v),
      r * ‖x‖ ≤ ‖timeFreqLocOp
        (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
        (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
        measurableSet_Icc measurableSet_Icc x‖) :
    r ≤ sincEigenvalueZero c n :=
  (timeFreqLocOp _ _ measurableSet_Icc measurableSet_Icc).le_singularValue_of_linearIndependent
    hv hr

/-- Courant-Fischer min-max lower bound (`1`-indexed): if `1 ≤ n`, `v : Fin n → L²(ℝ, ℂ)` is
`ℂ`-linearly independent, and `r * ‖x‖ ≤ ‖S_{c} x‖` on `span ℂ (range v)`, then
`r ≤ sincEigenvalue c n`. -/
theorem le_sincEigenvalue_of_linearIndependent (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Lp ℂ 2 (volume : Measure ℝ)} (hv : LinearIndependent ℂ v) {r : ℝ}
    (hr : ∀ x ∈ Submodule.span ℂ (Set.range v),
      r * ‖x‖ ≤ ‖timeFreqLocOp
        (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
        (Set.Icc (-Real.sqrt c / 2) (Real.sqrt c / 2))
        measurableSet_Icc measurableSet_Icc x‖) :
    r ≤ sincEigenvalue c n := by
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  have hrange : Set.range (v ∘ e) = Set.range v := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  rw [← hrange] at hr
  exact le_sincEigenvalueZero_of_linearIndependent c (n - 1) (hv.comp e e.injective) hr

end PaperLib.TimeFrequencyLocalization
