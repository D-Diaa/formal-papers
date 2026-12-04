module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Direct Fourier Dispersive Operator and Gaussian $TT^*$ Frostman Kernel Estimate

This module establishes the direct Fourier-integral dispersive propagator for frequency-integrable
data, its joint continuity and agreement with the Gaussian-regularized canonical dispersive
solution, frequency-side weighted Sobolev norm and phase-twist identities, and the Gaussian $TT^*$
mean-square estimate on finite $\alpha$-Frostman measures under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.fourierDispersiveOp`, `fourierDispersiveOp_def`,
  `fourierDispersiveOp_apply`, `continuous_fourierDispersiveOp`,
  `hasRadialDispersiveCanonicalSol_of_integrable`.
* `PaperLib.DispersiveDivergence.weightMeasure_ae_eq_iff`, `sobolev_aestronglyMeasurable`,
  `sobolev_integrable_weighted_sq`, `norm_sobolev_sq`, `exists_phaseTwist`.
* `PaperLib.DispersiveDivergence.frostmanLogConst`, `frostmanLogConst_def`,
  `frostmanLogConst_pos`, `gaussian_mult_integrable`, `continuous_and_bound_fourierMult`,
  `gaussian_ttstar_estimate`.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, DOI `10.1515/9781400883929`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2010), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* R. Lucà and K. M. Rogers, *Coherence on Fractals Versus Pointwise Convergence for the
  Schrödinger Equation*, Comm. Math. Phys. **351** (2016), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators

namespace PaperLib.DispersiveDivergence

/-! ### Section 1: Direct Fourier-Integral Dispersive Operator -/

/-- Direct Fourier-integral dispersive propagator
$(2\pi)^{-n} \int_{\mathbb{R}^n} e^{i(\langle x, \xi \rangle + t \psi(\|\xi\|))} f(\xi)\, d\xi$
for frequency-side functions `f : EuclideanSpace ℝ (Fin n) → ℂ`. -/
@[expose] def fourierDispersiveOp {n : ℕ} (ψ : ℝ → ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ •
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ

/-- Unfolding identity for `fourierDispersiveOp`. -/
theorem fourierDispersiveOp_def {n : ℕ} (ψ : ℝ → ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    fourierDispersiveOp ψ t f = fun x ↦
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ := rfl

/-- Pointwise evaluation formula for `fourierDispersiveOp`. -/
@[grind =]
theorem fourierDispersiveOp_apply {n : ℕ} (ψ : ℝ → ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    fourierDispersiveOp ψ t f x =
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ := rfl

private lemma measurable_oscPhase {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) :=
  Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
    Complex.continuous_ofReal.measurable.comp <|
      (continuous_const.inner continuous_id).measurable.add
        (measurable_const.mul (hψ.comp continuous_norm.measurable))

private lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Joint continuity of `(t, x) ↦ fourierDispersiveOp ψ t f x` whenever $\psi$ is measurable and
$f \in L^1(\mathbb{R}^n; \mathbb{C})$. -/
theorem continuous_fourierDispersiveOp {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fourierDispersiveOp ψ p.1 f p.2) := by
  simp_rw [fourierDispersiveOp_apply]
  refine Continuous.const_smul (M := ℝ) ?_ _
  refine continuous_of_dominated (bound := fun ξ ↦ ‖f ξ‖)
    (fun p ↦ (measurable_oscPhase hψ p.1 p.2).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun ξ ↦ by rw [norm_mul, norm_exp_I_real, one_mul])
    hf.norm (ae_of_all _ fun ξ ↦ ?_)
  have hph : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪p.2, ξ⟫_ℝ + p.1 * ψ ‖ξ‖ :=
    (continuous_snd.inner continuous_const).add (continuous_fst.mul continuous_const)
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hph))).mul continuous_const

/-- For frequency-integrable `f : PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`,
the Gaussian-regularized propagator
`PaperLib.DispersiveDivergence.smoothRadialDispersiveOp ψ (N + 1) t f x` converges to
`fourierDispersiveOp ψ t f x` for every `(t, x)`. -/
theorem hasRadialDispersiveCanonicalSol_of_integrable {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (f : DispersiveSobolevSpace n s)
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasRadialDispersiveCanonicalSol ψ f t x (fourierDispersiveOp ψ t f x) := by
  rw [hasRadialDispersiveCanonicalSol_iff, fourierDispersiveOp_apply]
  simp_rw [smoothRadialDispersiveOp_apply]
  refine tendsto_const_nhds.smul <| tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖f ξ‖)
    (fun N ↦ ?_) hf.norm (fun N ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
  · have hcut : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (dispersiveGaussianCutoff (N + 1) ξ : ℂ) := by
      simp_rw [dispersiveGaussianCutoff_apply]
      exact Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (((continuous_norm.pow 2).div_const _).neg.measurable))
    exact (hcut.mul (measurable_oscPhase hψ t x)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, dispersiveGaussianCutoff_apply,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_I_real, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · have h0 : Tendsto (fun N : ℕ ↦ -(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) :=
      (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (‖ξ‖ ^ 2)).neg.congr fun N ↦ by
        push_cast; rw [one_div, inv_pow, div_eq_mul_inv]).trans (by simp)
    have h1 : Tendsto (fun N : ℕ ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ))
        atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp <| by
        simpa only [Function.comp_def, dispersiveGaussianCutoff_apply, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp h0
    simpa only [Complex.ofReal_one, one_mul] using
      (h1.mul_const (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)))).mul_const (f ξ)

/-! ### Section 2: Gaussian Fourier Integral, Frostman Decay, and $TT^*$ Estimate -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma sobolevDensity_pos (n : ℕ) (s : ℝ) (ξ : Euc n) :
    0 < (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n :=
  div_pos (Real.rpow_pos_of_pos (by positivity) s) (pow_pos two_pi_pos n)

private lemma measurable_sobolevDensity (n : ℕ) (s : ℝ) :
    Measurable fun ξ : Euc n ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n) :=
  ((((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)).measurable).div_const _).ennreal_ofReal

/-- Almost-everywhere equality with respect to the weighted Sobolev measure
`PaperLib.DispersiveDivergence.dispersiveSobolevWeightMeasure n s` is equivalent to Lebesgue
a.e. equality. -/
theorem weightMeasure_ae_eq_iff {n : ℕ} {s : ℝ} {α : Type*}
    {f g : EuclideanSpace ℝ (Fin n) → α} :
    f =ᵐ[dispersiveSobolevWeightMeasure n s] g ↔ f =ᵐ[volume] g := by
  simp only [Filter.EventuallyEq, dispersiveSobolevWeightMeasure_def,
    ae_withDensity_iff (measurable_sobolevDensity n s)]
  exact ⟨fun h ↦ h.mono fun ξ hξ ↦ hξ (ENNReal.ofReal_pos.mpr (sobolevDensity_pos n s ξ)).ne',
    fun h ↦ h.mono fun _ hξ _ ↦ hξ⟩

/-- Every element of `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s` is Lebesgue
a.e. strongly measurable. -/
theorem sobolev_aestronglyMeasurable {n : ℕ} {s : ℝ} (f : DispersiveSobolevSpace n s) :
    AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume := by
  obtain ⟨g, hg, hfg⟩ := Lp.aestronglyMeasurable f; exact ⟨g, hg, weightMeasure_ae_eq_iff.mp hfg⟩

/-- Every element of `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s` has integrable
weighted frequency squared norm against Lebesgue measure. -/
theorem sobolev_integrable_weighted_sq {n : ℕ} {s : ℝ}
    (f : DispersiveSobolevSpace n s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume := by
  let g : Euc n → ℂ := f
  have hsq : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) (dispersiveSobolevWeightMeasure n s) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
    (measurable_sobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
  exact hsq.congr (ae_of_all _ fun ξ ↦ by
    dsimp only [g]; rw [ENNReal.toReal_ofReal (sobolevDensity_pos n s ξ).le, mul_comm])

/-- Exact integral representation of the squared norm in
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
theorem norm_sobolev_sq {n : ℕ} {s : ℝ} (f : DispersiveSobolevSpace n s) :
    ‖f‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2 := by
  have hl2 : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂(dispersiveSobolevWeightMeasure n s) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))
  rw [hl2]
  let g : Euc n → ℂ := f
  change ∫ x, ‖g x‖ ^ 2 ∂(dispersiveSobolevWeightMeasure n s) =
    ∫ ξ : Euc n, (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2
  rw [dispersiveSobolevWeightMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_sobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (sobolevDensity_pos n s ξ).le])

/-- Isometry of radial phase twisting $\xi \mapsto e^{i t \psi(\|\xi\|)} f(\xi)$ in
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
theorem exists_phaseTwist {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t : ℝ) (f : DispersiveSobolevSpace n s) :
    ∃ g : DispersiveSobolevSpace n s, ‖g‖ = ‖f‖ ∧
      (g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun ξ ↦ Complex.exp (Complex.I * ((t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ := by
  let h : Euc n → ℂ := fun ξ ↦ Complex.exp (Complex.I * ((t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ
  have hph : Measurable fun ξ : Euc n ↦ Complex.exp (Complex.I * ((t * ψ ‖ξ‖ : ℝ) : ℂ)) :=
    Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (hψ.comp continuous_norm.measurable))
  have hnorm_eq : ∀ ξ, ‖h ξ‖ = ‖f ξ‖ := fun ξ ↦ by
    dsimp [h]; rw [norm_mul, norm_exp_I_real, one_mul]
  have hmem : MemLp h 2 (dispersiveSobolevWeightMeasure n s) :=
    (Lp.memLp f).norm.mono' (hph.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun ξ ↦ (hnorm_eq ξ).le)
  refine ⟨hmem.toLp h, ?_, weightMeasure_ae_eq_iff.mp hmem.coeFn_toLp⟩
  have hsq : ‖hmem.toLp h‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sobolev_sq, norm_sobolev_sq]; refine integral_congr_ae ?_
    filter_upwards [weightMeasure_ae_eq_iff.mp hmem.coeFn_toLp] with ξ hξ; rw [hξ, hnorm_eq ξ]
  nlinarith [norm_nonneg (hmem.toLp h), norm_nonneg f]

private lemma integral_gauss_exp_I_real {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ x : ℝ, (Real.exp (-a * x ^ 2) : ℂ) * Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-(u ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  rw [show (∫ x : ℝ, (Real.exp (-a * x ^ 2) : ℂ) * Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))) =
        ∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * x) * Complex.exp (-(a : ℂ) * x ^ 2) from
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [mul_comm, Complex.ofReal_exp]; congr 2 <;> push_cast <;> ring),
    fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (u : ℂ),
    show ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le), Real.sqrt_eq_rpow],
    show Complex.exp (-(u : ℂ) ^ 2 / (4 * (a : ℂ))) = (Real.exp (-(u ^ 2 / (4 * a))) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring, Complex.ofReal_mul]

private lemma integral_gauss_exp_I_euc {n : ℕ} {a : ℝ} (ha : 0 < a) (z : Euc n) :
    (∫ ξ : Euc n, (Real.exp (-a * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ))) =
      (((Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.integral_comp' (g := fun ξ : Euc n ↦
    (Real.exp (-a * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (Complex.I * (⟪z, ξ⟫_ℝ : ℂ)))]
  let fi : Fin n → ℝ → ℂ := fun i t ↦
    (Real.exp (-a * t ^ 2) : ℂ) * Complex.exp (Complex.I * ((z.ofLp i * t : ℝ) : ℂ))
  rw [show (fun x : Fin n → ℝ ↦
        (Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2) : ℂ) *
        Complex.exp (Complex.I * (⟪z, MeasurableEquiv.toLp 2 (Fin n → ℝ) x⟫_ℝ : ℂ))) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, fi i (x i) by
    funext x
    rw [show ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 by
        simp [EuclideanSpace.norm_sq_eq],
      show ⟪z, MeasurableEquiv.toLp 2 (Fin n → ℝ) x⟫_ℝ = ∑ i : Fin n, z.ofLp i * x i by
        simp [PiLp.inner_apply, mul_comm],
      Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum, ← Finset.prod_mul_distrib]]
  change (∫ x : Fin n → ℝ, ∏ i : Fin n, fi i (x i) ∂(Measure.pi fun _ : Fin n ↦ volume)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod fi]
  simp_rw [fi, integral_gauss_exp_I_real ha]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 1
  rw [show Real.sqrt (Real.pi / a) ^ n = (Real.pi / a) ^ ((n : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg Real.pi_pos.le ha.le)]
      congr 1; ring,
    show (∑ i : Fin n, -((z.ofLp i) ^ 2 / (4 * a))) = -(‖z‖ ^ 2 / (4 * a)) by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]]

private lemma integrable_gauss_euc {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Euc n ↦ Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  change Integrable (fun x : Fin n → ℝ ↦
    Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2)) volume
  rw [show (fun x : Fin n → ℝ ↦ Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (x i) ^ 2) by
    funext x; rw [show ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq], Finset.mul_sum, Real.exp_sum]]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha

/-- Explicit positive constant appearing in the layercake Gaussian integral bound against an
$\alpha$-Frostman measure. -/
def frostmanLogConst (α : ℝ) : ℝ :=
  1 + 2 * (2 : ℝ) ^ ⌈α / 2⌉₊ * (⌈α / 2⌉₊.factorial : ℝ)

/-- Unfolding identity for `frostmanLogConst`. -/
theorem frostmanLogConst_def (α : ℝ) :
    frostmanLogConst α = 1 + 2 * (2 : ℝ) ^ ⌈α / 2⌉₊ * (⌈α / 2⌉₊.factorial : ℝ) := by rfl

/-- Positivity of `frostmanLogConst α` for every real exponent `α`. -/
theorem frostmanLogConst_pos (α : ℝ) : 0 < frostmanLogConst α := by
  rw [frostmanLogConst_def]; positivity

private lemma frostman_gaussian_integral_le {n : ℕ} {α a : ℝ} (hα0 : 0 ≤ α) (ha : 0 < a)
    {μ : Measure (Euc n)} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤) (x : Euc n) :
    (∫ y : Euc n, Real.exp (-(‖x - y‖ ^ 2 / (4 * a))) ∂μ) ≤
      C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α := by
  let f : Euc n → ℝ := fun y ↦ Real.exp (-(‖x - y‖ ^ 2 / (4 * a)))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).div_const _).neg
  have hf_le1 : ∀ y, f y ≤ 1 := fun _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf_le1 y)
  have hlayer : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = ∫⁻ u in Ioo (0 : ℝ) 1, μ {y | u < f y} := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hf_cont.aemeasurable, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu.1, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      by_cases hu0 : 0 < u
      · have hu1 : 1 ≤ u := by simp only [mem_Ioo, not_and, not_lt] at hu; exact hu hu0
        rw [Set.indicator_of_mem hu0, show {y | u < f y} = ∅ by
          ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hf_le1 y).trans hu1, measure_empty]
      · rw [Set.indicator_of_notMem hu0]
  set k : ℕ := ⌈α / 2⌉₊; set B : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  have hbound_u : ∀ u ∈ Ioo (0 : ℝ) 1, μ {y | u < f y} ≤
      C_F * ENNReal.ofReal ((4 * a) ^ (α / 2)) *
        ENNReal.ofReal (1 + B * u ^ (-(1 / 2 : ℝ))) := fun u ⟨hu0, hu1⟩ ↦ by
    set v : ℝ := -Real.log u; have hv_pos : 0 < v := neg_pos.mpr (Real.log_neg hu0 hu1)
    have hsub : {y | u < f y} ⊆ Metric.closedEBall x (ENNReal.ofReal (Real.sqrt (4 * a * v))) := by
      intro y hy
      have hlog : Real.log u < -(‖x - y‖ ^ 2 / (4 * a)) := by
        have := Real.log_lt_log hu0 hy; rwa [Real.log_exp] at this
      rw [Metric.mem_closedEBall, edist_dist, dist_comm, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le
        (((div_lt_iff₀ (by positivity : 0 < 4 * a)).mp
          (lt_neg.mp hlog)).le.trans_eq (mul_comm _ _)))
    have hball := (measure_mono hsub).trans (hμ.measure_closedEBall_le x le_top)
    have hrpow : ENNReal.ofReal (Real.sqrt (4 * a * v)) ^ α =
        ENNReal.ofReal ((4 * a) ^ (α / 2)) * ENNReal.ofReal (v ^ (α / 2)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hα0,
        ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * α = α / 2 by ring, Real.mul_rpow (by positivity) hv_pos.le]
    have hv_le : v ^ (α / 2) ≤ 1 + B * u ^ (-(1 / 2 : ℝ)) := by
      have hv1 : v ^ (α / 2) ≤ 1 + v ^ k := by
        rcases le_or_gt v 1 with h1 | h1
        · linarith [Real.rpow_le_one hv_pos.le h1 (by positivity : 0 ≤ α / 2),
            pow_nonneg hv_pos.le k]
        · have := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil (α / 2))
          rw [Real.rpow_natCast] at this; linarith
      have hfac := Real.pow_div_factorial_le_exp (x := v / 2) (by positivity) k
      rw [div_pow, div_div, show Real.exp (v / 2) = u ^ (-(1 / 2 : ℝ)) by
        rw [Real.rpow_def_of_pos hu0]; congr 1; simp [v]; ring] at hfac
      have hBpos : 0 < B := by positivity
      have hvk : v ^ k ≤ B * u ^ (-(1 / 2 : ℝ)) :=
        (by field_simp [hBpos.ne'] : v ^ k = B * (v ^ k / B)).trans_le
          (mul_le_mul_of_nonneg_left hfac hBpos.le)
      linarith
    rw [hrpow, ← mul_assoc] at hball; exact hball.trans (by gcongr)
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hval_u : (∫ u in Ioo (0 : ℝ) 1, (1 + B * u ^ (-(1 / 2 : ℝ)))) = frostmanLogConst α := by
    rw [integral_add (integrableOn_const (by simp)) (hint_rpow.const_mul B), integral_const,
      smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num)), frostmanLogConst_def]
    simp only [B, k]; norm_num; ring
  have hlint_le : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤
      C_F * ENNReal.ofReal ((4 * a) ^ (α / 2)) * ENNReal.ofReal (frostmanLogConst α) := by
    rw [hlayer]
    refine (setLIntegral_mono' measurableSet_Ioo hbound_u).trans_eq ?_
    have hmeas_u : Measurable fun u : ℝ ↦ ENNReal.ofReal (1 + B * u ^ (-(1 / 2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp <|
        measurable_const.add (measurable_const.mul (measurable_id.pow_const _))
    have hint_u : IntegrableOn (fun u : ℝ ↦ 1 + B * u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (by simp)).add (hint_rpow.const_mul B)
    have hnn_u : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ 1 + B * u ^ (-(1 / 2 : ℝ)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        add_nonneg zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _))
    rw [lintegral_const_mul _ hmeas_u, ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, hval_u]
  have hcf_nn : 0 ≤ C_F.toReal := ENNReal.toReal_nonneg
  have hfl_pos : 0 < frostmanLogConst α := frostmanLogConst_pos α
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α),
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact hlint_le.trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hcf_nn,
      ENNReal.ofReal_toReal hμ.const_ne_top])

/-- Any measurable multiplier `m` satisfying the Gaussian-weighted Sobolev domination bound
`m(ξ)^2 (1 + ‖ξ‖^2)^{-s} ≤ A exp(-a ‖ξ‖^2)` produces an $L^1$ product `|m ξ| * ‖g ξ‖` for every
`g : PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
theorem gaussian_mult_integrable {n : ℕ} {s a A : ℝ} (ha : 0 < a)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm_meas : Measurable m)
    (hm_bound : ∀ ξ, (m ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ A * Real.exp (-a * ‖ξ‖ ^ 2))
    (g : DispersiveSobolevSpace n s) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |m ξ| * ‖g ξ‖) volume := by
  have hdom : Integrable (fun ξ : Euc n ↦ (1 / 2 : ℝ) * (A * Real.exp (-a * ‖ξ‖ ^ 2) +
        (2 * Real.pi) ^ n * ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2))) volume :=
    (((integrable_gauss_euc ha).const_mul A).add
      ((sobolev_integrable_weighted_sq g).const_mul ((2 * Real.pi) ^ n))).const_mul _
  refine hdom.mono' ((continuous_abs.measurable.comp hm_meas).aestronglyMeasurable.mul
    (sobolev_aestronglyMeasurable g).norm) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  set p : ℝ := |m ξ| * (1 + ‖ξ‖ ^ 2) ^ (-s / 2); set q : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖g ξ‖
  have hpq : |m ξ| * ‖g ξ‖ = p * q := by
    dsimp [p, q]; rw [mul_assoc, ← mul_assoc ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)), ← Real.rpow_add h1,
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hp2 : p ^ 2 = (m ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
    dsimp [p]; rw [mul_pow, sq_abs, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)),
      ← Real.rpow_mul h1.le]; congr 2; ring
  have hq2 : q ^ 2 = (2 * Real.pi) ^ n * ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2) := by
    dsimp [q]; rw [mul_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (s / 2)),
      ← Real.rpow_mul h1.le, show s / 2 * 2 = s by ring]
    field_simp [(pow_pos two_pi_pos n).ne']
  rw [hpq]; linarith [sq_nonneg (p - q), hm_bound ξ, hp2, hq2]

private lemma continuous_exp_inner (n : ℕ) :
    Continuous fun p : Euc n × Euc n ↦ Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) :=
  Complex.continuous_exp.comp <| continuous_const.mul <|
    Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)

/-- Continuity and uniform pointwise bound for a frequency multiplier integral with an $L^1$
envelope `|m ξ| * ‖g ξ‖`. -/
theorem continuous_and_bound_fourierMult {n : ℕ} {s : ℝ}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm_meas : Measurable m)
    (g : DispersiveSobolevSpace n s)
    (hmg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |m ξ| * ‖g ξ‖) volume) :
    let Tg : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ ((2 * Real.pi) ^ n : ℝ)⁻¹ •
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (m ξ : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
    Continuous Tg ∧ ∀ x, ‖Tg x‖ ≤ ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, |m ξ| * ‖g ξ‖ := by
  intro Tg; refine ⟨Continuous.const_smul (M := ℝ) ?_ _, fun x ↦ ?_⟩
  · refine continuous_of_dominated (bound := fun ξ ↦ |m ξ| * ‖g ξ‖)
      (fun x ↦ ((Complex.continuous_ofReal.measurable.comp hm_meas).mul
        ((continuous_exp_inner n).comp
          (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable.mul
        (sobolev_aestronglyMeasurable g))
      (fun x ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one])
      hmg_int (ae_of_all _ fun ξ ↦ (continuous_const.mul ((continuous_exp_inner n).comp
        (continuous_id.prodMk continuous_const))).mul continuous_const)
  · dsimp only [Tg]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq <|
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_I_real, mul_one]))) (by positivity)

private lemma gaussian_fourier_sq_frostman_le {n : ℕ} {α a M : ℝ} (hα0 : 0 ≤ α) (ha : 0 < a)
    (hM : 0 ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh_cont : Continuous h) (hh_bd : ∀ x, ‖h x‖ ≤ M) :
    let F : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
      ∫ x, star (h x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ∂μ
    Continuous F ∧ (∀ ξ, ‖F ξ‖ ≤ M * μ.real univ) ∧
      Integrable (fun ξ ↦ Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) volume ∧
      (∫ ξ, Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) ≤
        (Real.pi / a) ^ ((n : ℝ) / 2) * (C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α) *
          (∫ x, ‖h x‖ ^ 2 ∂μ) := by
  intro F
  have hh_sq_int : Integrable (fun x ↦ ‖h x‖ ^ 2) μ :=
    (integrable_const (M ^ 2)).mono' (hh_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦
      by rw [Real.norm_of_nonneg (sq_nonneg _)]
         exact pow_le_pow_left₀ (norm_nonneg _) (hh_bd x) 2)
  have hF_cont : Continuous F := continuous_of_dominated (bound := fun _ ↦ M)
    (fun ξ ↦ (hh_cont.star.mul <| (continuous_exp_inner n).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, norm_star, norm_exp_I_real, mul_one]; exact hh_bd x)
    (integrable_const M) (ae_of_all _ fun x ↦ continuous_const.mul <|
      (continuous_exp_inner n).comp (continuous_const.prodMk continuous_id))
  have hF_bd : ∀ ξ, ‖F ξ‖ ≤ M * μ.real univ := fun ξ ↦ by
    have hnorm : ∀ x, ‖star (h x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ≤ M := fun x ↦ by
      rw [norm_mul, norm_star, norm_exp_I_real, mul_one]; exact hh_bd x
    have hi : Integrable (fun x ↦ ‖star (h x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖) μ :=
      (integrable_const M).mono' ((hh_cont.star.mul <| (continuous_exp_inner n).comp
        (continuous_id.prodMk continuous_const)).norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm x)
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hi (integrable_const M)
      hnorm).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
  have hF2_int : Integrable (fun ξ ↦ Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) volume :=
    ((integrable_gauss_euc ha).const_mul ((M * μ.real univ) ^ 2)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (hF_cont.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hF_bd ξ) 2) (Real.exp_pos _).le)
  refine ⟨hF_cont, hF_bd, hF2_int, ?_⟩
  let K : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ := fun ξ xy ↦
    (Real.exp (-a * ‖ξ‖ ^ 2) : ℂ) *
      (star (h xy.1) * h xy.2 * Complex.exp (Complex.I * (⟪xy.1 - xy.2, ξ⟫_ℝ : ℂ)))
  have hK_int : Integrable (Function.uncurry K) (volume.prod (μ.prod μ)) :=
    ((integrable_gauss_euc ha).mul_prod (integrable_const (M ^ 2))).mono'
      ((Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
        continuous_const.mul (continuous_fst.norm.pow 2)).mul
      (((hh_cont.star.comp (continuous_fst.comp continuous_snd)).mul
        (hh_cont.comp (continuous_snd.comp continuous_snd))).mul
        ((continuous_exp_inner n).comp (((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd)).prodMk continuous_fst)))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp [Function.uncurry, K]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_conj, norm_exp_I_real, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [pow_two M]; exact mul_le_mul (hh_bd p.2.1) (hh_bd p.2.2) (norm_nonneg _) hM)
  have hF_sq : ∀ ξ, ((Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ xy, K ξ xy ∂(μ.prod μ) := fun ξ ↦ by
    have hstarF : star (F ξ) = ∫ y, h y * Complex.exp (-(Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) ∂μ := by
      dsimp [F]; rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [map_mul, ← Complex.star_def, star_star, Complex.star_def,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul])
    have hFmul : ((‖F ξ‖ ^ 2 : ℝ) : ℂ) = ∫ xy,
        star (h xy.1) * h xy.2 * Complex.exp (Complex.I * (⟪xy.1 - xy.2, ξ⟫_ℝ : ℂ))
        ∂(μ.prod μ) := by
      rw [show ((‖F ξ‖ ^ 2 : ℝ) : ℂ) = F ξ * star (F ξ) by
        rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq], hstarF, ← integral_prod_mul]
      exact integral_congr_ae (ae_of_all _ fun xy ↦ by
        dsimp only; rw [inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
          div_eq_mul_inv, ← Complex.exp_neg]; ring)
    rw [Complex.ofReal_mul, hFmul, ← integral_const_mul]
  have hre_lhs : (∫ ξ, Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) =
      (∫ xy, (∫ ξ, K ξ xy) ∂(μ.prod μ)).re := by
    have h1 : ((∫ ξ, Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ, ∫ xy, K ξ xy ∂(μ.prod μ) := by
      rw [← Complex.ofRealCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hF2_int]
      exact integral_congr_ae (ae_of_all _ hF_sq)
    rw [integral_integral_swap hK_int] at h1; exact congrArg Complex.re h1
  have hinner_ξ : ∀ xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∫ ξ, K ξ xy) = star (h xy.1) * h xy.2 * (((Real.pi / a) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖xy.1 - xy.2‖ ^ 2 / (4 * a))) : ℝ) : ℂ) := fun xy ↦ by
    rw [show (fun ξ ↦ K ξ xy) = fun ξ ↦ (star (h xy.1) * h xy.2) *
        ((Real.exp (-a * ‖ξ‖ ^ 2) : ℂ) * Complex.exp (Complex.I * (⟪xy.1 - xy.2, ξ⟫_ℝ : ℂ)))
        by funext ξ; dsimp [K]; ring, integral_const_mul, integral_gauss_exp_I_euc ha]
  rw [hre_lhs]; simp_rw [hinner_ξ]
  have hre_le : (∫ xy, star (h xy.1) * h xy.2 * (((Real.pi / a) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖xy.1 - xy.2‖ ^ 2 / (4 * a))) : ℝ) : ℂ) ∂(μ.prod μ)).re ≤
      (Real.pi / a) ^ ((n : ℝ) / 2) * ∫ xy,
        ‖h xy.1‖ * ‖h xy.2‖ * Real.exp (-(‖xy.1 - xy.2‖ ^ 2 / (4 * a))) ∂(μ.prod μ) := by
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun xy ↦ by
      dsimp only; rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le ha.le) _)
          (Real.exp_pos _).le)]; ring)
  have hcont_xy : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))) :=
    Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _).neg
  have hexp_le1 : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))) ≤ 1 := fun _ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hschur_int : ∀ f' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous f' → (∀ p, |f' p| ≤ M ^ 2) → Integrable f' (μ.prod μ) := fun f' hc hb ↦
    (integrable_const (M ^ 2)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hb p)
  have ht1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖h p.1‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a)))) (μ.prod μ) :=
    hschur_int _ (((hh_cont.norm.pow 2).comp continuous_fst).mul hcont_xy) fun p ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hexp_le1 p)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hh_bd p.1) 2)
  have ht2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖h p.2‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a)))) (μ.prod μ) :=
    hschur_int _ (((hh_cont.norm.pow 2).comp continuous_snd).mul hcont_xy) fun p ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hexp_le1 p)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hh_bd p.2) 2)
  have hle_schur : (∫ p, ‖h p.1‖ * ‖h p.2‖ *
        Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))) ∂(μ.prod μ)) ≤
      ∫ x, ‖h x‖ ^ 2 * (∫ y, Real.exp (-(‖x - y‖ ^ 2 / (4 * a))) ∂μ) ∂μ := by
    have hsymm : (∫ p, ‖h p.2‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))) ∂(μ.prod μ)) =
        ∫ p, ‖h p.1‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))) ∂(μ.prod μ) := by
      rw [integral_prod _ ht2, integral_prod_symm _ ht1]
      exact integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [norm_sub_rev]))
    have hhalf : (∫ p, ((1 / 2 : ℝ) * (‖h p.1‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a)))) +
         (1 / 2 : ℝ) * (‖h p.2‖ ^ 2 * Real.exp (-(‖p.1 - p.2‖ ^ 2 / (4 * a))))) ∂(μ.prod μ)) =
        ∫ x, ‖h x‖ ^ 2 * (∫ y, Real.exp (-(‖x - y‖ ^ 2 / (4 * a))) ∂μ) ∂μ := by
      rw [integral_add (ht1.const_mul (1 / 2)) (ht2.const_mul (1 / 2)), integral_const_mul,
        integral_const_mul, hsymm, ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        one_mul, integral_prod _ ht1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [integral_const_mul])
    rw [← hhalf]
    refine integral_mono (hschur_int _ (((hh_cont.norm.comp continuous_fst).mul
        (hh_cont.norm.comp continuous_snd)).mul hcont_xy) fun p ↦ by
        rw [abs_of_nonneg (by positivity)]
        refine (mul_le_of_le_one_right (by positivity) (hexp_le1 p)).trans ?_
        rw [pow_two M]; exact mul_le_mul (hh_bd p.1) (hh_bd p.2) (norm_nonneg _) hM)
      ((ht1.const_mul (1 / 2)).add (ht2.const_mul (1 / 2)))
      fun p ↦ by nlinarith [sq_nonneg (‖h p.1‖ - ‖h p.2‖),
        Real.exp_pos (-(‖p.1 - p.2‖ ^ 2 / (4 * a)))]
  have hfrost : (∫ x, ‖h x‖ ^ 2 * (∫ y, Real.exp (-(‖x - y‖ ^ 2 / (4 * a))) ∂μ) ∂μ) ≤
      (C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α) * (∫ x, ‖h x‖ ^ 2 ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono (by simpa [integral_const_mul] using ht1.integral_prod_left)
      (hh_sq_int.const_mul _) fun x ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (frostman_gaussian_integral_le hα0 ha hμ x) (sq_nonneg _)
  exact hre_le.trans ((mul_le_mul_of_nonneg_left (hle_schur.trans hfrost)
    (Real.rpow_nonneg (div_nonneg Real.pi_pos.le ha.le) _)).trans_eq (by ring))

/-- **Gaussian $TT^*$ mean-square estimate on finite $\alpha$-Frostman measures.**
Whenever a measurable frequency multiplier `m` satisfies
`m(ξ)^2 (1 + ‖ξ‖^2)^{-s} ≤ A exp(-a ‖ξ‖^2)`, the Fourier multiplier operator
`Tg(x) = (2π)^{-n} ∫ m(ξ) e^{i ⟨x, ξ⟩} g(ξ) dξ` satisfies an explicit $L^2(\mu)$ bound
in terms of `a^{(α - n)/2}` and `‖g‖^2`. -/
theorem gaussian_ttstar_estimate {n : ℕ} {s α a A : ℝ} (hα0 : 0 ≤ α) (ha : 0 < a) (hA : 0 ≤ A)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {C_F : ℝ≥0∞} (hμ : MeasureTheory.IsFrostmanMeasure μ α C_F ⊤)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm_meas : Measurable m)
    (hm_bound : ∀ ξ, (m ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ A * Real.exp (-a * ‖ξ‖ ^ 2))
    (g : DispersiveSobolevSpace n s) :
    let Tg : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦
      ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (m ξ : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖Tg x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
        frostmanLogConst α * C_F.toReal * A * a ^ ((α - (n : ℝ)) / 2)) *
        ENNReal.ofReal (‖g‖ ^ 2) := by
  intro Tg
  have hg_meas := sobolev_aestronglyMeasurable g
  have hmg_int := gaussian_mult_integrable ha hm_meas hm_bound g
  obtain ⟨hTg_cont, hTg_bound⟩ := continuous_and_bound_fourierMult hm_meas g hmg_int
  set M_g : ℝ := ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin n), |m ξ| * ‖g ξ‖
  have hMg_nn : 0 ≤ M_g := (norm_nonneg (Tg 0)).trans (hTg_bound 0)
  have hTg_sq_int : Integrable (fun x ↦ ‖Tg x‖ ^ 2) μ :=
    (integrable_const (M_g ^ 2)).mono' (hTg_cont.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hTg_bound x) 2)
  let F : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ∫ x, star (Tg x) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ∂μ
  obtain ⟨hF_cont, hF_bound, hF2_gauss_int, hgauss_F2⟩ :=
    gaussian_fourier_sq_frostman_le hα0 ha hMg_nn hμ hTg_cont hTg_bound
  set I : ℝ := ∫ x, ‖Tg x‖ ^ 2 ∂μ
  have hI_le_int : I ≤ ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, |m ξ| * ‖g ξ‖ * ‖F ξ‖ := by
    let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ := fun x ξ ↦
      star (Tg x) * ((m ξ : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ)
    have hprod_int : Integrable (Function.uncurry P) (μ.prod volume) :=
      ((integrable_const M_g).mul_prod hmg_int).mono'
        ((((hTg_cont.star.comp continuous_fst).mul
            (continuous_exp_inner n)).aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.measurable.comp hm_meas).aestronglyMeasurable.mul
            hg_meas).comp_snd (μ := μ))).congr
          (ae_of_all _ fun p ↦ by
            change star (Tg p.1) * Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) *
              ((m p.2 : ℂ) * g p.2) = P p.1 p.2
            dsimp only [P]; ring))
        (ae_of_all _ fun p ↦ by
          dsimp [Function.uncurry, P]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, norm_exp_I_real, mul_one]
          exact mul_le_mul_of_nonneg_right (hTg_bound p.1)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    have hre1 : I = (∫ x, star (Tg x) * Tg x ∂μ).re := by
      have hint_st : Integrable (fun x ↦ star (Tg x) * Tg x) μ :=
        (integrable_const (M_g ^ 2)).mono' (hTg_cont.star.mul hTg_cont).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, norm_star, ← sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (hTg_bound x) 2)
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_st]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [Complex.reCLM_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq])
    have hinner_x : (∫ x, star (Tg x) * Tg x ∂μ) =
        (((2 * Real.pi) ^ n : ℝ)⁻¹ : ℝ) • ∫ x, (∫ ξ, P x ξ) ∂μ := by
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp [P, Tg]; rw [integral_const_mul]; ring)
    have hinner_ξ : (∫ ξ, ∫ x, P x ξ ∂μ) = ∫ ξ, ((m ξ : ℂ) * g ξ) * F ξ :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp [F, P]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
    rw [hre1, hinner_x, integral_integral_swap hprod_int, hinner_ξ, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      ((norm_integral_le_integral_norm _).trans (le_of_eq <|
        integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]))))
      (by positivity)
  set K_const : ℝ := ((2 * Real.pi) ^ n)⁻¹ * Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
    frostmanLogConst α * C_F.toReal * A * a ^ ((α - (n : ℝ)) / 2)
  have hK_nn : 0 ≤ K_const := by
    have := frostmanLogConst_pos α; have := ENNReal.toReal_nonneg (a := C_F); positivity
  have hK_eq : ((2 * Real.pi) ^ n)⁻¹ * A * ((Real.pi / a) ^ ((n : ℝ) / 2) *
      (C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α)) = K_const := by
    have hpow_a : (Real.pi / a) ^ ((n : ℝ) / 2) * (4 * a) ^ (α / 2) =
        Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) * a ^ ((α - (n : ℝ)) / 2) := by
      rw [Real.div_rpow Real.pi_pos.le ha.le, Real.mul_rpow (by norm_num) ha.le, div_eq_mul_inv,
        ← Real.rpow_neg ha.le]
      calc Real.pi ^ ((n : ℝ) / 2) * a ^ (-((n : ℝ) / 2)) * ((4 : ℝ) ^ (α / 2) * a ^ (α / 2))
          = Real.pi ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (α / 2) *
              (a ^ (α / 2) * a ^ (-((n : ℝ) / 2))) := by ring
        _ = _ := by rw [← Real.rpow_add ha]; congr 2; ring
    calc ((2 * Real.pi) ^ n)⁻¹ * A * ((Real.pi / a) ^ ((n : ℝ) / 2) *
            (C_F.toReal * (4 * a) ^ (α / 2) * frostmanLogConst α))
        = ((2 * Real.pi) ^ n)⁻¹ * A * C_F.toReal * frostmanLogConst α *
            ((Real.pi / a) ^ ((n : ℝ) / 2) * (4 * a) ^ (α / 2)) := by ring
      _ = K_const := by rw [hpow_a]; dsimp [K_const]; ring
  have hamgm : ∀ t : ℝ, 0 < t → I ≤ (t / 2) * ‖g‖ ^ 2 + (2 * t)⁻¹ * (K_const * I) := fun t ht ↦ by
    have hint_lhs : Integrable (fun ξ ↦ ((2 * Real.pi) ^ n)⁻¹ * (|m ξ| * ‖g ξ‖ * ‖F ξ‖)) volume :=
      (hmg_int.const_mul (((2 * Real.pi) ^ n)⁻¹ * (M_g * μ.real univ))).mono'
        ((((continuous_abs.measurable.comp hm_meas).aestronglyMeasurable.mul
          hg_meas.norm).mul hF_cont.norm.aestronglyMeasurable).const_mul _)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_bound ξ)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))) (by positivity)).trans_eq (by ring))
    have hint_r1 := (sobolev_integrable_weighted_sq g).const_mul (t / 2)
    have hint_r2 := hF2_gauss_int.const_mul ((2 * t)⁻¹ * (((2 * Real.pi) ^ n)⁻¹ * A))
    have hpt : ∀ ξ, ((2 * Real.pi) ^ n)⁻¹ * (|m ξ| * ‖g ξ‖ * ‖F ξ‖) ≤
        (t / 2) * ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2) +
          (2 * t)⁻¹ * (((2 * Real.pi) ^ n)⁻¹ * A) * (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) :=
      fun ξ ↦ by
        have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
        set p := Real.sqrt t * (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖g ξ‖
        set q := (Real.sqrt t)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (|m ξ| * ‖F ξ‖)
        have hpq : |m ξ| * ‖g ξ‖ * ‖F ξ‖ = p * q := by
          dsimp [p, q]
          calc |m ξ| * ‖g ξ‖ * ‖F ξ‖
              = (Real.sqrt t * (Real.sqrt t)⁻¹) *
                  ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) *
                  (|m ξ| * ‖g ξ‖ * ‖F ξ‖) := by
                rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', ← Real.rpow_add h1,
                  show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, one_mul, one_mul]
            _ = _ := by ring
        have hp2 : p ^ 2 = t * (1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2 := by
          dsimp [p]; rw [mul_pow, mul_pow, Real.sq_sqrt ht.le,
            ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (s / 2)), ← Real.rpow_mul h1.le,
            show s / 2 * 2 = s by ring]
        have hq2 : q ^ 2 ≤ t⁻¹ * (A * (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2)) := by
          dsimp [q]; rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht.le, sq_abs,
            ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)), ← Real.rpow_mul h1.le,
            show -s / 2 * 2 = -s by ring, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
          calc (1 + ‖ξ‖ ^ 2) ^ (-s) * (m ξ ^ 2 * ‖F ξ‖ ^ 2)
              = (m ξ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s)) * ‖F ξ‖ ^ 2 := by ring
            _ ≤ (A * Real.exp (-a * ‖ξ‖ ^ 2)) * ‖F ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hm_bound ξ) (sq_nonneg _)
            _ = _ := by ring
        have hbase : |m ξ| * ‖g ξ‖ * ‖F ξ‖ ≤
            (t / 2) * ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2) +
              (2 * t)⁻¹ * (A * (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2)) := by
          rw [hpq]
          have h2 : p * q ≤ (1 / 2 : ℝ) * p ^ 2 + (1 / 2 : ℝ) * q ^ 2 := by
            nlinarith [sq_nonneg (p - q)]
          have h3 : (1 / 2 : ℝ) * q ^ 2 ≤
              (2 * t)⁻¹ * (A * (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2)) := by
            rw [show (2 * t)⁻¹ = (1 / 2 : ℝ) * t⁻¹ by field_simp [ht.ne'], mul_assoc]
            exact mul_le_mul_of_nonneg_left hq2 (by norm_num)
          rw [hp2] at h2; linarith
        calc ((2 * Real.pi) ^ n)⁻¹ * (|m ξ| * ‖g ξ‖ * ‖F ξ‖)
            ≤ ((2 * Real.pi) ^ n)⁻¹ * ((t / 2) * ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2) +
                (2 * t)⁻¹ * (A * (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left hbase (by positivity)
          _ = _ := by rw [div_eq_mul_inv]; ring
    have hint_le : (∫ ξ, ((2 * Real.pi) ^ n)⁻¹ * (|m ξ| * ‖g ξ‖ * ‖F ξ‖)) ≤
        (∫ ξ, (t / 2) * ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2)) +
          (∫ ξ, (2 * t)⁻¹ * (((2 * Real.pi) ^ n)⁻¹ * A) *
            (Real.exp (-a * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2)) :=
      (integral_mono hint_lhs (hint_r1.add hint_r2) hpt).trans_eq (integral_add hint_r1 hint_r2)
    rw [integral_const_mul, integral_const_mul, integral_const_mul, ← norm_sobolev_sq g] at hint_le
    refine hI_le_int.trans (hint_le.trans (add_le_add_right ?_ _))
    rw [mul_assoc (2 * t)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left hgauss_F2 (by positivity)).trans_eq (by
      rw [← mul_assoc (((2 * Real.pi) ^ n)⁻¹ * A), hK_eq])
  have hI_le : I ≤ K_const * ‖g‖ ^ 2 := by
    rcases hK_nn.eq_or_lt with hK0 | hKpos
    · rw [← hK0, zero_mul]; by_contra hIpos; push Not at hIpos
      have h1 := hamgm (I / (‖g‖ ^ 2 + 1)) (div_pos hIpos (by positivity))
      rw [← hK0, zero_mul, mul_zero, add_zero] at h1
      have h2 : I / (‖g‖ ^ 2 + 1) / 2 * ‖g‖ ^ 2 ≤ I / 2 := by
        rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [sq_nonneg ‖g‖]
      linarith
    · have h1 := hamgm K_const hKpos
      have h2 : (2 * K_const)⁻¹ * (K_const * I) = I / 2 := by field_simp [hKpos.ne']
      linarith
  rw [show (∫⁻ x, ‖Tg x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal I by
    rw [ofReal_integral_eq_lintegral_ofReal hTg_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two],
    ← ENNReal.ofReal_mul hK_nn]
  exact ENNReal.ofReal_le_ofReal hI_le

end PaperLib.DispersiveDivergence

end
