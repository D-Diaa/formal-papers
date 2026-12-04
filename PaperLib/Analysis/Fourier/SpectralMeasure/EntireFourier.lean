module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Instances.ENat

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Entire Extension of Compactly Supported Fourier Transforms

Holomorphic extension of Fourier transforms and Parseval series for finite Borel measures with
bounded (equivalently compact) support on `EuclideanSpace ℝ (Fin d)`, together with the Hurwitz
compact-set zero bound and the analytic Jorgensen–Pedersen spectrality criterion:

1. **Entire Fourier transform (`fourierMeasureComplex`, `fourierMeasureComplex1D`)**: complexified
   Fourier integral $\widehat{\mu}_{\mathbb{C}}(z) = \int \exp(-2\pi i \sum_j z_j x_j)\,
   \mathrm{d}\mu(x)$ for $z \in \mathbb{C}^d$, agreement with `fourierMeasure` on $\mathbb{R}^d$,
   entire holomorphy under bounded support of $\mu$, finiteness of zeros in compact sets (and
   closed disks) for nonzero finite Borel measures on $\mathbb{R}$, and locally uniform convergence
   on $\mathbb{C}^d$ (and $\mathbb{C}$) under weak convergence of uniformly boundedly supported
   probability measures.
2. **Hurwitz compact-set zero bound (`eq_zero_of_tendsto_encard_zeros_isCompact`,
   `closedUnitDiskZeros`)**: if entire functions $f_n$ converge uniformly on compact subsets of
   $\mathbb{C}$ to $g$ and the number of zeros of $f_n$ in a compact set $K \subseteq \mathbb{C}$
   (in particular, the closed unit disk $\{z \in \mathbb{C} : |z| \le 1\}$) tends to infinity (in
   either `Set.encard` or `Set.ncard`), then $g = 0$.
3. **Analytic Jorgensen–Pedersen criterion (`spectralSumComplex`)**: guarded Bessel
   characterizations of exponential orthonormality in $\mathbb{R}_{\ge 0}^\infty$ and via
   `Summable` + `spectralSum`, locally uniform convergence and entire holomorphy of
   $Q_{\mu,\Lambda}^{\mathbb{C}}(z) = \sum_{\lambda \in \Lambda}
   \widehat{\mu}_{\mathbb{C}}(z + \lambda)\widehat{\mu}_{\mathbb{C}}(-z - \lambda)$, and
   spectrality of $(\mu, \Lambda)$ whenever $Q_{\mu,\Lambda}(\xi) = 1$ on a nonempty open subset
   $U \subseteq \mathbb{R}^d$.
4. **Benchmark and sharpness witnesses**: Dirac and `unitCubeIcc` spectral witnesses alongside
   sharpness counterexamples for the Hurwitz unbounded zero-count hypothesis, the Bessel
   summability guard, and the open-set hypothesis in the analytic Jorgensen–Pedersen criterion.

## Main declarations

* `fourierMeasureComplex`, `fourierMeasureComplex1D`, `fourierMeasureComplex_ofReal`,
  `fourierMeasureComplex1D_ofReal`, `fourierMeasureComplex_zero`,
  `differentiable_fourierMeasureComplex`, `differentiable_fourierMeasureComplex1D`,
  `differentiable_fourierMeasureComplex1D_neg`,
  `finite_zeros_closedBall_fourierMeasureComplex1D`,
  `tendstoUniformlyOn_fourierMeasureComplex`, `tendstoLocallyUniformly_fourierMeasureComplex`,
  `tendstoUniformlyOn_fourierMeasureComplex1D`, `tendstoLocallyUniformly_fourierMeasureComplex1D`
* `eq_zero_of_tendsto_encard_zeros_isCompact`, `eq_zero_of_tendsto_ncard_zeros_isCompact`,
  `closedUnitDiskZeros`, `eq_zero_of_tendsto_encard_closedUnitDiskZeros`,
  `eq_zero_of_tendsto_ncard_closedUnitDiskZeros`
* `orthonormal_expCharLp_iff_tsum_ennreal_le_one`,
  `orthonormal_expCharLp_iff_summable_and_spectralSum_le_one`,
  `spectralSumComplex`, `spectralSumComplex_ofReal`,
  `tendstoLocallyUniformly_spectralSumComplex`, `differentiable_spectralSumComplex`,
  `isSpectralPair_of_spectralSum_eq_one_on_isOpen`, `spectralSumComplex_eq_one_of_isSpectralPair`
* `spectralSumComplex_restrict_unitCube_eq_one`,
  `exists_tendstoUniformlyOn_ncard_closedUnitDiskZeros_eq_one_ne_zero`,
  `spectralSum_dirac_univ_eq_zero_and_not_orthonormal`,
  `not_isSpectralPair_restrict_unitCube_singleton_zero`
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Complexified Fourier transform and entire holomorphy -/

section EntireFourierTransform

variable {d : ℕ}

/-- Complexified Fourier transform of a Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`, defined by
`fourierMeasureComplex μ z = ∫ x, exp (-2πi ∑ j, z j * x j) ∂μ` for `z : Fin d → ℂ`. -/
@[expose] def fourierMeasureComplex (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ

lemma fourierMeasureComplex_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℂ) :
    fourierMeasureComplex μ z =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) ∂μ := rfl

/-- One-dimensional specialization of `fourierMeasureComplex` for a Borel measure on
`EuclideanSpace ℝ (Fin 1)` evaluated at `z : ℂ`. -/
@[expose] def fourierMeasureComplex1D (μ : Measure (EuclideanSpace ℝ (Fin 1))) (z : ℂ) : ℂ :=
  fourierMeasureComplex μ (fun _ ↦ z)

lemma fourierMeasureComplex1D_def (μ : Measure (EuclideanSpace ℝ (Fin 1))) (z : ℂ) :
    fourierMeasureComplex1D μ z = fourierMeasureComplex μ (fun _ ↦ z) := rfl

/-- Explicit integral formula for `fourierMeasureComplex1D`. -/
lemma fourierMeasureComplex1D_eq_integral (μ : Measure (EuclideanSpace ℝ (Fin 1))) (z : ℂ) :
    fourierMeasureComplex1D μ z =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x 0 : ℂ))) ∂μ := by
  simp [fourierMeasureComplex1D_def, fourierMeasureComplex_def]

private lemma euclidean_inner_cast_eq_sum (ξ x : EuclideanSpace ℝ (Fin d)) :
    (⟪ξ, x⟫_ℝ : ℂ) = ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Restricting `fourierMeasureComplex` to real frequency vectors recovers `fourierMeasure`. -/
@[simp] theorem fourierMeasureComplex_ofReal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasureComplex μ (fun j ↦ (ξ j : ℂ)) = fourierMeasure μ ξ := by
  rw [fourierMeasureComplex_def, fourierMeasure_def]
  congr 1; ext x; rw [expChar_def, euclidean_inner_cast_eq_sum]

/-- Restricting `fourierMeasureComplex1D` to `r : ℝ` recovers `fourierMeasure` at
`EuclideanSpace.single 0 r`. -/
@[simp, grind =] theorem fourierMeasureComplex1D_ofReal (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    (r : ℝ) :
    fourierMeasureComplex1D μ (r : ℂ) = fourierMeasure μ (EuclideanSpace.single 0 r) := by
  have hfun : (fun _ : Fin 1 ↦ (r : ℂ)) =
      fun j : Fin 1 ↦ ((EuclideanSpace.single (0 : Fin 1) r) j : ℂ) := by
    ext j; rw [Subsingleton.elim j 0]; simp
  rw [fourierMeasureComplex1D_def, hfun, fourierMeasureComplex_ofReal]

@[simp, grind =] theorem fourierMeasureComplex_zero (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    fourierMeasureComplex μ 0 = (μ.real Set.univ : ℂ) := by
  have h0 : (0 : Fin d → ℂ) = fun j ↦ ((0 : EuclideanSpace ℝ (Fin d)) j : ℂ) := by ext j; simp
  rw [h0, fourierMeasureComplex_ofReal, fourierMeasure_zero]

/-- At frequency `0`, `fourierMeasureComplex` of a probability measure equals `1`. -/
theorem fourierMeasureComplex_zero_eq_one (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : fourierMeasureComplex μ 0 = 1 := by simp

@[simp, grind =] theorem fourierMeasureComplex1D_zero (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    fourierMeasureComplex1D μ 0 = (μ.real Set.univ : ℂ) :=
  fourierMeasureComplex_zero μ

/-- At `0 : ℂ`, `fourierMeasureComplex1D` of a probability measure equals `1`. -/
theorem fourierMeasureComplex1D_zero_eq_one (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] : fourierMeasureComplex1D μ 0 = 1 := by simp

/-- Complexified Fourier transform of a Dirac point mass at `x`. -/
@[simp] lemma fourierMeasureComplex_dirac (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    fourierMeasureComplex (Measure.dirac x) z =
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)) := by
  rw [fourierMeasureComplex_def, integral_dirac]

private def fourierKernel (z : Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ))

private lemma continuous_fourierKernel (z : Fin d → ℂ) : Continuous (fourierKernel z) := by
  unfold fourierKernel; fun_prop

private def fourierPhaseCLM (x : EuclideanSpace ℝ (Fin d)) : (Fin d → ℂ) →L[ℂ] ℂ :=
  -(2 * Real.pi * Complex.I) • ∑ j : Fin d, (x j : ℂ) • ContinuousLinearMap.proj (R := ℂ) j

private lemma continuous_fourierPhaseCLM : Continuous (fourierPhaseCLM (d := d)) := by
  unfold fourierPhaseCLM; fun_prop

private lemma fourierPhaseCLM_apply (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    fourierPhaseCLM x z = -(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ) := by
  simp only [fourierPhaseCLM, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hasFDerivAt_fourierKernel (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    HasFDerivAt (fun w ↦ fourierKernel w x) (fourierKernel z x • fourierPhaseCLM x) z := by
  simpa only [fourierKernel, fourierPhaseCLM_apply] using (fourierPhaseCLM x).hasFDerivAt.cexp

private lemma norm_fourierKernel_le_of_mem_closedBall {R M : ℝ} (hM : 0 ≤ M)
    {z : Fin d → ℂ} (hz : z ∈ closedBall 0 M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBall 0 R) :
    ‖fourierKernel z x‖ ≤ Real.exp (2 * Real.pi * d * M * R) := by
  rw [fourierKernel, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (-(2 * ↑Real.pi * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)).re
      ≤ ‖-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (x j : ℂ)‖ :=
        Complex.re_le_norm _
    _ = 2 * Real.pi * ‖∑ j : Fin d, z j * (x j : ℂ)‖ := by
        rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    _ ≤ 2 * Real.pi * ∑ _j : Fin d, M * R := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((norm_le_pi_norm z j).trans (by simpa using hz))
          ((PiLp.norm_apply_le x j).trans (by simpa using hx)) (norm_nonneg _) hM
    _ = 2 * Real.pi * d * M * R := by simp [Finset.sum_const]; ring

private lemma norm_fourierPhaseCLM_le_of_mem_closedBall {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall 0 R) :
    ‖fourierPhaseCLM x‖ ≤ 2 * Real.pi * d * R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [fourierPhaseCLM_apply, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc 2 * Real.pi * ‖∑ j : Fin d, z j * (x j : ℂ)‖
      ≤ 2 * Real.pi * ∑ _j : Fin d, ‖z‖ * R := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (norm_le_pi_norm z j)
          ((PiLp.norm_apply_le x j).trans (by simpa using hx)) (norm_nonneg _) (norm_nonneg z)
    _ = 2 * Real.pi * d * R * ‖z‖ := by simp [Finset.sum_const]; ring

private lemma norm_fourierKernel_sub_le_of_mem_closedBall {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {z w : Fin d → ℂ} (hz : z ∈ closedBall 0 M) (hw : w ∈ closedBall 0 M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall 0 R) :
    ‖fourierKernel z x - fourierKernel w x‖ ≤
      (Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R)) * ‖z - w‖ := by
  let _ : NormedSpace ℝ (Fin d → ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  refine (convex_closedBall (0 : Fin d → ℂ) M).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun u _ ↦ (hasFDerivAt_fourierKernel x u).differentiableAt) (fun u hu ↦ ?_) hw hz
  rw [(hasFDerivAt_fourierKernel x u).fderiv, norm_smul]
  exact mul_le_mul (norm_fourierKernel_le_of_mem_closedBall hM hu hx)
    (norm_fourierPhaseCLM_le_of_mem_closedBall hR hx) (norm_nonneg _) (by positivity)

private lemma fourierMeasureComplex_eq_setIntegral_of_measure_compl_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : μ sᶜ = 0) (z : Fin d → ℂ) :
    fourierMeasureComplex μ z = ∫ x in s, fourierKernel z x ∂μ := by
  have hres : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hs)
  rw [hres, fourierMeasureComplex_def]; rfl

private lemma hasFDerivAt_fourierMeasureComplex_of_measure_compl_closedBall_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) (z₀ : Fin d → ℂ) :
    HasFDerivAt (fourierMeasureComplex μ)
      (∫ x in closedBall 0 R, fourierKernel z₀ x • fourierPhaseCLM x ∂μ) z₀ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hM : 0 ≤ ‖z₀‖ + 1 := by positivity
  let C : ℝ := Real.exp (2 * Real.pi * d * (‖z₀‖ + 1) * R) * (2 * Real.pi * d * R)
  have hint : HasFDerivAt (fun z ↦ ∫ x in B, fourierKernel z x ∂μ)
      (∫ x in B, fourierKernel z₀ x • fourierPhaseCLM x ∂μ) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z x ↦ fourierKernel z x • fourierPhaseCLM x)
      (s := ball z₀ 1) (bound := fun _ ↦ C) (ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall fun z ↦ (continuous_fourierKernel z).aestronglyMeasurable) ?_
      ((continuous_fourierKernel z₀).smul continuous_fourierPhaseCLM).aestronglyMeasurable
      ?_ (integrable_const C) ?_
    · refine Integrable.mono' (integrable_const (Real.exp (2 * Real.pi * d * (‖z₀‖ + 1) * R)))
        (continuous_fourierKernel z₀).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hB_meas] with x hx
      exact norm_fourierKernel_le_of_mem_closedBall hM (by simp) hx
    · filter_upwards [ae_restrict_mem hB_meas] with x hx z hz
      rw [norm_smul]
      have hzB : z ∈ closedBall 0 (‖z₀‖ + 1) := by
        rw [mem_closedBall_zero_iff]
        linarith [norm_le_insert' z z₀, mem_ball_iff_norm.mp hz]
      exact mul_le_mul (norm_fourierKernel_le_of_mem_closedBall hM hzB hx)
        (norm_fourierPhaseCLM_le_of_mem_closedBall hR hx) (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_mem hB_meas] with x _ z _ using hasFDerivAt_fourierKernel x z
  exact hint.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    fourierMeasureComplex_eq_setIntegral_of_measure_compl_eq_zero hsupp z)

private lemma exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsupp : Bornology.IsBounded (Measure.support μ)) :
    ∃ R : ℝ, 0 ≤ R ∧ μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 := by
  obtain ⟨r, hr⟩ := hsupp.subset_closedBall 0
  refine ⟨max r 0, le_max_right r 0, measure_mono_null ?_ Measure.measure_compl_support⟩
  exact Set.compl_subset_compl.mpr (hr.trans (closedBall_subset_closedBall (le_max_left r 0)))

/-- If a finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` has bounded support, then its
complexified Fourier transform `fourierMeasureComplex μ` is entire (`Differentiable ℂ` on
`Fin d → ℂ`). -/
theorem differentiable_fourierMeasureComplex {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) :
    Differentiable ℂ (fourierMeasureComplex μ) := by
  obtain ⟨R, hR, hB⟩ := exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support hsupp
  intro z₀
  exact (hasFDerivAt_fourierMeasureComplex_of_measure_compl_closedBall_eq_zero
    hR hB z₀).differentiableAt

/-- Compact-support specialization of `differentiable_fourierMeasureComplex`. -/
theorem differentiable_fourierMeasureComplex_of_isCompact {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hsupp : IsCompact (Measure.support μ)) :
    Differentiable ℂ (fourierMeasureComplex μ) :=
  differentiable_fourierMeasureComplex hsupp.isBounded

/-- Negated-argument entire holomorphy of `fourierMeasureComplex` (`+2πi` sign convention). -/
theorem differentiable_fourierMeasureComplex_neg {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ fourierMeasureComplex μ (-z)) :=
  (differentiable_fourierMeasureComplex hsupp).comp differentiable_id.neg

/-- If a finite Borel measure `μ` on `EuclideanSpace ℝ (Fin 1)` has bounded support, then its
one-dimensional complexified Fourier transform `fourierMeasureComplex1D μ` is an entire function
on `ℂ`. -/
theorem differentiable_fourierMeasureComplex1D {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) :
    Differentiable ℂ (fourierMeasureComplex1D μ) :=
  (differentiable_fourierMeasureComplex hsupp).comp
    (differentiable_pi.mpr fun _ ↦ differentiable_id)

/-- Compact-support specialization of `differentiable_fourierMeasureComplex1D`. -/
theorem differentiable_fourierMeasureComplex1D_of_isCompact {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure μ] (hsupp : IsCompact (Measure.support μ)) :
    Differentiable ℂ (fourierMeasureComplex1D μ) :=
  differentiable_fourierMeasureComplex1D hsupp.isBounded

/-- Entire holomorphy of `z ↦ fourierMeasureComplex1D μ (-z)` (`+2πi` sign convention). -/
theorem differentiable_fourierMeasureComplex1D_neg {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) :
    Differentiable ℂ (fun z : ℂ ↦ fourierMeasureComplex1D μ (-z)) :=
  (differentiable_fourierMeasureComplex1D hsupp).comp differentiable_id.neg

/-- For any Borel probability measure `μ` on `EuclideanSpace ℝ (Fin 1)` with bounded support,
`fourierMeasureComplex1D μ` has only finitely many zeros in every compact subset of `ℂ`. -/
theorem finite_zeros_isCompact_fourierMeasureComplex1D {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ))
    {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | fourierMeasureComplex1D μ z = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ (fourierMeasureComplex1D μ) Set.univ :=
    (differentiable_fourierMeasureComplex1D hsupp).differentiableOn.analyticOnNhd isOpen_univ
  exact hA.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ (0 : ℂ))
    (by simp) hK (subset_univ K)

/-- For any Borel probability measure `μ` on `EuclideanSpace ℝ (Fin 1)` with bounded support and
every radius `R : ℝ`, `fourierMeasureComplex1D μ` has only finitely many zeros in
`Metric.closedBall (0 : ℂ) R`. -/
theorem finite_zeros_closedBall_fourierMeasureComplex1D {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) (R : ℝ) :
    {z ∈ closedBall (0 : ℂ) R | fourierMeasureComplex1D μ z = 0}.Finite :=
  finite_zeros_isCompact_fourierMeasureComplex1D hsupp (isCompact_closedBall 0 R)

/-- Negated-argument (`+2πi` sign convention) closed-disk zero finiteness for
`fourierMeasureComplex1D`. -/
theorem finite_zeros_closedBall_fourierMeasureComplex1D_neg {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ)) (R : ℝ) :
    {z ∈ closedBall (0 : ℂ) R | fourierMeasureComplex1D μ (-z) = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ (fun z ↦ fourierMeasureComplex1D μ (-z)) Set.univ :=
    (differentiable_fourierMeasureComplex1D_neg hsupp).differentiableOn.analyticOnNhd isOpen_univ
  exact hA.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ (0 : ℂ))
    (by simp) (isCompact_closedBall 0 R) (subset_univ _)

private lemma lipschitz_fourierMeasureComplex_closedBall
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {z w : Fin d → ℂ} (hz : z ∈ closedBall 0 M) (hw : w ∈ closedBall 0 M) :
    ‖fourierMeasureComplex μ z - fourierMeasureComplex μ w‖ ≤
      (Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R)) * ‖z - w‖ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  let C : ℝ := (Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R)) * ‖z - w‖
  have hint : ∀ u ∈ closedBall (0 : Fin d → ℂ) M, Integrable (fourierKernel u) (μ.restrict B) :=
    fun u hu ↦ (integrable_const (Real.exp (2 * Real.pi * d * M * R))).mono'
      (continuous_fourierKernel u).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
          exact norm_fourierKernel_le_of_mem_closedBall hM hu hx)
  rw [fourierMeasureComplex_eq_setIntegral_of_measure_compl_eq_zero hsupp z,
    fourierMeasureComplex_eq_setIntegral_of_measure_compl_eq_zero hsupp w,
    ← integral_sub (hint z hz) (hint w hw)]
  calc ‖∫ x in B, (fourierKernel z x - fourierKernel w x) ∂μ‖
      ≤ ∫ x in B, ‖fourierKernel z x - fourierKernel w x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x in B, C ∂μ := by
        refine integral_mono_ae ((hint z hz).sub (hint w hw)).norm (integrable_const C) ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
        exact norm_fourierKernel_sub_le_of_mem_closedBall hR hM hz hw hx
    _ = (μ.restrict B).real Set.univ * C := by simp
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right
        (by rw [Measure.real_def, Measure.restrict_apply_univ]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one
              ((measure_mono (subset_univ B)).trans_eq (by simp))) (by positivity)
    _ = C := one_mul C

private lemma tendstoUniformlyOn_of_lipschitz_compact {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {l : Filter ι} {F : ι → X → Y} {g : X → Y} {S : Set X}
    (hS : IsCompact S) {C : ℝ} (hC : 0 ≤ C)
    (hlipF : ∀ i, ∀ x ∈ S, ∀ y ∈ S, dist (F i x) (F i y) ≤ C * dist x y)
    (hlipg : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ C * dist x y)
    (hpt : ∀ x ∈ S, Tendsto (fun i ↦ F i x) l (𝓝 (g x))) :
    TendstoUniformlyOn F g l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  let δ : ℝ := (ε / 3) / (C + 1)
  have hδ : 0 < δ := div_pos (by linarith) hC1
  obtain ⟨t, hcov⟩ := hS.elim_finite_subcover (fun a : S ↦ ball a.1 δ) (fun _ ↦ isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hδ⟩
  have hev : ∀ᶠ i in l, ∀ a ∈ t, dist (F i a.1) (g a.1) < ε / 3 :=
    (eventually_all_finset t).mpr fun a _ ↦
      Metric.tendsto_nhds.mp (hpt a.1 a.2) (ε / 3) (by linarith)
  filter_upwards [hev] with i hi x hx
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (hcov hx)
  have hCdist : C * dist x a.1 < ε / 3 := by
    calc C * dist x a.1 ≤ C * δ := mul_le_mul_of_nonneg_left (mem_ball.mp hxa).le hC
      _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
      _ = ε / 3 := mul_div_cancel₀ _ hC1.ne'
  calc dist (g x) (F i x)
      ≤ dist (g x) (g a.1) + dist (g a.1) (F i a.1) + dist (F i a.1) (F i x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 : dist (g x) (g a.1) < ε / 3 := (hlipg x hx a.1 a.2).trans_lt hCdist
        have h2 : dist (g a.1) (F i a.1) < ε / 3 := by rw [dist_comm]; exact hi a hat
        have h3 : dist (F i a.1) (F i x) < ε / 3 := by
          rw [dist_comm]; exact (hlipF i x hx a.1 a.2).trans_lt hCdist
        linarith
    _ = ε := by ring

private lemma measure_compl_closedBall_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : Tendsto μ l (𝓝 μ₀)) {R : ℝ}
    (hsupp : ∀ i, (μ i : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0) :
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0 :=
  le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    isClosed_closedBall.isOpen_compl).trans (by simp [hsupp])) zero_le

private lemma tendsto_fourierMeasureComplex_of_tendsto_probabilityMeasure {ι : Type*}
    {l : Filter ι} [NeBot l]
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μ l (𝓝 μ₀)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ i, (μ i : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (z : Fin d → ℂ) :
    Tendsto (fun i ↦ fourierMeasureComplex (μ i : Measure (EuclideanSpace ℝ (Fin d))) z) l
      (𝓝 (fourierMeasureComplex (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) z)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  have hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) Bᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_tendsto hμ hsupp
  let clamp : ℝ → ℝ := fun t ↦ max (-R) (min R t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ t : ℝ, |clamp t| ≤ R := fun t ↦
    abs_le.mpr ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left R t)⟩
  have hclamp_eq : ∀ x ∈ B, ∀ j : Fin d, clamp (x j) = x j := fun x hx j ↦ by
    have hxj := abs_le.mp ((PiLp.norm_apply_le x j).trans (by simpa [B] using hx))
    dsimp only [clamp]; rw [min_eq_right hxj.2, max_eq_right hxj.1]
  let gFun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    Complex.exp (-(2 * Real.pi * Complex.I) * ∑ j : Fin d, z j * (clamp (x j) : ℂ))
  have hg_cont : Continuous gFun := by unfold gFun; fun_prop
  let C_z : ℝ := Real.exp (2 * Real.pi * (∑ j : Fin d, ‖z j‖) * R)
  have hg_bdd : ∀ x, ‖gFun x‖ ≤ C_z := fun x ↦ by
    dsimp only [gFun, C_z]; rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (-(2 * ↑Real.pi * Complex.I) * ∑ j : Fin d, z j * (clamp (x j) : ℂ)).re
        ≤ ‖-(2 * (Real.pi : ℂ) * Complex.I) * ∑ j : Fin d, z j * (clamp (x j) : ℂ)‖ :=
          Complex.re_le_norm _
      _ = 2 * Real.pi * ‖∑ j : Fin d, z j * (clamp (x j) : ℂ)‖ := by
          rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      _ ≤ 2 * Real.pi * ∑ j : Fin d, ‖z j‖ * R := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hclamp_abs (x j)) (norm_nonneg _)
      _ = 2 * Real.pi * (∑ j : Fin d, ‖z j‖) * R := by rw [← Finset.sum_mul]; ring
  let gBCF : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup gFun hg_cont C_z hg_bdd
  have hint_eq : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), ν Bᶜ = 0 →
      ∫ x, gBCF x ∂ν = fourierMeasureComplex ν z := fun ν hν ↦ by
    rw [fourierMeasureComplex_def]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hν] with x hx
    change gFun x = _; dsimp only [gFun]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hclamp_eq x hx j]
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ gBCF
  rwa [hint_eq _ hsupp₀, funext fun i ↦ hint_eq _ (hsupp i)] at hconv

/-- If probability measures `μ i` on `EuclideanSpace ℝ (Fin d)` supported in a common bounded set
`K` converge weakly to `μ₀` along a nontrivial filter `l`, then `fourierMeasureComplex (μ i)`
converges uniformly to `fourierMeasureComplex μ₀` on every compact subset `S ⊆ (Fin d → ℂ)`. -/
theorem tendstoUniformlyOn_fourierMeasureComplex {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μ l (𝓝 μ₀)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K)
    (hsupp : ∀ i, Measure.support (μ i : Measure (EuclideanSpace ℝ (Fin d))) ⊆ K)
    {S : Set (Fin d → ℂ)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun i ↦ fourierMeasureComplex (μ i : Measure (EuclideanSpace ℝ (Fin d))))
      (fourierMeasureComplex (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) l S := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall 0
  let R : ℝ := max r 0
  have hR : 0 ≤ R := le_max_right r 0
  have hsuppB : ∀ i, (μ i : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0 := fun i ↦
    measure_mono_null (Set.compl_subset_compl.mpr
      ((hsupp i).trans (hr.trans (closedBall_subset_closedBall (le_max_left r 0)))))
      Measure.measure_compl_support
  have hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_tendsto hμ hsuppB
  obtain ⟨m, hm⟩ := hS.isBounded.subset_closedBall 0
  let M : ℝ := max m 0
  have hM : 0 ≤ M := le_max_right m 0
  have hSM : S ⊆ closedBall 0 M := hm.trans (closedBall_subset_closedBall (le_max_left m 0))
  let C : ℝ := Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R)
  refine tendstoUniformlyOn_of_lipschitz_compact hS (C := C) (by positivity)
    (fun i z hz w hw ↦ ?_) (fun z hz w hw ↦ ?_) fun z _ ↦
      tendsto_fourierMeasureComplex_of_tendsto_probabilityMeasure hμ hR hsuppB z
  · rw [dist_eq_norm, dist_eq_norm]
    exact lipschitz_fourierMeasureComplex_closedBall hR hM (hsuppB i) (hSM hz) (hSM hw)
  · rw [dist_eq_norm, dist_eq_norm]
    exact lipschitz_fourierMeasureComplex_closedBall hR hM hsupp₀ (hSM hz) (hSM hw)

/-- Locally uniform convergence on `Fin d → ℂ` of `fourierMeasureComplex (μ i)` under weak
convergence of probability measures with uniformly bounded supports. -/
theorem tendstoLocallyUniformly_fourierMeasureComplex {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μ l (𝓝 μ₀)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K)
    (hsupp : ∀ i, Measure.support (μ i : Measure (EuclideanSpace ℝ (Fin d))) ⊆ K) :
    TendstoLocallyUniformly
      (fun i ↦ fourierMeasureComplex (μ i : Measure (EuclideanSpace ℝ (Fin d))))
      (fourierMeasureComplex (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) l := by
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  exact fun S _ hS ↦ tendstoUniformlyOn_fourierMeasureComplex hμ hK hsupp hS

/-- Uniform convergence on compact subsets `S ⊆ ℂ` of `fourierMeasureComplex1D (μ n)` for weakly
convergent sequences of probability measures on `EuclideanSpace ℝ (Fin 1)` supported in a common
bounded set `K`. -/
theorem tendstoUniformlyOn_fourierMeasureComplex1D
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Bornology.IsBounded K)
    (hsupp : ∀ n, Measure.support (μ n : Measure (EuclideanSpace ℝ (Fin 1))) ⊆ K)
    {S : Set ℂ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun n ↦ fourierMeasureComplex1D (μ n : Measure (EuclideanSpace ℝ (Fin 1))))
      (fourierMeasureComplex1D (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))) atTop S := by
  let emb : ℂ → (Fin 1 → ℂ) := fun z _ ↦ z
  have hemb : Continuous emb := continuous_pi fun _ ↦ continuous_id
  have hunif := tendstoUniformlyOn_fourierMeasureComplex hμ hK hsupp (hS.image hemb)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn z hz using hn (emb z) (mem_image_of_mem emb hz)

/-- Locally uniform convergence on `ℂ` of `fourierMeasureComplex1D (μ n)` for weakly convergent
sequences of probability measures on `EuclideanSpace ℝ (Fin 1)` supported in a common bounded
set `K`. -/
theorem tendstoLocallyUniformly_fourierMeasureComplex1D
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Bornology.IsBounded K)
    (hsupp : ∀ n, Measure.support (μ n : Measure (EuclideanSpace ℝ (Fin 1))) ⊆ K) :
    TendstoLocallyUniformly
      (fun n ↦ fourierMeasureComplex1D (μ n : Measure (EuclideanSpace ℝ (Fin 1))))
      (fourierMeasureComplex1D (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  exact fun S _ hS ↦ tendstoUniformlyOn_fourierMeasureComplex1D hμ hK hsupp hS

/-- Compact-support specialization of `tendstoLocallyUniformly_fourierMeasureComplex1D`. -/
theorem tendstoLocallyUniformly_fourierMeasureComplex1D_of_isCompact
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : IsCompact K)
    (hsupp : ∀ n, Measure.support (μ n : Measure (EuclideanSpace ℝ (Fin 1))) ⊆ K) :
    TendstoLocallyUniformly
      (fun n ↦ fourierMeasureComplex1D (μ n : Measure (EuclideanSpace ℝ (Fin 1))))
      (fourierMeasureComplex1D (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))) atTop :=
  tendstoLocallyUniformly_fourierMeasureComplex1D hμ hK.isBounded hsupp

end EntireFourierTransform

/-! ### 2. Hurwitz closed-disk zero bound -/

section HurwitzDiskZeroBound

/-- The zero set of `f : ℂ → ℂ` inside the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
@[expose] def closedUnitDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | f z = 0}

lemma closedUnitDiskZeros_def (f : ℂ → ℂ) :
    closedUnitDiskZeros f = {z ∈ closedBall (0 : ℂ) 1 | f z = 0} := rfl

@[simp, grind =] lemma mem_closedUnitDiskZeros_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ closedUnitDiskZeros f ↔ z ∈ closedBall (0 : ℂ) 1 ∧ f z = 0 := Iff.rfl

@[simp] lemma closedUnitDiskZeros_zero :
    closedUnitDiskZeros 0 = closedBall (0 : ℂ) 1 := by
  ext z; simp [closedUnitDiskZeros_def]

lemma closedUnitDiskZeros_const_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    closedUnitDiskZeros (fun _ ↦ c) = ∅ := by
  ext z; simp [closedUnitDiskZeros_def, hc]

/-- **Hurwitz Closed-Disk Zero Bound (`encard` form).** If a sequence `f n` of entire functions on
`ℂ` converges uniformly on every compact subset of `ℂ` to `g : ℂ → ℂ`, and the extended cardinality
`(closedUnitDiskZeros (f n)).encard` of its zeros in `{z : ℂ | ‖z‖ ≤ 1}` tends to `⊤`, then
`g = 0`. -/
theorem eq_zero_of_tendsto_encard_closedUnitDiskZeros {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n))
    (hconv : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn f g atTop K)
    (hcard : Tendsto (fun n ↦ (closedUnitDiskZeros (f n)).encard) atTop (𝓝 ⊤)) :
    g = 0 := by
  by_contra hg_ne
  obtain ⟨w₀, hgw₀⟩ : ∃ w₀ : ℂ, g w₀ ≠ 0 := Function.ne_iff.mp hg_ne
  have hloc : TendstoLocallyUniformlyOn f g atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun K _ hK ↦ hconv K hK
  have hgA : AnalyticOnNhd ℂ g Set.univ :=
    (hloc.differentiableOn (Eventually.of_forall fun n ↦ (hf n).differentiableOn)
      isOpen_univ).analyticOnNhd isOpen_univ
  have hZ₂ : {z ∈ closedBall (0 : ℂ) 2 | g z = 0}.Finite :=
    hgA.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ w₀) hgw₀
      (isCompact_closedBall 0 2) (subset_univ _)
  have hrad_inf : (Set.Ioo (1 : ℝ) 2 \ ((fun z : ℂ ↦ ‖z‖) ''
      {z ∈ closedBall (0 : ℂ) 2 | g z = 0})).Infinite :=
    (Set.Ioo_infinite (by norm_num : (1 : ℝ) < 2)).sdiff (hZ₂.image _)
  obtain ⟨r, ⟨hr1, hr2⟩, hr_not⟩ := hrad_inf.nonempty
  have hsph : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ 0 := fun z hz hgz ↦
    hr_not ⟨z, ⟨by rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hz]; linarith, hgz⟩,
      mem_sphere_zero_iff_norm.mp hz⟩
  have hr_pos : 0 < r := by linarith
  have hcount_eq := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hg := hgA.mono (subset_univ (closedBall 0 r)))
    (hF := Eventually.of_forall fun n ↦
      ((hf n).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ (closedBall 0 r)))
    (hconv := hconv (sphere 0 r) (isCompact_sphere 0 r)) (hne := hsph)
  let M : ℕ := ∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt g z
  let z₁ : ℂ := (r : ℂ)
  have hz₁_sph : z₁ ∈ sphere (0 : ℂ) r := by simp [z₁, abs_of_pos hr_pos]
  have hfn_z₁ : ∀ᶠ n in atTop, f n z₁ ≠ 0 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (hconv (sphere 0 r) (isCompact_sphere 0 r))) ‖g z₁‖
        (norm_pos_iff.mpr (hsph z₁ hz₁_sph))] with n hn h0
    have hlt := hn z₁ hz₁_sph; simp [h0] at hlt
  have hcard_gt : ∀ᶠ n in atTop, (M : ℕ∞) < (closedUnitDiskZeros (f n)).encard :=
    ENat.tendsto_nhds_top_iff_natCast_lt.mp hcard M
  obtain ⟨n, ⟨hM_eq, hfn_ne⟩, hgt⟩ := ((hcount_eq.and hfn_z₁).and hcard_gt).exists
  have hfnA : AnalyticOnNhd ℂ (f n) (closedBall (0 : ℂ) r) :=
    ((hf n).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    hfnA.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (sphere_subset_closedBall hz₁_sph) hfn_ne
  have hsub : closedUnitDiskZeros (f n) ⊆ (S : Set ℂ) := fun z hz ↦ by
    rw [Finset.mem_coe, hS_mem]; exact ⟨closedBall_subset_ball hr1 hz.1, hz.2⟩
  have hone_le : ∀ z ∈ S, 1 ≤ analyticOrderNatAt (f n) z := fun z hz ↦ by
    obtain ⟨hz_ball, hfn_z⟩ := (hS_mem z).mp hz
    have hne_top : analyticOrderAt (f n) z ≠ ⊤ :=
      hfnA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected
        (sphere_subset_closedBall hz₁_sph) (ball_subset_closedBall hz_ball)
        (by simp [(hfnA z₁ (sphere_subset_closedBall hz₁_sph)).analyticOrderAt_eq_zero.mpr hfn_ne])
    have hne_zero : analyticOrderAt (f n) z ≠ 0 := fun h0 ↦
      ((hfnA z (ball_subset_closedBall hz_ball)).analyticOrderAt_eq_zero.mp h0) hfn_z
    exact Nat.one_le_iff_ne_zero.mpr
      (by simp [analyticOrderNatAt, ENat.toNat_eq_zero, hne_top, hne_zero])
  have hScard_le : S.card ≤ M := by
    calc S.card = ∑ _z ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, analyticOrderNatAt (f n) z := Finset.sum_le_sum hone_le
      _ = M := hS_sum.symm.trans hM_eq
  have henc_le : (closedUnitDiskZeros (f n)).encard ≤ (M : ℕ∞) :=
    (Set.encard_le_encard hsub).trans
      ((Set.encard_coe_eq_coe_finsetCard S).trans_le (Nat.cast_le.mpr hScard_le))
  exact not_lt_of_ge henc_le hgt

/-- **Hurwitz Closed-Disk Zero Bound (`ncard` form).** If a sequence `f n` of entire functions on
`ℂ` converges uniformly on every compact subset of `ℂ` to `g : ℂ → ℂ`, and
`(closedUnitDiskZeros (f n)).ncard → ∞` as `n → ∞`, then `g = 0`. -/
theorem eq_zero_of_tendsto_ncard_closedUnitDiskZeros {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n))
    (hconv : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn f g atTop K)
    (hcard : Tendsto (fun n ↦ (closedUnitDiskZeros (f n)).ncard) atTop atTop) :
    g = 0 := by
  refine eq_zero_of_tendsto_encard_closedUnitDiskZeros hf hconv ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro m
  filter_upwards [hcard.eventually (eventually_gt_atTop m)] with n hn
  have hfin : (closedUnitDiskZeros (f n)).Finite := Set.finite_of_ncard_ne_zero (by omega)
  rw [← hfin.cast_ncard_eq]
  exact Nat.cast_lt.mpr hn

end HurwitzDiskZeroBound

/-! ### 3. Analytic Jorgensen–Pedersen spectrality criterion -/

section AnalyticJorgensenPedersen

variable {d : ℕ}

/-- **Guarded Bessel Characterization (`ℝ≥0∞` form).** For a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` and `Λ ⊆ ℝ^d`, the exponential family `{expCharLp μ l : l ∈ Λ}` is
orthonormal in `L^2(μ)` if and only if
`∑' l : Λ, ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2) ≤ 1` for every `ξ`. -/
theorem orthonormal_expCharLp_iff_tsum_ennreal_le_one
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) ↔
      ∀ ξ, (∑' l : Λ, ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2)) ≤ 1 := by
  constructor
  · intro horth ξ
    have hsum := summable_norm_fourierMeasure_sq_of_orthonormal horth ξ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum, ← spectralSum_def,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (spectralSum_le_one_of_orthonormal horth ξ)
  · intro hle
    classical
    rw [orthonormal_expCharLp_iff]
    intro l₁ hl₁ l₂ hl₂ hne
    let a : Λ := ⟨l₁, hl₁⟩
    let b : Λ := ⟨l₂, hl₂⟩
    have hab : a ≠ b := fun heq ↦ hne (congrArg Subtype.val heq)
    have hpair : ∑ l ∈ ({a, b} : Finset Λ),
        ENNReal.ofReal (‖fourierMeasure μ (-l₁ + l.1)‖ ^ 2) ≤ 1 :=
      (sum_le_tsum {a, b}).trans (hle (-l₁))
    rw [Finset.sum_pair hab, show ENNReal.ofReal (‖fourierMeasure μ (-l₁ + a.1)‖ ^ 2) = 1 by
      simp [a]] at hpair
    have hb0 : ENNReal.ofReal (‖fourierMeasure μ (-l₁ + b.1)‖ ^ 2) = 0 :=
      le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hpair))
        zero_le
    have hsq : ‖fourierMeasure μ (-l₁ + l₂)‖ ^ 2 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hb0) (sq_nonneg _)
    rw [neg_add_eq_sub] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Guarded Bessel Characterization (`Summable` + `spectralSum` form).** For a Borel probability
measure `μ` on `EuclideanSpace ℝ (Fin d)` and `Λ ⊆ ℝ^d`, `{expCharLp μ l : l ∈ Λ}` is orthonormal
in `L^2(μ)` if and only if the series `l ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2` is summable and
`spectralSum μ Λ ξ ≤ 1` for every `ξ`. -/
theorem orthonormal_expCharLp_iff_summable_and_spectralSum_le_one
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) ↔
      (∀ ξ, Summable fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2) ∧
        ∀ ξ, spectralSum μ Λ ξ ≤ 1 := by
  rw [orthonormal_expCharLp_iff_tsum_ennreal_le_one]
  constructor
  · intro h
    have hsum : ∀ ξ, Summable fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 := fun ξ ↦
      (ENNReal.summable_toReal (ne_of_lt ((h ξ).trans_lt ENNReal.one_lt_top))).congr
        fun l ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    refine ⟨hsum, fun ξ ↦ ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top (h ξ)
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum ξ), ← spectralSum_def,
      ENNReal.toReal_ofReal (spectralSum_nonneg μ Λ ξ), ENNReal.toReal_one] at htr
  · rintro ⟨hsum, hQ⟩ ξ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum ξ), ← spectralSum_def,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hQ ξ)

/-- Complexified Parseval sum
`Q_{μ,Λ}^ℂ(z) = ∑' l : Λ, fourierMeasureComplex μ (z + l) * fourierMeasureComplex μ (-z - l)`
for `z : Fin d → ℂ`. -/
@[expose] def spectralSumComplex (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℂ) : ℂ :=
  ∑' l : Λ, fourierMeasureComplex μ (fun j ↦ z j + (l.1 j : ℂ)) *
    fourierMeasureComplex μ (fun j ↦ -z j - (l.1 j : ℂ))

lemma spectralSumComplex_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℂ) :
    spectralSumComplex μ Λ z =
      ∑' l : Λ, fourierMeasureComplex μ (fun j ↦ z j + (l.1 j : ℂ)) *
        fourierMeasureComplex μ (fun j ↦ -z j - (l.1 j : ℂ)) := rfl

@[simp] lemma spectralSumComplex_empty (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) : spectralSumComplex μ ∅ z = 0 := by
  simp [spectralSumComplex_def]

lemma spectralSumComplex_singleton (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (l : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    spectralSumComplex μ {l} z =
      fourierMeasureComplex μ (fun j ↦ z j + (l j : ℂ)) *
        fourierMeasureComplex μ (fun j ↦ -z j - (l j : ℂ)) := by
  rw [spectralSumComplex_def, tsum_fintype, Fintype.sum_unique]; rfl

/-- Restricting `spectralSumComplex` to real vectors `(ξ j : ℂ)` recovers
`(spectralSum μ Λ ξ : ℂ)`. -/
@[simp] theorem spectralSumComplex_ofReal (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSumComplex μ Λ (fun j ↦ (ξ j : ℂ)) = (spectralSum μ Λ ξ : ℂ) := by
  rw [spectralSumComplex_def, spectralSum_def, Complex.ofReal_tsum]
  refine tsum_congr fun l ↦ ?_
  have h1 : (fun j : Fin d ↦ (ξ j : ℂ) + (l.1 j : ℂ)) = fun j ↦ ((ξ + l.1) j : ℂ) := by
    ext j; simp
  have h2 : (fun j : Fin d ↦ -(ξ j : ℂ) - (l.1 j : ℂ)) = fun j ↦ ((-(ξ + l.1)) j : ℂ) := by
    ext j; simp; ring
  rw [h1, h2, fourierMeasureComplex_ofReal, fourierMeasureComplex_ofReal, fourierMeasure_neg,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! #### Locally uniform convergence and holomorphy of `spectralSumComplex` -/

private lemma norm_fderiv_le_of_closedBall_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E → ℂ} (hh : Differentiable ℂ h) {z₀ z : E}
    (hz : z ∈ ball z₀ 1) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w ∈ closedBall z₀ 2, ‖h w‖ ≤ M) :
    ‖fderiv ℂ h z‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : E := (‖v‖ : ℂ)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  let ψ : ℂ → ℂ := h ∘ fun t ↦ z + t • u
  have hψ_deriv : HasDerivAt ψ ((fderiv ℂ h z) u) 0 := by
    have haff : HasDerivAt (fun t : ℂ ↦ z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
    have hcomp := (hh (z + (0 : ℂ) • u)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) haff
    simpa only [zero_smul, add_zero] using hcomp
  have hψ_diff : Differentiable ℂ ψ := fun t ↦
    ((hh (z + t • u)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const u).const_add z)).differentiableAt
  have hcderiv : Complex.cderiv 1 ψ 0 = (fderiv ℂ h z) u := by
    rw [Complex.cderiv_eq_deriv isOpen_univ hψ_diff.differentiableOn one_pos (subset_univ _),
      hψ_deriv.deriv]
  have hψ_sph : ∀ t ∈ sphere (0 : ℂ) 1, ‖ψ t‖ ≤ M := fun t ht ↦ by
    refine hbound (z + t • u) ?_
    rw [mem_closedBall_iff_norm]
    calc ‖z + t • u - z₀‖ = ‖(z - z₀) + t • u‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖t • u‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + 1 := by
          rw [norm_smul, mem_sphere_zero_iff_norm.mp ht, hu_norm, mul_one]
      _ ≤ 2 := by linarith [mem_ball_iff_norm.mp hz]
  have hu_le : ‖(fderiv ℂ h z) u‖ ≤ M := by
    rw [← hcderiv]; simpa using Complex.norm_cderiv_le one_pos hψ_sph
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
  calc ‖(fderiv ℂ h z) v‖ = ‖(fderiv ℂ h z) ((‖v‖ : ℂ) • u)‖ := by rw [← hv_eq]
    _ = ‖v‖ * ‖(fderiv ℂ h z) u‖ := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
    _ ≤ M * ‖v‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu_le hv_pos.le

private lemma differentiable_of_tendstoLocallyUniformly_atTop {ι E : Type*}
    [SemilatticeSup ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {F : ι → E → ℂ} {g : E → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    (hconv : TendstoLocallyUniformly F g atTop) :
    Differentiable ℂ g := by
  classical
  intro z₀
  have hconv_cb : TendstoUniformlyOn F g atTop (closedBall z₀ 2) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
      (tendstoLocallyUniformlyOn_univ.mpr hconv)
      (closedBall z₀ 2) (subset_univ _) (isCompact_closedBall z₀ 2)
  have hcauchyF : UniformCauchySeqOn F atTop (closedBall z₀ 2) := hconv_cb.uniformCauchySeqOn
  have hcauchyF' : UniformCauchySeqOn (fun i z ↦ fderiv ℂ (F i) z) atTop (ball z₀ 1) := by
    rw [Metric.uniformCauchySeqOn_iff] at hcauchyF ⊢
    intro ε hε
    obtain ⟨N, hdist⟩ := hcauchyF (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi j hj z hz ↦ ?_⟩
    rw [dist_eq_norm, ← fderiv_sub (hF i z) (hF j z)]
    refine (norm_fderiv_le_of_closedBall_two ((hF i).sub (hF j)) hz (half_pos hε).le
      fun w hw ↦ ?_).trans_lt (half_lt_self hε)
    exact (by simpa [dist_eq_norm] using hdist i hi j hj w hw : ‖F i w - F j w‖ < ε / 2).le
  have hpt_lim : ∀ z ∈ ball z₀ 1, ∃ L : E →L[ℂ] ℂ,
      Tendsto (fun i ↦ fderiv ℂ (F i) z) atTop (𝓝 L) := fun z hz ↦
    cauchy_map_iff_exists_tendsto.mp (hcauchyF'.cauchy_map hz)
  let g' : E → (E →L[ℂ] ℂ) := fun z ↦
    if hz : z ∈ ball z₀ 1 then (hpt_lim z hz).choose else 0
  have hg'_tendsto : ∀ z ∈ ball z₀ 1, Tendsto (fun i ↦ fderiv ℂ (F i) z) atTop (𝓝 (g' z)) :=
    fun z hz ↦ by dsimp only [g']; split_ifs; exact (hpt_lim z hz).choose_spec
  have hunif_F' : TendstoUniformlyOn (fun i z ↦ fderiv ℂ (F i) z) g' atTop (ball z₀ 1) :=
    hcauchyF'.tendstoUniformlyOn_of_tendsto hg'_tendsto
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif_F'
    (fun i z _ ↦ (hF i z).hasFDerivAt)
    (fun z hz ↦ hconv_cb.tendsto_at
      (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) (ball_subset_closedBall hz)))
    (mem_ball_self one_pos)).differentiableAt

private lemma exists_finset_sum_inner_sq_lt_of_continuousOn {ι X H : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v)
    {K : Set X} (hK : IsCompact K) {u : X → H} (hu : ContinuousOn u K) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : Finset ι, ∀ t : Finset ι, Disjoint t s₀ →
      ∀ x ∈ K, ∑ i ∈ t, ‖⟪v i, u x⟫_ℂ‖ ^ 2 < ε := by
  classical
  let δ : ℝ := Real.sqrt (ε / 8)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have h2δ : 2 * δ ^ 2 = ε / 4 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hopen : ∀ y : K, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K ∩ ball y.1 r, ‖u x - u y.1‖ < δ := fun y ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hu y.1 y.2) δ hδ
    exact ⟨r, hr, fun x ⟨hxK, hxy⟩ ↦ by simpa [dist_eq_norm] using hball hxK hxy⟩
  choose rRad hrRad_pos hrRad_lt using hopen
  obtain ⟨Y, hcov⟩ := hK.elim_finite_subcover (fun y : K ↦ ball y.1 (rRad y))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrRad_pos ⟨x, hx⟩)⟩
  have htail_pt : ∀ y : K, ∃ s : Finset ι, ∀ t : Finset ι, Disjoint t s →
      ∑ i ∈ t, ‖⟪v i, u y.1⟫_ℂ‖ ^ 2 < ε / 4 := fun y ↦ by
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp
      (hv.inner_products_summable (u y.1)) (ε / 4) (by positivity)
    exact ⟨s, fun t hts ↦ by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hs t hts⟩
  choose sPt hsPt using htail_pt
  refine ⟨Y.biUnion sPt, fun t ht x hxK ↦ ?_⟩
  obtain ⟨y, hyY, hxU⟩ := mem_iUnion₂.mp (hcov hxK)
  have hty : Disjoint t (sPt y) := ht.mono_right (Finset.subset_biUnion_of_mem sPt hyY)
  have hdiff : ‖u x - u y.1‖ < δ := hrRad_lt y x ⟨hxK, hxU⟩
  have hpt_le : ∀ i : ι, ‖⟪v i, u x⟫_ℂ‖ ^ 2 ≤
      2 * ‖⟪v i, u y.1⟫_ℂ‖ ^ 2 + 2 * ‖⟪v i, u x - u y.1⟫_ℂ‖ ^ 2 := fun i ↦ by
    have htri : ‖⟪v i, u x⟫_ℂ‖ ≤ ‖⟪v i, u y.1⟫_ℂ‖ + ‖⟪v i, u x - u y.1⟫_ℂ‖ := by
      rw [show ⟪v i, u x⟫_ℂ = ⟪v i, u y.1⟫_ℂ + ⟪v i, u x - u y.1⟫_ℂ by
        rw [← inner_add_right, add_sub_cancel]]
      exact norm_add_le _ _
    have hsq1 : ‖⟪v i, u x⟫_ℂ‖ ^ 2 ≤ (‖⟪v i, u y.1⟫_ℂ‖ + ‖⟪v i, u x - u y.1⟫_ℂ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖⟪v i, u y.1⟫_ℂ‖ - ‖⟪v i, u x - u y.1⟫_ℂ‖)]
  calc ∑ i ∈ t, ‖⟪v i, u x⟫_ℂ‖ ^ 2
      ≤ ∑ i ∈ t, (2 * ‖⟪v i, u y.1⟫_ℂ‖ ^ 2 + 2 * ‖⟪v i, u x - u y.1⟫_ℂ‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hpt_le i
    _ = 2 * (∑ i ∈ t, ‖⟪v i, u y.1⟫_ℂ‖ ^ 2) + 2 * (∑ i ∈ t, ‖⟪v i, u x - u y.1⟫_ℂ‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ i ∈ t, ‖⟪v i, u y.1⟫_ℂ‖ ^ 2) + 2 * ‖u x - u y.1‖ ^ 2 := by
        linarith [hv.sum_inner_products_le (s := t) (u x - u y.1)]
    _ < 2 * (ε / 4) + 2 * δ ^ 2 := by
        linarith [hsPt y t hty, pow_lt_pow_left₀ hdiff (norm_nonneg _) two_ne_zero]
    _ < ε := by rw [h2δ]; linarith

private lemma tendstoUniformlyOn_tsum_inner_mul_inner_of_orthonormal {ι X H : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H}
    (hv : Orthonormal ℂ v) {K : Set X} (hK : IsCompact K) {u w : X → H}
    (hu : ContinuousOn u K) (hw : ContinuousOn w K) :
    TendstoUniformlyOn (fun (s : Finset ι) (x : X) ↦ ∑ i ∈ s, ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ)
      (fun x ↦ ∑' i : ι, ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ) atTop K := by
  classical
  have hterm_le : ∀ (i : ι) (x : X),
      ‖⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * ‖⟪v i, u x⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * ‖⟪v i, w x⟫_ℂ‖ ^ 2 := fun i x ↦ by
    rw [norm_mul, ← inner_conj_symm (u x) (v i), RCLike.norm_conj]
    nlinarith [sq_nonneg (‖⟪v i, u x⟫_ℂ‖ - ‖⟪v i, w x⟫_ℂ‖)]
  have hsumm : ∀ x : X, Summable fun i : ι ↦ ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ := fun x ↦
    Summable.of_norm_bounded
      (((hv.inner_products_summable (u x)).mul_left (1 / 2)).add
        ((hv.inner_products_summable (w x)).mul_left (1 / 2)))
      fun i ↦ hterm_le i x
  have hcauchy : UniformCauchySeqOn
      (fun (s : Finset ι) (x : X) ↦ ∑ i ∈ s, ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ) atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨s₁, hs₁⟩ := exists_finset_sum_inner_sq_lt_of_continuousOn hv hK hu (half_pos hε)
    obtain ⟨s₂, hs₂⟩ := exists_finset_sum_inner_sq_lt_of_continuousOn hv hK hw (half_pos hε)
    let s₀ : Finset ι := s₁ ∪ s₂
    refine ⟨s₀, fun a ha b hb x hx ↦ ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sdiff_sub_sum_sdiff]
    have hbound_disj : ∀ t : Finset ι, Disjoint t s₀ →
        ‖∑ i ∈ t, ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ‖ < ε / 2 := fun t ht ↦ by
      calc ‖∑ i ∈ t, ⟪u x, v i⟫_ℂ * ⟪v i, w x⟫_ℂ‖
          ≤ ∑ i ∈ t, ((1 / 2 : ℝ) * ‖⟪v i, u x⟫_ℂ‖ ^ 2 +
              (1 / 2 : ℝ) * ‖⟪v i, w x⟫_ℂ‖ ^ 2) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i x)
        _ = (1 / 2 : ℝ) * (∑ i ∈ t, ‖⟪v i, u x⟫_ℂ‖ ^ 2) +
              (1 / 2 : ℝ) * (∑ i ∈ t, ‖⟪v i, w x⟫_ℂ‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ < (1 / 2 : ℝ) * (ε / 2) + (1 / 2 : ℝ) * (ε / 2) := by
            linarith [hs₁ t (ht.mono_right Finset.subset_union_left) x hx,
              hs₂ t (ht.mono_right Finset.subset_union_right) x hx]
        _ = ε / 2 := by ring
    exact (norm_sub_le _ _).trans_lt
      ((add_lt_add
        (hbound_disj (a \ b) (Finset.disjoint_left.mpr fun i hi his₀ ↦
          (Finset.mem_sdiff.mp hi).2 (hb his₀)))
        (hbound_disj (b \ a) (Finset.disjoint_left.mpr fun i hi his₀ ↦
          (Finset.mem_sdiff.mp hi).2 (ha his₀)))).trans_eq
        (add_halves ε))
  exact hcauchy.tendstoUniformlyOn_of_tendsto fun x _ ↦ (hsumm x).hasSum

private lemma memLp_indicator_closedBall_of_comp {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (R : ℝ) (φ : ℂ → ℂ) (hφ_cont : Continuous φ)
    (hφ_norm : ∀ w, ‖φ w‖ = ‖w‖) (z : Fin d → ℂ) :
    MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun x ↦ φ (fourierKernel z x))) 2 μ := by
  refine MemLp.of_bound
    (((hφ_cont.comp (continuous_fourierKernel z)).measurable.indicator
      isClosed_closedBall.measurableSet).aestronglyMeasurable)
    (Real.exp (2 * Real.pi * d * ‖z‖ * R)) (ae_of_all μ fun x ↦ ?_)
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · rw [Set.indicator_of_mem hx, hφ_norm]
    exact norm_fourierKernel_le_of_mem_closedBall (norm_nonneg z)
      (mem_closedBall_zero_iff.mpr le_rfl) hx
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact Real.exp_nonneg _

private def indicatorKernelLp (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (R : ℝ) (φ : ℂ → ℂ) (hφ_cont : Continuous φ) (hφ_norm : ∀ w, ‖φ w‖ = ‖w‖)
    (z : Fin d → ℂ) : Lp ℂ 2 μ :=
  (memLp_indicator_closedBall_of_comp R φ hφ_cont hφ_norm z).toLp _

private lemma indicatorKernelLp_ae_eq (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (R : ℝ) (φ : ℂ → ℂ) (hφ_cont : Continuous φ) (hφ_norm : ∀ w, ‖φ w‖ = ‖w‖)
    (z : Fin d → ℂ) :
    (indicatorKernelLp μ R φ hφ_cont hφ_norm z : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      (closedBall 0 R).indicator (fun x ↦ φ (fourierKernel z x)) :=
  MemLp.coeFn_toLp _

private lemma continuous_indicatorKernelLp (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R) (φ : ℂ → ℂ) (hφ_cont : Continuous φ)
    (hφ_norm : ∀ w, ‖φ w‖ = ‖w‖) (hφ_sub : ∀ a b, ‖φ a - φ b‖ = ‖a - b‖) :
    Continuous (indicatorKernelLp μ R φ hφ_cont hφ_norm) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖z₀‖ + 1
  have hM : 0 ≤ M := by positivity
  let L : ℝ := Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R) *
    (μ.real Set.univ).sqrt
  have hL : 0 ≤ L := by positivity
  let δ : ℝ := min 1 (ε / (L + 1))
  refine ⟨δ, lt_min one_pos (div_pos hε (by linarith)), fun z hz ↦ ?_⟩
  rw [dist_eq_norm]
  have hzM : z ∈ closedBall 0 M := by
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' z z₀, mem_ball_iff_norm.mp hz, min_le_left 1 (ε / (L + 1))]
  have hz₀M : z₀ ∈ closedBall 0 M := by rw [mem_closedBall_zero_iff]; dsimp only [M]; linarith
  let C₀ : ℝ := Real.exp (2 * Real.pi * d * M * R) * (2 * Real.pi * d * R) * ‖z - z₀‖
  have hC₀ : 0 ≤ C₀ := by positivity
  have hae : ∀ᵐ x ∂μ, ‖(↑(indicatorKernelLp μ R φ hφ_cont hφ_norm z -
      indicatorKernelLp μ R φ hφ_cont hφ_norm z₀) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ C₀ := by
    filter_upwards [Lp.coeFn_sub (indicatorKernelLp μ R φ hφ_cont hφ_norm z)
        (indicatorKernelLp μ R φ hφ_cont hφ_norm z₀),
      indicatorKernelLp_ae_eq μ R φ hφ_cont hφ_norm z,
      indicatorKernelLp_ae_eq μ R φ hφ_cont hφ_norm z₀] with x hsub hx₁ hx₂
    rw [Pi.sub_apply] at hsub; rw [hsub, hx₁, hx₂]
    by_cases hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, hφ_sub]
      exact norm_fourierKernel_sub_le_of_mem_closedBall hR hM hzM hz₀M hxB
    · simp [Set.indicator_of_notMem hxB, hC₀]
  have hLp : ‖indicatorKernelLp μ R φ hφ_cont hφ_norm z -
      indicatorKernelLp μ R φ hφ_cont hφ_norm z₀‖ ≤ C₀ * (μ.real Set.univ).sqrt := by
    rw [Lp.norm_def]
    have he := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hae
    have hfin : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C₀ ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
        ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono hfin he).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hC₀, Real.sqrt_eq_rpow, one_div, Measure.real_def, mul_comm]
  calc ‖indicatorKernelLp μ R φ hφ_cont hφ_norm z -
        indicatorKernelLp μ R φ hφ_cont hφ_norm z₀‖
      ≤ L * ‖z - z₀‖ := hLp.trans_eq (by dsimp only [C₀, L]; ring)
    _ ≤ L * (ε / (L + 1)) :=
        mul_le_mul_of_nonneg_left ((mem_ball_iff_norm.mp hz).le.trans (min_le_right 1 _)) hL
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- Under bounded support and exponential orthonormality, the finite partial sums of
`spectralSumComplex μ Λ` converge locally uniformly on `Fin d → ℂ` to `spectralSumComplex μ Λ`. -/
theorem tendstoLocallyUniformly_spectralSumComplex
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : Bornology.IsBounded (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    TendstoLocallyUniformly
      (fun (s : Finset Λ) (z : Fin d → ℂ) ↦
        ∑ l ∈ s, fourierMeasureComplex μ (fun j ↦ z j + (l.1 j : ℂ)) *
          fourierMeasureComplex μ (fun j ↦ -z j - (l.1 j : ℂ)))
      (spectralSumComplex μ Λ) atTop := by
  obtain ⟨R, hR, hB⟩ := exists_nonneg_closedBall_compl_eq_zero_of_isBounded_support hsupp
  rw [← tendstoLocallyUniformlyOn_univ,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  let u : (Fin d → ℂ) → Lp ℂ 2 μ :=
    indicatorKernelLp μ R star continuous_star norm_star
  let w : (Fin d → ℂ) → Lp ℂ 2 μ := fun z ↦
    indicatorKernelLp μ R id continuous_id (fun _ ↦ rfl) (-z)
  have hu : ContinuousOn u K :=
    (continuous_indicatorKernelLp μ hR star continuous_star norm_star
      fun a b ↦ by rw [← star_sub, norm_star]).continuousOn
  have hw : ContinuousOn w K :=
    ((continuous_indicatorKernelLp μ hR id continuous_id (fun _ ↦ rfl)
      fun _ _ ↦ rfl).comp continuous_neg).continuousOn
  have hunif := tendstoUniformlyOn_tsum_inner_mul_inner_of_orthonormal horth hK hu hw
  have hB_ae : closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∈ ae μ := mem_ae_iff.mpr hB
  have hterm : ∀ (l : Λ) (z : Fin d → ℂ),
      ⟪u z, expCharLp μ l.1⟫_ℂ * ⟪expCharLp μ l.1, w z⟫_ℂ =
        fourierMeasureComplex μ (fun j ↦ z j + (l.1 j : ℂ)) *
          fourierMeasureComplex μ (fun j ↦ -z j - (l.1 j : ℂ)) := fun l z ↦ by
    congr 1
    · rw [L2.inner_def, fourierMeasureComplex_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_ae, indicatorKernelLp_ae_eq μ R star continuous_star norm_star z,
        expCharLp_ae_eq μ l.1] with x hxB hu_x hl_x
      rw [hu_x, hl_x, RCLike.inner_apply, mul_comm, Set.indicator_of_mem hxB, ← Complex.star_def,
        star_star, fourierKernel, expChar_def, euclidean_inner_cast_eq_sum, ← Complex.exp_add]
      congr 1; rw [← mul_add]; congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [L2.inner_def, fourierMeasureComplex_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_ae, indicatorKernelLp_ae_eq μ R id continuous_id (fun _ ↦ rfl) (-z),
        expCharLp_ae_eq μ l.1] with x hxB hw_x hl_x
      rw [hw_x, hl_x, RCLike.inner_apply, mul_comm, Set.indicator_of_mem hxB, id_eq,
        ← Complex.star_def, star_expChar, fourierKernel, expChar_def, inner_neg_left,
        Complex.ofReal_neg, euclidean_inner_cast_eq_sum, ← Complex.exp_add]
      congr 1; rw [← mul_add]; congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hfun_eq : (fun x : Fin d → ℂ ↦ ∑' l : Λ, ⟪u x, expCharLp μ l.1⟫_ℂ * ⟪expCharLp μ l.1, w x⟫_ℂ)
      = spectralSumComplex μ Λ := by
    ext z; rw [spectralSumComplex_def]; exact tsum_congr fun l ↦ hterm l z
  rw [← hfun_eq]
  simpa only [hterm] using hunif

/-- If a finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` has bounded support and
`{expCharLp μ l : l ∈ Λ}` is orthonormal in `L^2(μ)`, then `spectralSumComplex μ Λ` is entire
(`Differentiable ℂ` on `Fin d → ℂ`). -/
theorem differentiable_spectralSumComplex {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    Differentiable ℂ (spectralSumComplex μ Λ) := by
  refine differentiable_of_tendstoLocallyUniformly_atTop (fun s ↦ ?_)
    (tendstoLocallyUniformly_spectralSumComplex hsupp horth)
  refine Differentiable.fun_sum fun l _ ↦ ?_
  have h1 : Differentiable ℂ (fun z : Fin d → ℂ ↦ fun j : Fin d ↦ z j + (l.1 j : ℂ)) :=
    differentiable_pi.mpr fun j ↦ (differentiable_apply j).add (differentiable_const _)
  have h2 : Differentiable ℂ (fun z : Fin d → ℂ ↦ fun j : Fin d ↦ -z j - (l.1 j : ℂ)) :=
    differentiable_pi.mpr fun j ↦ (differentiable_apply j).neg.sub (differentiable_const _)
  exact ((differentiable_fourierMeasureComplex hsupp).comp h1).mul
    ((differentiable_fourierMeasureComplex hsupp).comp h2)

/-- Compact-support specialization of `differentiable_spectralSumComplex`. -/
theorem differentiable_spectralSumComplex_of_isCompact {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hsupp : IsCompact (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    Differentiable ℂ (spectralSumComplex μ Λ) :=
  differentiable_spectralSumComplex hsupp.isBounded horth

/-- **Analytic Jorgensen–Pedersen Criterion.** Let `μ` be a Borel probability measure on
`EuclideanSpace ℝ (Fin d)` with bounded support and let `{expCharLp μ l : l ∈ Λ}` be orthonormal
in `L^2(μ)`. If `spectralSum μ Λ ξ = 1` on a nonempty open subset `U ⊆ EuclideanSpace ℝ (Fin d)`,
then `(μ, Λ)` is a spectral pair. -/
theorem isSpectralPair_of_spectralSum_eq_one_on_isOpen
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : Bornology.IsBounded (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (hQ : ∀ ξ ∈ U, spectralSum μ Λ ξ = 1) :
    IsSpectralPair μ Λ := by
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  let φ : ℂ → ℂ := fun t ↦
    spectralSumComplex μ Λ (fun j ↦ (ξ₀ j : ℂ) + t * ((ξ j - ξ₀ j : ℝ) : ℂ)) - 1
  have hφ_diff : Differentiable ℂ φ := by
    have hline : Differentiable ℂ
        (fun t : ℂ ↦ fun j : Fin d ↦ (ξ₀ j : ℂ) + t * ((ξ j - ξ₀ j : ℝ) : ℂ)) :=
      differentiable_pi.mpr fun _ ↦
        (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    exact ((differentiable_spectralSumComplex hsupp horth).comp hline).sub (differentiable_const 1)
  have hφA : AnalyticOnNhd ℂ φ Set.univ := hφ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), φ t = 0 := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Eventually.of_forall fun _ ↦ by simp [Nat.cast_add_one_ne_zero]⟩
    have hsmall : ∀ᶠ n : ℕ in atTop, (1 / (n + 1 : ℝ)) * ‖ξ - ξ₀‖ < δ := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ‖ξ - ξ₀‖) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖ξ - ξ₀‖
      exact (tendsto_order.mp h0).2 δ hδ
    refine htend.frequently ((hsmall.mono fun n hn ↦ ?_).frequently)
    let r : ℝ := 1 / (n + 1 : ℝ)
    let ξr : EuclideanSpace ℝ (Fin d) := ξ₀ + r • (ξ - ξ₀)
    have hξr_mem : ξr ∈ U := hball <| by
      rw [mem_ball_iff_norm, show ξr - ξ₀ = r • (ξ - ξ₀) by simp [ξr], norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact hn
    have hcoord : (fun j : Fin d ↦ (ξ₀ j : ℂ) + (r : ℂ) * ((ξ j - ξ₀ j : ℝ) : ℂ)) =
        fun j : Fin d ↦ (ξr j : ℂ) := by ext j; simp [ξr]
    change spectralSumComplex μ Λ (fun j ↦ (ξ₀ j : ℂ) + (r : ℂ) * ((ξ j - ξ₀ j : ℝ) : ℂ)) - 1 = 0
    rw [hcoord, spectralSumComplex_ofReal, hQ ξr hξr_mem, Complex.ofReal_one, sub_self]
  have hzero : φ 1 = 0 := hφA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (0 : ℂ)) hfreq (mem_univ (1 : ℂ))
  have h1 : (fun j : Fin d ↦ (ξ₀ j : ℂ) + (1 : ℂ) * ((ξ j - ξ₀ j : ℝ) : ℂ)) =
      fun j : Fin d ↦ (ξ j : ℂ) := by ext j; push_cast; ring
  dsimp only [φ] at hzero
  rw [h1, spectralSumComplex_ofReal, sub_eq_zero] at hzero
  exact Complex.ofReal_injective hzero

/-- Compact-support specialization of `isSpectralPair_of_spectralSum_eq_one_on_isOpen`. -/
theorem isSpectralPair_of_spectralSum_eq_one_on_isOpen_of_isCompact
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (hQ : ∀ ξ ∈ U, spectralSum μ Λ ξ = 1) :
    IsSpectralPair μ Λ :=
  isSpectralPair_of_spectralSum_eq_one_on_isOpen hsupp.isBounded horth hU hne hQ

/-- For any spectral pair `(μ, Λ)` where `μ` has bounded support, the entire complexified Parseval
sum `spectralSumComplex μ Λ` is identically equal to `1` on all of `Fin d → ℂ`. -/
theorem spectralSumComplex_eq_one_of_isSpectralPair
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : Bornology.IsBounded (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hspec : IsSpectralPair μ Λ) (z : Fin d → ℂ) :
    spectralSumComplex μ Λ z = 1 := by
  have := hspec.isProbabilityMeasure
  have horth := hspec.orthonormal
  have hQ := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hspec
  let ψ : ℂ → ℂ := fun t ↦
    spectralSumComplex μ Λ (fun j ↦ ((z j).re : ℂ) + t * ((z j).im : ℂ)) - 1
  have hψ_diff : Differentiable ℂ ψ := by
    have hline : Differentiable ℂ
        (fun t : ℂ ↦ fun j : Fin d ↦ ((z j).re : ℂ) + t * ((z j).im : ℂ)) :=
      differentiable_pi.mpr fun _ ↦
        (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    exact ((differentiable_spectralSumComplex hsupp horth).comp hline).sub (differentiable_const 1)
  have hψA : AnalyticOnNhd ℂ ψ Set.univ := hψ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), ψ t = 0 := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Eventually.of_forall fun _ ↦ by simp [Nat.cast_add_one_ne_zero]⟩
    refine htend.frequently ((Eventually.of_forall fun n ↦ ?_).frequently)
    let r : ℝ := 1 / (n + 1 : ℝ)
    let ξr : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (z j).re + r * (z j).im
    have hcoord : (fun j : Fin d ↦ ((z j).re : ℂ) + (r : ℂ) * ((z j).im : ℂ)) =
        fun j : Fin d ↦ (ξr j : ℂ) := by ext j; simp [ξr]
    change spectralSumComplex μ Λ (fun j ↦ ((z j).re : ℂ) + (r : ℂ) * ((z j).im : ℂ)) - 1 = 0
    rw [hcoord, spectralSumComplex_ofReal, hQ ξr, Complex.ofReal_one, sub_self]
  have h0 : ψ Complex.I = 0 := hψA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) hfreq (mem_univ Complex.I)
  have hI : (fun j : Fin d ↦ ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ)) = z := by
    ext j; rw [mul_comm, Complex.re_add_im]
  dsimp only [ψ] at h0
  rwa [hI, sub_eq_zero] at h0

end AnalyticJorgensenPedersen

/-! ### 4. Benchmark witnesses and hypothesis-sharpness counterexamples -/

section Benchmarks

variable {d : ℕ}

/-- Positive Dirac witness: `Measure.dirac x` has compact (hence bounded) support. -/
theorem isCompact_support_dirac (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (Measure.support (Measure.dirac x)) :=
  (isCompact_singleton (x := x)).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_singleton (by simp))

/-- Positive Dirac witness for `fourierMeasureComplex`. -/
theorem fourierMeasureComplex_dirac_zero (z : Fin d → ℂ) :
    fourierMeasureComplex (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) z = 1 := by
  simp [fourierMeasureComplex_dirac]

/-- Positive continuous intended-domain witness: Lebesgue measure restricted to `unitCubeIcc d` has
compact support contained in `unitCubeIcc d`. -/
theorem isCompact_support_volume_restrict_unitCube (d : ℕ) :
    IsCompact (Measure.support (volume.restrict (unitCubeIcc d))) :=
  (isCompact_unitCubeIcc d).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed (isClosed_unitCubeIcc d)
      (ae_restrict_mem (measurableSet_unitCubeIcc d)))

/-- Positive continuous intended-domain witness: for `volume.restrict (unitCubeIcc d)` and the
integer lattice `Set.range zLatticeVec`, `spectralSumComplex` is entire and identically `1` on
`Fin d → ℂ`. -/
theorem spectralSumComplex_restrict_unitCube_eq_one (d : ℕ) (z : Fin d → ℂ) :
    spectralSumComplex (volume.restrict (unitCubeIcc d)) (Set.range (zLatticeVec (d := d))) z = 1 :=
  spectralSumComplex_eq_one_of_isSpectralPair
    (isCompact_support_volume_restrict_unitCube d).isBounded
    (isSpectralPair_restrict_unitCube d) z

/-- Sharpness witness for `eq_zero_of_tendsto_ncard_closedUnitDiskZeros`: entire functions
`f n z = z - 1 / (n + 2)` converge uniformly on every compact set to `g z = z ≠ 0`, while each
`f n` has `(closedUnitDiskZeros (f n)).ncard = 1`, showing that bounded positive zero counts in
the closed unit disk do not force the limit to vanish. -/
theorem exists_tendstoUniformlyOn_ncard_closedUnitDiskZeros_eq_one_ne_zero :
    ∃ (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ n, Differentiable ℂ (f n)) ∧
      (∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn f g atTop K) ∧
      (∀ n, (closedUnitDiskZeros (f n)).ncard = 1) ∧
      g ≠ 0 := by
  refine ⟨fun n z ↦ z - (1 / (n + 2 : ℂ)), id,
    fun _ ↦ differentiable_id.sub (differentiable_const _), ?_, ?_,
    fun h0 ↦ one_ne_zero (congrFun h0 1)⟩
  · intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      simpa [add_assoc, one_add_one_eq_two] using
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn z _
    rw [dist_eq_norm, show id z - (z - 1 / (n + 2 : ℂ)) = 1 / (n + 2 : ℂ) by dsimp [id]; ring,
      one_div, norm_inv, ← Nat.cast_ofNat, ← Nat.cast_add, Complex.norm_natCast,
      Nat.cast_add, Nat.cast_ofNat, ← one_div]
    exact hn
  · intro n
    have hz_eq : closedUnitDiskZeros (fun z : ℂ ↦ z - 1 / (n + 2 : ℂ)) = {1 / (n + 2 : ℂ)} := by
      ext z
      simp only [mem_closedUnitDiskZeros_iff, sub_eq_zero, mem_singleton_iff,
        and_iff_right_iff_imp]
      rintro rfl
      rw [mem_closedBall_zero_iff, one_div, norm_inv, ← Nat.cast_ofNat, ← Nat.cast_add,
        Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; omega)
    rw [hz_eq, Set.ncard_singleton]

section NontrivialDimension

variable [NeZero d]

/-- Sharpness witness for the `Summable` guard in
`orthonormal_expCharLp_iff_summable_and_spectralSum_le_one`: for `μ = Measure.dirac 0` and
`Λ = Set.univ` in dimension `d ≥ 1`, real `tsum` totalization gives
`spectralSum μ Set.univ ξ = 0 ≤ 1` for every `ξ`, yet `{expCharLp μ l : l ∈ Set.univ}` is not
orthonormal. -/
theorem spectralSum_dirac_univ_eq_zero_and_not_orthonormal :
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      spectralSum (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) Set.univ ξ = 0) ∧
    ¬ Orthonormal ℂ
      (fun l : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ↦
        expCharLp (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) l.1) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  have : Infinite (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Set.infinite_coe_iff]; exact Set.infinite_univ_iff.mpr inferInstance
  refine ⟨fun ξ ↦ ?_, fun horth ↦ ?_⟩
  · rw [spectralSum_def]
    have hconst : (fun l : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ↦
        ‖fourierMeasure μ (ξ + l.1)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext l; rw [fourierMeasure_dirac, norm_expChar, one_pow]
    rw [hconst]
    exact tsum_eq_zero_of_not_summable fun hsum ↦ one_ne_zero
      (tendsto_nhds_unique
        (f := fun _ : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ↦ (1 : ℝ))
        (l := cofinite) tendsto_const_nhds hsum.tendsto_cofinite_zero)
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h; simp [e₀] at h0
    have h0 := (orthonormal_expCharLp_iff μ Set.univ).mp horth 0 trivial e₀ trivial hne
    rw [fourierMeasure_dirac, sub_zero, expChar_zero_right] at h0
    exact one_ne_zero h0

/-- Sharpness witness for `IsOpen U` in `isSpectralPair_of_spectralSum_eq_one_on_isOpen`: in
dimension `d ≥ 1`, `volume.restrict (unitCubeIcc d)` has compact support, `{expCharLp _ 0}` is
orthonormal, and `spectralSum _ {0} 0 = 1` on the nonempty non-open set `U = {0}`, yet
`(volume.restrict (unitCubeIcc d), {0})` is not a spectral pair. -/
theorem not_isSpectralPair_restrict_unitCube_singleton_zero :
    Orthonormal ℂ
      (fun l : ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) ↦
        expCharLp (volume.restrict (unitCubeIcc d)) l.1) ∧
    spectralSum (volume.restrict (unitCubeIcc d)) {0} 0 = 1 ∧
    ¬ IsSpectralPair (volume.restrict (unitCubeIcc d)) {0} := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCubeIcc d)
  have hprob : IsProbabilityMeasure μ := (isSpectralPair_restrict_unitCube d).isProbabilityMeasure
  refine ⟨?_, ?_, ?_⟩
  · rw [orthonormal_expCharLp_iff]
    intro l₁ hl₁ l₂ hl₂ hne
    rw [mem_singleton_iff] at hl₁ hl₂
    exact absurd (hl₁.trans hl₂.symm) hne
  · rw [spectralSum_singleton, add_zero, fourierMeasure_zero_eq_one, norm_one, one_pow]
  · intro hspec
    let e₀ : EuclideanSpace ℝ (Fin d) := zLatticeVec (Pi.single (0 : Fin d) (1 : ℤ))
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h
      simp [e₀] at h0
    have horth_Z := (isSpectralPair_restrict_unitCube d).orthonormal
    have hzero_e₀ : fourierMeasure μ e₀ = 0 := by
      have h := (orthonormal_expCharLp_iff μ (Set.range (zLatticeVec (d := d)))).mp horth_Z
        0 ⟨0, by simp⟩ e₀ ⟨Pi.single 0 1, rfl⟩ he₀_ne.symm
      simpa using h
    have hQ := (isSpectralPair_iff_spectralSum_eq_one μ {0}).mp hspec e₀
    rw [spectralSum_singleton, add_zero, hzero_e₀, norm_zero, zero_pow two_ne_zero] at hQ
    norm_num at hQ

end NontrivialDimension

end Benchmarks

end MeasureTheory
