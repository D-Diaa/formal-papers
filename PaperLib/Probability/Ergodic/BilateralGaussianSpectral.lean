module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Ergodic.BilateralBernoulli
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.GaussianMixing
import PaperLib.Dynamics.Ergodic.NaturalExtension
import PaperLib.Dynamics.NilfactorGowers.HostKraCube
import PaperLib.Probability.Ergodic.GaussianSpectral
import PaperLib.Probability.Ergodic.StationaryProcess
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Bilateral Stationary Gaussian Systems, Spectral Weak Mixing, and Quadrant Bounds

This module (in `namespace PaperLib.ProbabilityTheory`) constructs bilateral (`ℤ`-indexed)
stationary centered Gaussian processes from any finite Borel spectral measure `σ` on
`AddCircle (2 * Real.pi)` using `ProbabilityTheory.gaussianProcessLaw`, proves ergodicity and weak
mixing of the bilateral coordinate shift `MeasureTheory.bilateralCoordShift ℝ` whenever
`NullSingletonClass σ` holds, establishes the negative-correlation bivariate Gaussian quadrant
bound, packages a universe-polymorphic weakly mixing half-space realization, and exhibits concrete
positive and negative witnesses under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.spectralCosKernel`: real cosine covariance kernel
  `(s, t) ↦ ∫ θ, (fourier (s - t) θ).re ∂σ` on `ℤ × ℤ`.
* `PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw`: canonical bilateral centered Gaussian
  probability measure on `ℤ → ℝ` with covariance kernel `spectralCosKernel σ`.

## Main results

* `PaperLib.ProbabilityTheory.spectralCosKernel_def`,
  `PaperLib.ProbabilityTheory.spectralCosKernel_apply`,
  `PaperLib.ProbabilityTheory.spectralCosKernel_diag`,
  `PaperLib.ProbabilityTheory.spectralCosKernel_symm`,
  `PaperLib.ProbabilityTheory.spectralCosKernel_add`,
  `PaperLib.ProbabilityTheory.spectralCosKernel_shift`,
  `PaperLib.ProbabilityTheory.isCovarianceKernel_spectralCosKernel`.
* `PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw_def`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureSpectralCosGaussianProcessLaw`.
* `PaperLib.ProbabilityTheory.measurePreserving_bilateralCoordShift_gaussianProcessLaw`,
  `PaperLib.ProbabilityTheory.ergodic_bilateralCoordShift_gaussianProcessLaw`,
  `PaperLib.ProbabilityTheory.isWeaklyMixing_bilateralCoordShift_gaussianProcessLaw`.
* `PaperLib.ProbabilityTheory.gaussianReal_prod_quadrant_le_of_cov_le_neg`,
  `PaperLib.ProbabilityTheory.exists_isWeaklyMixing_gaussian_halfSpace_of_nullSingletonClass`.
* `PaperLib.ProbabilityTheory.exists_nontrivial_bilateralCoordShift_isWeaklyMixing_gaussian`,
  `PaperLib.ProbabilityTheory.not_isWeaklyMixing_bilateralCoordShift_dirac_zero`.

## References

* G. Maruyama, *The harmonic analysis of stationary stochastic processes*, Mem. Fac. Sci. Kyūsyū
  Univ. Ser. A **4** (1949), 45–106.
* I. P. Cornfeld, S. V. Fomin, and Ya. G. Sinaĭ, *Ergodic Theory*, Grundlehren Math. Wiss. **245**,
  Springer-Verlag, New York, 1982, Chapter 14.
* R. Zelada, *Failure of Khintchine-type results along the polynomial image of $\mathrm{IP}_0$
  sets*, Discrete Contin. Dyn. Syst. **44** (2024), no. 5, 1475–1494.
-/

public section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

local instance instBilateralGaussianTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Spectral cosine kernel and bilateral Gaussian process law -/

section SpectralKernel

/-- The real cosine covariance kernel `(s, t) ↦ ∫ θ, Re(e^{i(s - t)θ}) ∂σ` on `ℤ × ℤ`
associated with a Borel measure `σ` on `AddCircle (2 * Real.pi)`. -/
noncomputable def spectralCosKernel (σ : Measure (AddCircle (2 * Real.pi))) (s t : ℤ) : ℝ :=
  ∫ θ : AddCircle (2 * Real.pi), (fourier (s - t) θ).re ∂σ

/-- Unapplied definitional expansion of `PaperLib.ProbabilityTheory.spectralCosKernel`. -/
theorem spectralCosKernel_def (σ : Measure (AddCircle (2 * Real.pi))) :
    spectralCosKernel σ = fun s t : ℤ ↦
      ∫ θ : AddCircle (2 * Real.pi), (fourier (s - t) θ).re ∂σ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.spectralCosKernel`. -/
theorem spectralCosKernel_apply (σ : Measure (AddCircle (2 * Real.pi))) (s t : ℤ) :
    spectralCosKernel σ s t =
      ∫ θ : AddCircle (2 * Real.pi), (fourier (s - t) θ).re ∂σ := by rfl

/-- Diagonal evaluation of `PaperLib.ProbabilityTheory.spectralCosKernel` gives total mass
`σ.real univ`. -/
@[simp]
theorem spectralCosKernel_diag (σ : Measure (AddCircle (2 * Real.pi))) (t : ℤ) :
    spectralCosKernel σ t t = σ.real Set.univ := by
  simp [spectralCosKernel_apply]

/-- Symmetry of `PaperLib.ProbabilityTheory.spectralCosKernel`. -/
theorem spectralCosKernel_symm (σ : Measure (AddCircle (2 * Real.pi))) (s t : ℤ) :
    spectralCosKernel σ s t = spectralCosKernel σ t s := by
  simp only [spectralCosKernel_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [show t - s = -(s - t) by ring, fourier_neg, Complex.conj_re]

/-- Shift invariance of `PaperLib.ProbabilityTheory.spectralCosKernel` under arbitrary
`ℤ`-translations. -/
theorem spectralCosKernel_add (σ : Measure (AddCircle (2 * Real.pi))) (s t k : ℤ) :
    spectralCosKernel σ (s + k) (t + k) = spectralCosKernel σ s t := by
  simp [spectralCosKernel_apply, add_sub_add_right_eq_sub]

/-- Unit shift invariance of `PaperLib.ProbabilityTheory.spectralCosKernel`. -/
@[simp]
theorem spectralCosKernel_shift (σ : Measure (AddCircle (2 * Real.pi))) (s t : ℤ) :
    spectralCosKernel σ (s + 1) (t + 1) = spectralCosKernel σ s t :=
  spectralCosKernel_add σ s t 1

private lemma fourier_sub_eq_mul_conj_freq {T : ℝ} (i j : ℤ) (θ : AddCircle T) :
    fourier (i - j) θ = fourier i θ * starRingEnd ℂ (fourier j θ) := by
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

private lemma norm_fourier_eq_one {T : ℝ} (n : ℤ) (θ : AddCircle T) :
    ‖fourier n θ‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- For every finite Borel measure `σ` on `AddCircle (2 * Real.pi)`, `spectralCosKernel σ` is
a positive-semidefinite covariance kernel on `ℤ`. -/
theorem isCovarianceKernel_spectralCosKernel
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] :
    IsCovarianceKernel (spectralCosKernel σ) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using (spectralCosKernel_symm σ i j).symm) fun v ↦ ?_
  have hint : ∀ i j : I,
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ (fourier ((i : ℤ) - j) θ).re) σ :=
    fun i j ↦ Complex.reCLM.integrable_comp <|
      Integrable.of_bound (fourier ((i : ℤ) - j)).continuous.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ ↦ (norm_fourier_eq_one _ θ).le)
  have hpoint : ∀ θ : AddCircle (2 * Real.pi),
      ∑ i : I, ∑ j : I, v i * v j * (fourier ((i : ℤ) - j) θ).re =
        ‖∑ i : I, (v i : ℂ) * fourier (i : ℤ) θ‖ ^ 2 := fun θ ↦ by
    let z : ℂ := ∑ i : I, (v i : ℂ) * fourier (i : ℤ) θ
    have hmul : z * starRingEnd ℂ z =
        ∑ i : I, ∑ j : I, ((v i * v j : ℝ) : ℂ) * fourier ((i : ℤ) - j) θ := by
      simp only [z, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourier_sub_eq_mul_conj_freq]
      push_cast; ring
    have hre : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hre, hmul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_ofReal_mul]
  have hquad : star v ⬝ᵥ ((Matrix.of fun i j : I ↦ spectralCosKernel σ i j) *ᵥ v) =
      ∫ θ : AddCircle (2 * Real.pi), ‖∑ i : I, (v i : ℂ) * fourier (i : ℤ) θ‖ ^ 2 ∂σ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    have hsum_int :
        (∑ i : I, ∑ j : I, v i * (spectralCosKernel σ i j * v j)) =
          ∑ i : I, ∑ j : I,
            ∫ θ : AddCircle (2 * Real.pi), v i * v j * (fourier ((i : ℤ) - j) θ).re ∂σ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show v i * (spectralCosKernel σ i j * v j) = (v i * v j) * spectralCosKernel σ i j by
        ring, spectralCosKernel_apply, ← integral_const_mul]
    rw [hsum_int]
    have hswap :
        (∑ i : I, ∑ j : I,
            ∫ θ : AddCircle (2 * Real.pi), v i * v j * (fourier ((i : ℤ) - j) θ).re ∂σ) =
          ∫ θ : AddCircle (2 * Real.pi),
            (∑ i : I, ∑ j : I, v i * v j * (fourier ((i : ℤ) - j) θ).re) ∂σ := by
      have hinner : ∀ i : I,
          (∑ j : I,
            ∫ θ : AddCircle (2 * Real.pi), v i * v j * (fourier ((i : ℤ) - j) θ).re ∂σ) =
            ∫ θ : AddCircle (2 * Real.pi),
              (∑ j : I, v i * v j * (fourier ((i : ℤ) - j) θ).re) ∂σ := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _).symm
      simp_rw [hinner]
      exact (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _).symm
    rw [hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hquad]
  exact integral_nonneg fun θ ↦ sq_nonneg _

/-- The canonical bilateral (`ℤ`-indexed) centered Gaussian probability measure on `ℤ → ℝ`
with covariance kernel `PaperLib.ProbabilityTheory.spectralCosKernel σ`. -/
noncomputable def spectralCosGaussianProcessLaw
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] : Measure (ℤ → ℝ) :=
  gaussianProcessLaw 0 (spectralCosKernel σ) (isCovarianceKernel_spectralCosKernel σ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw`. -/
theorem spectralCosGaussianProcessLaw_def
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] :
    spectralCosGaussianProcessLaw σ =
      gaussianProcessLaw 0 (spectralCosKernel σ) (isCovarianceKernel_spectralCosKernel σ) := by rfl

/-- `PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw σ` is a probability measure. -/
instance instIsProbabilityMeasureSpectralCosGaussianProcessLaw
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] :
    IsProbabilityMeasure (spectralCosGaussianProcessLaw σ) := by
  rw [spectralCosGaussianProcessLaw_def]
  infer_instance

private lemma isGaussianProcess_eval_spectralCosKernel
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] :
    IsGaussianProcess (fun t (ω : ℤ → ℝ) ↦ ω t) (spectralCosGaussianProcessLaw σ) := by
  rw [spectralCosGaussianProcessLaw_def]
  exact isGaussianProcess_eval_gaussianProcessLaw 0 (spectralCosKernel σ)
    (isCovarianceKernel_spectralCosKernel σ)

private lemma integral_eval_spectralCosKernel
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] (t : ℤ) :
    ∫ ω : ℤ → ℝ, ω t ∂spectralCosGaussianProcessLaw σ = 0 := by
  rw [spectralCosGaussianProcessLaw_def, integral_eval_gaussianProcessLaw]; rfl

private lemma covariance_eval_spectralCosKernel
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] (s t : ℤ) :
    cov[fun ω : ℤ → ℝ ↦ ω s, fun ω : ℤ → ℝ ↦ ω t; spectralCosGaussianProcessLaw σ] =
      spectralCosKernel σ s t := by
  rw [spectralCosGaussianProcessLaw_def, covariance_eval_gaussianProcessLaw]

end SpectralKernel

/-! ### 2. Shift invariance, ergodicity, and weak mixing of the bilateral shift -/

section ShiftDynamics

/-- The bilateral coordinate shift `MeasureTheory.bilateralCoordShift ℝ` preserves
`PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw σ`. -/
theorem measurePreserving_bilateralCoordShift_gaussianProcessLaw
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] :
    MeasurePreserving (MeasureTheory.bilateralCoordShift ℝ)
      (spectralCosGaussianProcessLaw σ)
      (spectralCosGaussianProcessLaw σ) := by
  refine ⟨MeasureTheory.measurable_bilateralCoordShift, ?_⟩
  let μ := spectralCosGaussianProcessLaw σ
  have hgauss_shift : IsGaussianProcess (fun t (ω : ℤ → ℝ) ↦ ω (t + 1)) μ :=
    (isGaussianProcess_eval_spectralCosKernel σ).comp_right (· + 1)
  have hm : ∀ t : ℤ, ∫ ω : ℤ → ℝ, ω (t + 1) ∂μ = (0 : ℤ → ℝ) t := fun t ↦
    integral_eval_spectralCosKernel σ (t + 1)
  have hcov : ∀ s t : ℤ,
      cov[fun ω : ℤ → ℝ ↦ ω (s + 1), fun ω : ℤ → ℝ ↦ ω (t + 1); μ] =
        spectralCosKernel σ s t := fun s t ↦
    (covariance_eval_spectralCosKernel σ (s + 1) (t + 1)).trans (spectralCosKernel_shift σ s t)
  obtain ⟨hK', hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun t ↦ measurable_pi_apply (t + 1)) hgauss_shift hm hcov
  have heq : gaussianProcessLaw 0 (spectralCosKernel σ) hK' = μ := by
    dsimp only [μ]
    rw [spectralCosGaussianProcessLaw_def]
  exact hmap.trans heq

/-- When `σ` has no atoms (`NullSingletonClass σ`), the bilateral coordinate shift
`MeasureTheory.bilateralCoordShift ℝ` is ergodic on
`PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw σ`. -/
theorem ergodic_bilateralCoordShift_gaussianProcessLaw
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    Ergodic (MeasureTheory.bilateralCoordShift ℝ) (spectralCosGaussianProcessLaw σ) := by
  let μ : Measure (ℤ → ℝ) := spectralCosGaussianProcessLaw σ
  let T := MeasureTheory.bilateralCoordShift ℝ
  let S := TauCeti.Probability.shift (Unit → ℝ)
  let Y : ℕ → (ℤ → ℝ) → (Unit → ℝ) := fun n ω _ ↦ ω n
  let ψ : (ℤ → ℝ) → (ℕ → (Unit → ℝ)) := fun ω n _ ↦ ω n
  have hT_mp : MeasurePreserving T μ μ :=
    measurePreserving_bilateralCoordShift_gaussianProcessLaw σ
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply (n : ℤ)
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr hY_meas
  have hgauss_id := isGaussianProcess_eval_spectralCosKernel σ
  have hY_gauss : IsGaussianProcess Y μ :=
    (hgauss_id.comp_right (Nat.cast : ℕ → ℤ)).comp_left
      (fun _ ↦ ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
  have hY_stat : IsStationaryProcess Y μ := by
    rw [isStationaryProcess_iff_forall_map_processShift_eq fun n ↦ (hY_meas n).aemeasurable]
    intro m
    have hcomp : TauCeti.Probability.processShift Y m = ψ ∘ (T^[m]) := by
      ext ω n u
      rw [TauCeti.Probability.processShift_apply, Function.comp_apply]
      change ω ((m + n : ℕ) : ℤ) = (T^[m] ω) (n : ℤ)
      rw [MeasureTheory.bilateralCoordShift_iterate_apply]
      congr 1; push_cast; ring
    rw [hcomp, ← Measure.map_map hψ_meas (hT_mp.iterate m).measurable,
      (hT_mp.iterate m).map_eq]
    rfl
  have hY_sg : IsStationaryGaussianProcess Y μ :=
    isStationaryGaussianProcess_iff.mpr ⟨hY_gauss, hY_stat⟩
  let ν : (Unit → ℝ) → Measure (AddCircle (2 * Real.pi)) :=
    fun v ↦ ENNReal.ofReal (v () ^ 2) • σ
  have hν_spec : HasSpectralMeasureFamily Y μ ν := by
    rw [hasSpectralMeasureFamily_iff]
    intro v
    have hfin : IsFiniteMeasure (ν v) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ Set.univ)⟩
    have hlp : ∀ n : ℕ, MemLp (fun ω : ℤ → ℝ ↦ ∑ i : Unit, v i * Y n ω i) 2 μ := fun n ↦ by
      have h_eval : MemLp (fun ω : ℤ → ℝ ↦ ω (n : ℤ)) 2 μ :=
        (hgauss_id.hasGaussianLaw_eval (n : ℤ)).memLp_two
      simpa [Y] using h_eval.const_mul (v ())
    refine hasScalarSpectralMeasure_iff.mpr ⟨hfin, hlp, fun k ↦ ?_⟩
    have hcov_eq : cov[fun ω ↦ ∑ i : Unit, v i * Y k ω i,
        fun ω ↦ ∑ i : Unit, v i * Y 0 ω i; μ] =
        v () ^ 2 * spectralCosKernel σ (k : ℤ) 0 := by
      simp only [Fintype.sum_unique, Y, covariance_const_mul_left, covariance_const_mul_right]
      rw [covariance_eval_spectralCosKernel, ← mul_assoc, ← sq]; rfl
    rw [hcov_eq, spectralCosKernel_apply, sub_zero, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hν_atom : ∀ v : Unit → ℝ, NullSingletonClass (ν v) := fun v ↦
    ⟨fun θ₀ ↦ by simp [ν, measure_singleton θ₀]⟩
  have hS_wm : MeasureTheory.IsWeaklyMixing S (TauCeti.Probability.pathLaw μ Y) :=
    hY_sg.isWeaklyMixing_shift_of_forall_nullSingletonClass hν_spec hν_atom
  have hS_erg : Ergodic S (μ.map ψ) := by
    simpa [TauCeti.Probability.pathLaw_def] using hS_wm.ergodic
  have hnat : MeasureTheory.IsMeasurePreservingNaturalExtension μ (μ.map ψ) T.toEquiv S ψ :=
    { measurable_T := MeasureTheory.measurable_bilateralCoordShift
      measurable_T_symm := MeasureTheory.measurable_bilateralCoordShift_symm
      measurable_proj := hψ_meas
      surjective_proj := fun y ↦
        ⟨fun k ↦ if 0 ≤ k then y k.toNat () else 0, by
          ext n u; simp [ψ]⟩
      semiconj := fun ω ↦ by
        ext n u
        simp only [ψ, S, TauCeti.Probability.shift_apply, MeasurableEquiv.coe_toEquiv, T,
          MeasureTheory.bilateralCoordShift_apply]
        congr 1
      sigma_eq := by
        refine le_antisymm ?_ ?_
        · change MeasurableSpace.pi ≤ _
          refine iSup_le fun k ↦ ?_
          by_cases hk : 0 ≤ k
          · have hcomp : (fun ω : ℤ → ℝ ↦ ω k) =
                (fun y : ℕ → (Unit → ℝ) ↦ y k.toNat ()) ∘
                  (fun ω ↦ ψ (((T.toEquiv.symm)^[0]) ω)) := by
              ext ω; simp [ψ, Int.toNat_of_nonneg hk]
            have hle : MeasurableSpace.comap (fun ω : ℤ → ℝ ↦ ω k) Real.measurableSpace ≤
                MeasurableSpace.comap (fun ω ↦ ψ (((T.toEquiv.symm)^[0]) ω)) inferInstance := by
              rw [hcomp, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono
                (Measurable.comap_le (f := fun y : ℕ → (Unit → ℝ) ↦ y k.toNat ()) (by fun_prop))
            exact hle.trans (le_iSup (fun m : ℕ ↦
              MeasurableSpace.comap (fun ω ↦ ψ (((T.toEquiv.symm)^[m]) ω)) inferInstance) 0)
          · let m : ℕ := (-k).toNat
            have hm_eq : (0 : ℤ) - (m : ℤ) = k := by
              have hk' : 0 ≤ -k := by omega
              rw [show (m : ℤ) = -k from Int.toNat_of_nonneg hk']; ring
            have hcomp : (fun ω : ℤ → ℝ ↦ ω k) =
                (fun y : ℕ → (Unit → ℝ) ↦ y 0 ()) ∘
                  (fun ω ↦ ψ (((T.toEquiv.symm)^[m]) ω)) := by
              ext ω
              simp only [Function.comp_apply, ψ]
              change ω k = (((T.symm)^[m]) ω) (0 : ℕ)
              rw [MeasureTheory.bilateralCoordShift_symm_iterate_apply, Nat.cast_zero, hm_eq]
            have hle : MeasurableSpace.comap (fun ω : ℤ → ℝ ↦ ω k) Real.measurableSpace ≤
                MeasurableSpace.comap (fun ω ↦ ψ (((T.toEquiv.symm)^[m]) ω)) inferInstance := by
              rw [hcomp, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono
                (Measurable.comap_le (f := fun y : ℕ → (Unit → ℝ) ↦ y 0 ()) (by fun_prop))
            exact hle.trans (le_iSup (fun r : ℕ ↦
              MeasurableSpace.comap (fun ω ↦ ψ (((T.toEquiv.symm)^[r]) ω)) inferInstance) m)
        · exact iSup_le fun m ↦
            (hψ_meas.comp (MeasureTheory.measurable_bilateralCoordShift_symm.iterate m)).comap_le
      measurePreserving_T := hT_mp
      measurePreserving_proj := ⟨hψ_meas, rfl⟩ }
  exact hnat.ergodic_of_factor hS_erg

private lemma bilateralCoordShift_zpow_apply (m : ℤ) (ω : ℤ → ℝ) (k : ℤ) :
    ((MeasureTheory.bilateralCoordShift ℝ).toEquiv ^ m) ω k = ω (k + m) := by
  cases m with
  | ofNat n =>
    simp [Equiv.Perm.coe_pow, MeasureTheory.bilateralCoordShift_iterate_apply]
  | negSucc n =>
    simp only [Int.negSucc_eq]
    change (((MeasureTheory.bilateralCoordShift ℝ).symm)^[n + 1] ω) k = _
    rw [MeasureTheory.bilateralCoordShift_symm_iterate_apply]
    congr 1

/-- When `σ` has no atoms (`NullSingletonClass σ`), the bilateral coordinate shift
`MeasureTheory.bilateralCoordShift ℝ` is weakly mixing on
`PaperLib.ProbabilityTheory.spectralCosGaussianProcessLaw σ`. -/
theorem isWeaklyMixing_bilateralCoordShift_gaussianProcessLaw
    (σ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    MeasureTheory.IsWeaklyMixing (MeasureTheory.bilateralCoordShift ℝ)
      (spectralCosGaussianProcessLaw σ) := by
  let μ : Measure (ℤ → ℝ) := spectralCosGaussianProcessLaw σ
  let T := MeasureTheory.bilateralCoordShift ℝ
  have hT_mp : MeasurePreserving T μ μ :=
    measurePreserving_bilateralCoordShift_gaussianProcessLaw σ
  have hT_erg : Ergodic T μ :=
    ergodic_bilateralCoordShift_gaussianProcessLaw σ
  let e : (ℤ → ℝ) ≃ᵐ (Multiplicative ℤ → ℝ) :=
    { toFun := fun ω g ↦ ω g.toAdd
      invFun := fun x k ↦ x (Multiplicative.ofAdd k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun g ↦ measurable_pi_apply g.toAdd
      measurable_invFun := Measurable.of_eval fun k ↦ measurable_pi_apply (Multiplicative.ofAdd k) }
  let ν : Measure (Multiplicative ℤ → ℝ) := μ.map e
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have he : MeasurePreserving e μ ν := ⟨e.measurable, rfl⟩
  let g₀ : Multiplicative ℤ := Multiplicative.ofAdd (-1 : ℤ)
  let shiftG : Multiplicative ℤ → (Multiplicative ℤ → ℝ) → (Multiplicative ℤ → ℝ) :=
    fun g x h ↦ x (g⁻¹ * h)
  have hconj_zpow : ∀ m : ℤ,
      shiftG (g₀ ^ m) = e ∘ ⇑(T.toEquiv ^ m) ∘ e.symm := fun m ↦ by
    ext x h
    simp only [shiftG, Function.comp_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    change x ((g₀ ^ m)⁻¹ * h) = (T.toEquiv ^ m) (fun k ↦ x (Multiplicative.ofAdd k)) h.toAdd
    rw [bilateralCoordShift_zpow_apply]
    have hpow : (g₀ ^ m)⁻¹ * h = Multiplicative.ofAdd (h.toAdd + m) := by
      rw [← _root_.zpow_neg]
      change Multiplicative.ofAdd (-m • (-1 : ℤ) + h.toAdd) = _
      congr 1; simp; ring
    rw [hpow]
  have hgen : ∀ g : Multiplicative ℤ, g = g₀ ^ (-g.toAdd) := fun g ↦ by
    apply Multiplicative.toAdd.injective
    simp [g₀]
  have hstat : ∀ g : Multiplicative ℤ, MeasurePreserving (shiftG g) ν ν := fun g ↦ by
    rw [hgen g, hconj_zpow (-g.toAdd)]
    have hmp_m : MeasurePreserving (⇑(T.toEquiv ^ (-g.toAdd))) μ μ :=
      MeasureTheory.measurePreserving_zpow_of_measurableEquiv hT_mp (-g.toAdd)
    exact (he.comp hmp_m).comp (he.symm e)
  have hgauss_mul : IsGaussianProcess (fun (g : Multiplicative ℤ) (ω : ℤ → ℝ) ↦ ω g.toAdd) μ :=
    (isGaussianProcess_eval_spectralCosKernel σ).comp_right Multiplicative.toAdd
  have hgauss : ∀ F : Finset (Multiplicative ℤ),
      HasGaussianLaw (fun (x : Multiplicative ℤ → ℝ) (g : F) ↦ x g) ν := fun F ↦ by
    have hlaw_μ := hgauss_mul.hasGaussianLaw F
    refine ⟨(Measurable.of_eval fun g ↦ measurable_pi_apply g.1).aemeasurable, ?_⟩
    have hmap : ν.map (fun (x : Multiplicative ℤ → ℝ) (g : F) ↦ x g) =
        μ.map (fun (ω : ℤ → ℝ) (g : F) ↦ ω g.1.toAdd) := by
      dsimp only [ν]
      rw [Measure.map_map (Measurable.of_eval fun g : F ↦ measurable_pi_apply g.1) e.measurable]
      rfl
    rw [hmap]
    exact hlaw_μ.isGaussian_map
  have hmean : ∀ g : Multiplicative ℤ, ∫ x, x g ∂ν = 0 := fun g ↦ by
    rw [integral_map e.measurable.aemeasurable (measurable_pi_apply g).aestronglyMeasurable]
    exact integral_eval_spectralCosKernel σ g.toAdd
  have hS_erg : Ergodic (shiftG g₀) ν := by
    have hS_eq : shiftG g₀ = e ∘ T ∘ e.symm := by simpa using hconj_zpow 1
    rw [hS_eq]
    exact he.ergodic_of_ergodic_semiconj hT_erg
      ((e.measurable.comp T.measurable).comp e.symm.measurable)
      fun ω ↦ by simp [Function.comp_apply]
  have herg : ∀ E : Set (Multiplicative ℤ → ℝ), MeasurableSet E →
      (∀ g, shiftG g ⁻¹' E =ᵐ[ν] E) → ν E = 0 ∨ ν Eᶜ = 0 := fun E hE hE_inv ↦ by
    have hle : E ≤ᵐ[ν] shiftG g₀ ⁻¹' E :=
      Filter.Eventually.mono (eventuallyEqSet_iff.mp (hE_inv g₀)) fun x hx hmem ↦ hx.mpr hmem
    rcases hS_erg.ae_empty_or_univ_of_ae_le_preimage hE.nullMeasurableSet hle with h0 | h1
    · left; exact ae_eq_empty.mp h0
    · right; exact ae_eq_univ.mp h1
  have hwm_prod := PaperLib.MeasureTheory.gaussian_weaklyMixing_of_ergodic ν hstat hgauss hmean herg
  have hprod_erg : Ergodic (Prod.map T T) (μ.prod μ) := by
    refine Ergodic.of_preimage_eq (hT_mp.prod hT_mp) fun E₀ hE₀ hE₀_inv ↦ ?_
    let eProd := e.prodCongr e
    have heProd : MeasurePreserving eProd (μ.prod μ) (ν.prod ν) := he.prod he
    let E : Set ((Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ)) := eProd.symm ⁻¹' E₀
    have hE_meas : MeasurableSet E := eProd.symm.measurable hE₀
    have hS0_eq : Prod.map (shiftG g₀) (shiftG g₀) = eProd ∘ Prod.map T T ∘ eProd.symm := by
      have hS_eq : shiftG g₀ = e ∘ T ∘ e.symm := by simpa using hconj_zpow 1
      rw [hS_eq]
      ext p h <;> rfl
    have hE_g0 : (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
        (shiftG g₀ p.1, shiftG g₀ p.2)) ⁻¹' E = E := by
      change (Prod.map (shiftG g₀) (shiftG g₀)) ⁻¹' (eProd.symm ⁻¹' E₀) = eProd.symm ⁻¹' E₀
      rw [hS0_eq, Set.preimage_comp, Set.preimage_comp]
      have hpre : eProd ⁻¹' (eProd.symm ⁻¹' E₀) = E₀ := by ext p; simp
      rw [hpre, hE₀_inv]
    have hE_pow : ∀ m : ℤ,
        (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
          (shiftG (g₀ ^ m) p.1, shiftG (g₀ ^ m) p.2)) ⁻¹' E = E := by
      have hmul_act : ∀ (a b : Multiplicative ℤ) (x : Multiplicative ℤ → ℝ),
          shiftG (a * b) x = shiftG a (shiftG b x) := fun a b x ↦ by
        ext h; simp [shiftG, mul_assoc]
      have hE_inv1 : (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
          (shiftG g₀⁻¹ p.1, shiftG g₀⁻¹ p.2)) ⁻¹' E = E := by
        ext p
        have hmem := Set.ext_iff.mp hE_g0 (shiftG g₀⁻¹ p.1, shiftG g₀⁻¹ p.2)
        have hid : ∀ x : Multiplicative ℤ → ℝ, shiftG g₀ (shiftG g₀⁻¹ x) = x := fun x ↦ by
          rw [← hmul_act, mul_inv_cancel]; simp [shiftG]
        simpa [hid] using hmem.symm
      intro m
      induction m using Int.induction_on with
      | zero => simp [shiftG]
      | succ k ih =>
        rw [_root_.zpow_add, zpow_one]
        have hstep : (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
            (shiftG (g₀ ^ (k : ℤ) * g₀) p.1, shiftG (g₀ ^ (k : ℤ) * g₀) p.2)) =
            (fun p ↦ (shiftG (g₀ ^ (k : ℤ)) p.1, shiftG (g₀ ^ (k : ℤ)) p.2)) ∘
              (fun p ↦ (shiftG g₀ p.1, shiftG g₀ p.2)) := by
          ext p <;> simp [hmul_act]
        rw [hstep, Set.preimage_comp, ih, hE_g0]
      | pred k ih =>
        rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one]
        have hstep : (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
            (shiftG (g₀ ^ (-k : ℤ) * g₀⁻¹) p.1, shiftG (g₀ ^ (-k : ℤ) * g₀⁻¹) p.2)) =
            (fun p ↦ (shiftG (g₀ ^ (-k : ℤ)) p.1, shiftG (g₀ ^ (-k : ℤ)) p.2)) ∘
              (fun p ↦ (shiftG g₀⁻¹ p.1, shiftG g₀⁻¹ p.2)) := by
          ext p <;> simp [hmul_act]
        rw [hstep, Set.preimage_comp, ih, hE_inv1]
    have hE_all : ∀ g : Multiplicative ℤ,
        (fun p : (Multiplicative ℤ → ℝ) × (Multiplicative ℤ → ℝ) ↦
          (fun h ↦ p.1 (g⁻¹ * h), fun h ↦ p.2 (g⁻¹ * h))) ⁻¹' E =ᵐ[ν.prod ν] E := fun g ↦ by
      have hg := hE_pow (-g.toAdd)
      rw [← hgen g] at hg
      dsimp only [shiftG] at hg
      rw [hg]
    rcases hwm_prod E hE_meas hE_all with h0 | h1
    · have hμ0 : (μ.prod μ) E₀ = 0 := by
        rw [show E₀ = eProd ⁻¹' E from by ext p; simp [E],
          heProd.measure_preimage hE_meas.nullMeasurableSet, h0]
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hμ0)))
    · have hμc0 : (μ.prod μ) E₀ᶜ = 0 := by
        rw [show E₀ᶜ = eProd ⁻¹' Eᶜ from by ext p; simp [E],
          heProd.measure_preimage hE_meas.compl.nullMeasurableSet, h1]
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hμc0))
  exact hT_mp.isWeaklyMixing_iff_ergodic_prod_self.mpr hprod_erg

end ShiftDynamics

/-! ### 3. Negative-correlation bivariate Gaussian quadrant bound and half-space witness -/

section QuadrantBound

private lemma gaussianReal_std_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hneg : γ.map (fun x ↦ -x) = γ := by
    have hlaw : HasLaw (-id : ℝ → ℝ) (gaussianReal (-0) 1) γ :=
      gaussianReal_neg ⟨aemeasurable_id, Measure.map_id⟩
    have heq : (fun x : ℝ ↦ -x) = -id := rfl
    rw [heq, hlaw.map_eq]
    simp [γ]
  have hIic_eq : γ (Set.Iic 0) = γ (Set.Ici 0) := by
    calc γ (Set.Iic 0)
        = (γ.map (fun x ↦ -x)) (Set.Iic 0) := by rw [hneg]
      _ = γ ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) := Measure.map_apply measurable_neg measurableSet_Iic
      _ = γ (Set.Ici 0) := by
        congr 1; ext x; simp
  have h0 : γ {(0 : ℝ)} = 0 := by
    have _ : NullSingletonClass γ := nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    exact measure_singleton (0 : ℝ)
  have hunion : γ (Set.Iic 0) + γ (Set.Ici 0) = 1 := by
    rw [← measure_union_add_inter (Set.Iic 0) measurableSet_Ici]
    have hU : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iic_union_Ici
    have hI : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {(0 : ℝ)} := by ext x; simp [le_antisymm_iff]
    rw [hU, hI, h0, add_zero, measure_univ]
  have hreal_union : γ.real (Set.Iic 0) + γ.real (Set.Ici 0) = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top γ _) (measure_ne_top γ _),
      hunion, ENNReal.toReal_one]
  have hreal_eq : γ.real (Set.Iic 0) = γ.real (Set.Ici 0) := by
    rw [Measure.real, Measure.real, hIic_eq]
  linarith

private lemma gaussianReal_std_tail_slab_pos {c : ℝ} (hc : 0 < c) :
    0 < (gaussianReal 0 1).real (Set.Ici 1) * (gaussianReal 0 1).real (Set.Ico 0 c) := by
  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
    gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hpos_left : 0 < (gaussianReal 0 1).real (Set.Ici (1 : ℝ)) := by
    have hne : (gaussianReal 0 1) (Set.Ici (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have hv0 := hac h0
      rw [Real.volume_Ici] at hv0
      exact ENNReal.top_ne_zero hv0
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hpos_right : 0 < (gaussianReal 0 1).real (Set.Ico (0 : ℝ) c) := by
    have hne : (gaussianReal 0 1) (Set.Ico (0 : ℝ) c) ≠ 0 := fun h0 ↦ by
      have hv0 := hac h0
      rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_eq_zero] at hv0
      linarith
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  exact mul_pos hpos_left hpos_right

/-- If `(X, Y)` is jointly Gaussian with zero means, unit variances, and covariance
`cov[X, Y; P] ≤ -c` (`0 < c`), then `P.real {ω | 0 ≤ X ω ∧ 0 ≤ Y ω}` is bounded strictly below
`1 / 4` by an explicit positive product of standard normal tail/slab measures. -/
theorem gaussianReal_prod_quadrant_le_of_cov_le_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω (i : Fin 2) ↦ ![X ω, Y ω] i) P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0)
    (hvX : Var[X; P] = 1) (hvY : Var[Y; P] = 1)
    {c : ℝ} (hc : 0 < c) (hcov : cov[X, Y; P] ≤ -c) :
    P.real {ω | 0 ≤ X ω ∧ 0 ≤ Y ω} ≤
      1 / 4 - (gaussianReal 0 1).real (Set.Ici 1) * (gaussianReal 0 1).real (Set.Ico 0 c) ∧
    0 < (gaussianReal 0 1).real (Set.Ici 1) * (gaussianReal 0 1).real (Set.Ico 0 c) := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hX_gauss : HasGaussianLaw X P := by simpa [L0] using hXY.map_fun L0
  have hY_gauss : HasGaussianLaw Y P := by simpa [L1] using hXY.map_fun L1
  have hX_lp : MemLp X 2 P := hX_gauss.memLp_two
  have hY_lp : MemLp Y 2 P := hY_gauss.memLp_two
  let ρ : ℝ := cov[X, Y; P]
  have hcs : |ρ| ^ 2 ≤ Var[X; P] * Var[Y; P] := by
    let Z : Bool → Ω → ℝ := fun b ω ↦ if b then X ω else Y ω
    have hK : IsCovarianceKernel (fun a b : Bool ↦ cov[Z a, Z b; P]) :=
      isCovarianceKernel_covariance P fun b ↦ by cases b <;> simpa [Z]
    simpa [Z, ρ, covariance_self hX_lp.aemeasurable, covariance_self hY_lp.aemeasurable] using
      hK.sq_le_mul_diag true false
  rw [hvX, hvY, mul_one, sq_abs] at hcs
  have hρ_le : ρ ≤ -c := hcov
  have hρ_neg : ρ < 0 := lt_of_le_of_lt hρ_le (neg_lt_zero.mpr hc)
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ρ])
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ
  let γ : Measure ℝ := gaussianReal 0 1
  have _ : IsGaussian γ := inferInstance
  have hγ_lp : MemLp (id : ℝ → ℝ) 2 γ := IsGaussian.memLp_two_id
  have hγ_mean : ∫ x : ℝ, x ∂γ = 0 := integral_id_gaussianReal
  have hγ_var : Var[id; γ] = 1 := by simp [γ]
  let eLp : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  let Φ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ eLp (fun i ↦ ![X ω, Y ω] i)
  let Ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ eLp (fun i ↦ ![p.1, ρ * p.1 + s * p.2] i)
  have hΦ_meas : AEMeasurable Φ P :=
    eLp.continuous.measurable.comp_aemeasurable hXY.aemeasurable
  let hΨ_lin : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eLp.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
        | 1 => ρ • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΨ_eq : Ψ = hΨ_lin := by
    ext p i
    fin_cases i <;> simp [Ψ, hΨ_lin, eLp]
  have hΨ_gauss : HasGaussianLaw Ψ (γ.prod γ) := by
    rw [hΨ_eq]
    have hprod_gauss : IsGaussian (γ.prod γ) := inferInstance
    exact hprod_gauss.hasGaussianLaw_id.map_fun hΨ_lin
  have hΦ_gauss : HasGaussianLaw Φ P := hXY.map_fun eLp.toContinuousLinearMap
  have _ : IsGaussian (P.map Φ) := hΦ_gauss.isGaussian_map
  have _ : IsGaussian ((γ.prod γ).map Ψ) := hΨ_gauss.isGaussian_map
  have hLaw_eq : P.map Φ = (γ.prod γ).map Ψ := by
    apply IsGaussian.ext
    · have h1 : (P.map Φ)[id] = 0 := by
        rw [integral_map hΦ_meas continuous_id.aestronglyMeasurable]
        simp only [id_eq]
        change ∫ ω : Ω, eLp (fun i ↦ ![X ω, Y ω] i) ∂P = 0
        rw [ContinuousLinearEquiv.integral_comp_comm]
        rw [show (0 : EuclideanSpace ℝ (Fin 2)) = eLp 0 by simp]
        congr 1; ext i
        rw [eval_integral (fun j : Fin 2 ↦ by
          fin_cases j <;> simp [hX_lp.integrable, hY_lp.integrable])]
        fin_cases i <;> simp [hmX, hmY]
      have h2 : ((γ.prod γ).map Ψ)[id] = 0 := by
        rw [integral_map hΨ_gauss.aemeasurable continuous_id.aestronglyMeasurable]
        simp only [id_eq]
        change ∫ p : ℝ × ℝ, eLp (fun i ↦ ![p.1, ρ * p.1 + s * p.2] i) ∂(γ.prod γ) = 0
        rw [ContinuousLinearEquiv.integral_comp_comm]
        rw [show (0 : EuclideanSpace ℝ (Fin 2)) = eLp 0 by simp]
        congr 1; ext i
        have hf1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (γ.prod γ) :=
          hγ_lp.comp_measurePreserving measurePreserving_fst
        have hf2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (γ.prod γ) :=
          hγ_lp.comp_measurePreserving measurePreserving_snd
        have h1_int : Integrable (fun p : ℝ × ℝ ↦ p.1) (γ.prod γ) := hf1.integrable (by norm_num)
        have h2_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (γ.prod γ) := hf2.integrable (by norm_num)
        have hlin_int : Integrable (fun p : ℝ × ℝ ↦ ρ * p.1 + s * p.2) (γ.prod γ) :=
          (h1_int.const_mul ρ).add (h2_int.const_mul s)
        rw [eval_integral (fun j : Fin 2 ↦ by fin_cases j <;> simp [h1_int, hlin_int])]
        have hfst_mean : ∫ p : ℝ × ℝ, p.1 ∂(γ.prod γ) = 0 := by
          have h := integral_map measurable_fst.aemeasurable
            (measurable_id' (α := ℝ)).aestronglyMeasurable (μ := γ.prod γ)
          rw [measurePreserving_fst.map_eq] at h
          exact h.symm.trans hγ_mean
        have hsnd_mean : ∫ p : ℝ × ℝ, p.2 ∂(γ.prod γ) = 0 := by
          have h := integral_map measurable_snd.aemeasurable
            (measurable_id' (α := ℝ)).aestronglyMeasurable (μ := γ.prod γ)
          rw [measurePreserving_snd.map_eq] at h
          exact h.symm.trans hγ_mean
        fin_cases i
        · simp only [Pi.zero_apply]
          exact hfst_mean
        · simp only [Pi.zero_apply]
          change ∫ p : ℝ × ℝ, (ρ * p.1 + s * p.2) ∂(γ.prod γ) = 0
          rw [integral_add (h1_int.const_mul ρ) (h2_int.const_mul s),
            integral_const_mul, integral_const_mul, hfst_mean, hsnd_mean,
            mul_zero, mul_zero, zero_add]
      rw [h1, h2]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) hΦ_meas,
        covariance_map (by fun_prop) (by fun_prop) hΨ_gauss.aemeasurable]
      have hproj_Φ (k : Fin 2) :
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k, u⟫) ∘
            Φ = fun ω ↦ ![X ω, Y ω] k := by
        ext ω; simp [Φ, eLp, PiLp.inner_apply]
      have hproj_Ψ (k : Fin 2) :
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k, u⟫) ∘
            Ψ = fun p : ℝ × ℝ ↦ ![p.1, ρ * p.1 + s * p.2] k := by
        ext p; simp [Ψ, eLp, PiLp.inner_apply]
      rw [hproj_Φ i, hproj_Φ j, hproj_Ψ i, hproj_Ψ j]
      have hf1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (γ.prod γ) :=
        hγ_lp.comp_measurePreserving measurePreserving_fst
      have hf2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (γ.prod γ) :=
        hγ_lp.comp_measurePreserving measurePreserving_snd
      have hcov_fst_snd : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; γ.prod γ] = 0 :=
        covariance_fst_snd_prod hγ_lp hγ_lp
      have hvar_fst : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.1; γ.prod γ] = 1 := by
        have hlaw_fst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) γ (γ.prod γ) :=
          ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
        simpa using (hlaw_fst.covariance_fun_comp aemeasurable_id aemeasurable_id).trans
          ((covariance_self hγ_lp.aemeasurable).trans hγ_var)
      have hvar_snd : cov[fun p : ℝ × ℝ ↦ p.2, fun p : ℝ × ℝ ↦ p.2; γ.prod γ] = 1 := by
        have hlaw_snd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) γ (γ.prod γ) :=
          ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
        simpa using (hlaw_snd.covariance_fun_comp aemeasurable_id aemeasurable_id).trans
          ((covariance_self hγ_lp.aemeasurable).trans hγ_var)
      fin_cases i <;> fin_cases j
      · change cov[X, X; P] = cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.1; γ.prod γ]
        rw [covariance_self hX_lp.aemeasurable, hvX, hvar_fst]
      · change cov[X, Y; P] =
            cov[fun p : ℝ × ℝ ↦ p.1, (fun p ↦ ρ * p.1) + (fun p ↦ s * p.2); γ.prod γ]
        rw [covariance_add_right hf1 (hf1.const_mul ρ) (hf2.const_mul s),
          covariance_const_mul_right, covariance_const_mul_right, hvar_fst, hcov_fst_snd]
        ring
      · change cov[Y, X; P] =
            cov[(fun p ↦ ρ * p.1) + (fun p ↦ s * p.2), fun p : ℝ × ℝ ↦ p.1; γ.prod γ]
        rw [covariance_add_left (hf1.const_mul ρ) (hf2.const_mul s) hf1,
          covariance_const_mul_left, covariance_const_mul_left, hvar_fst,
          covariance_comm (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ p.1), hcov_fst_snd,
          covariance_comm Y X]
        ring
      · change cov[Y, Y; P] =
            cov[(fun p ↦ ρ * p.1) + (fun p ↦ s * p.2),
              (fun p ↦ ρ * p.1) + (fun p ↦ s * p.2); γ.prod γ]
        rw [covariance_add_left (hf1.const_mul ρ) (hf2.const_mul s)
            ((hf1.const_mul ρ).add (hf2.const_mul s)),
          covariance_add_right (hf1.const_mul ρ) (hf1.const_mul ρ) (hf2.const_mul s),
          covariance_add_right (hf2.const_mul s) (hf1.const_mul ρ) (hf2.const_mul s),
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_const_mul_left, covariance_const_mul_right,
          hvar_fst, hcov_fst_snd,
          covariance_comm (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ p.1), hcov_fst_snd, hvar_snd,
          covariance_self hY_lp.aemeasurable]
        calc Var[Y; P] = 1 := hvY
          _ = ρ * (ρ * 1) + ρ * (s * 0) + (s * (ρ * 0) + s * (s * 1)) := by
              nlinarith [hs_sq]
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u | 0 ≤ eLp.symm u 0 ∧ 0 ≤ eLp.symm u 1}
  have hQ_meas : MeasurableSet Q :=
    ((measurable_pi_apply 0).comp eLp.symm.continuous.measurable measurableSet_Ici).inter
      ((measurable_pi_apply 1).comp eLp.symm.continuous.measurable measurableSet_Ici)
  have hP_eq_prod :
      P.real {ω | 0 ≤ X ω ∧ 0 ≤ Y ω} =
        (γ.prod γ).real {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ ρ * p.1 + s * p.2} := by
    have h1 : Φ ⁻¹' Q = {ω | 0 ≤ X ω ∧ 0 ≤ Y ω} := by ext ω; simp [Q, Φ]
    have h2 : Ψ ⁻¹' Q = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ ρ * p.1 + s * p.2} := by ext p; simp [Q, Ψ]
    rw [← h1, ← h2]
    have hm1 := Measure.map_apply_of_aemeasurable hΦ_meas hQ_meas
    have hm2 := Measure.map_apply_of_aemeasurable hΨ_gauss.aemeasurable hQ_meas
    have heq := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ (m Q).toReal) hLaw_eq
    simpa [Measure.real, hm1, hm2] using heq
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ ρ * p.1 + s * p.2}
  let R₀ : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ico (0 : ℝ) c
  have hB_sub : B ⊆ R₀ := Set.prod_mono (Set.Ici_subset_Ici.mpr zero_le_one)
    (fun z hz ↦ hz.1)
  have hE_sub : E ⊆ ({0} ×ˢ Set.univ) ∪ (R₀ \ B) := by
    rintro ⟨x, z⟩ ⟨hx, hxz⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · left; simp
    · right
      have hz_nn : 0 ≤ z := by
        by_contra hz_neg
        have hz_lt : z < 0 := not_le.mp hz_neg
        have h1 : ρ * x < 0 := mul_neg_of_neg_of_pos hρ_neg hx_pos
        have h2 : s * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_nn hz_lt.le
        linarith
      refine ⟨⟨hx, hz_nn⟩, fun hB ↦ ?_⟩
      rcases hB with ⟨hx1, hz0, hzc⟩
      have hx1' : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx1
      have h1 : ρ * x ≤ -c := by nlinarith
      have h2 : s * z < c := lt_of_le_of_lt (mul_le_of_le_one_left hz0 hs_le) hzc
      linarith
  have h0_null : (γ.prod γ) ({(0 : ℝ)} ×ˢ Set.univ) = 0 := by
    have _ : NullSingletonClass γ := nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    rw [Measure.prod_prod, measure_singleton (0 : ℝ), zero_mul]
  have hE_le_real : (γ.prod γ).real E ≤ (γ.prod γ).real (R₀ \ B) := by
    have hE_le : (γ.prod γ) E ≤ (γ.prod γ) (R₀ \ B) := by
      calc (γ.prod γ) E
          ≤ (γ.prod γ) (({(0 : ℝ)} ×ˢ Set.univ) ∪ (R₀ \ B)) := measure_mono hE_sub
        _ ≤ (γ.prod γ) ({(0 : ℝ)} ×ˢ Set.univ) + (γ.prod γ) (R₀ \ B) := measure_union_le _ _
        _ = (γ.prod γ) (R₀ \ B) := by rw [h0_null, zero_add]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hE_le
  have hR₀_real : (γ.prod γ).real R₀ = 1 / 4 := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real,
      gaussianReal_std_Ici_zero]
    norm_num
  have hB_meas : MeasurableSet B := measurableSet_Ici.prod measurableSet_Ico
  have hsdiff : (γ.prod γ).real (R₀ \ B) = (γ.prod γ).real R₀ - (γ.prod γ).real B :=
    measureReal_sdiff hB_sub hB_meas
  have hB_real : (γ.prod γ).real B = γ.real (Set.Ici 1) * γ.real (Set.Ico 0 c) := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  refine ⟨?_, gaussianReal_std_tail_slab_pos hc⟩
  rw [hP_eq_prod]
  exact hE_le_real.trans_eq (by rw [hsdiff, hR₀_real, hB_real])

private lemma spectralCosGaussianProcessLaw_halfSpace_real
    (σ : Measure (AddCircle (2 * Real.pi))) [IsProbabilityMeasure σ] :
    (spectralCosGaussianProcessLaw σ).real {ω : ℤ → ℝ | 0 ≤ ω 0} = 1 / 2 := by
  let μ₀ := spectralCosGaussianProcessLaw σ
  have h0 : μ₀.map (fun ω : ℤ → ℝ ↦ ω 0) = gaussianReal 0 1 := by
    simp [μ₀, spectralCosGaussianProcessLaw_def, spectralCosKernel_diag]
  have hm0 := Measure.map_apply (μ := μ₀) (measurable_pi_apply (0 : ℤ))
    (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
  have heq := congrArg (fun m : Measure ℝ ↦ (m (Set.Ici (0 : ℝ))).toReal) h0
  have hpre : (fun ω : ℤ → ℝ ↦ ω 0) ⁻¹' Set.Ici (0 : ℝ) = {ω : ℤ → ℝ | 0 ≤ ω 0} := rfl
  have hreal : μ₀.real {ω : ℤ → ℝ | 0 ≤ ω 0} = (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [Measure.real, Measure.real, ← hpre, ← hm0]
    exact heq
  exact hreal.trans gaussianReal_std_Ici_zero

/-- For every atomless probability measure `σ` on `AddCircle (2 * Real.pi)` and every universe `u`,
there exists a weakly mixing invertible probability-preserving system `(X, μ, T)` (`X : Type u`)
and a measurable set `A` with `μ.real A = 1 / 2` exhibiting a uniform negative correlation gap
`ε > 0` at all Fourier lags `m : ℤ` with `∫ θ, (fourier m θ).re ∂σ ≤ -1 / 4`. -/
theorem exists_isWeaklyMixing_gaussian_halfSpace_of_nullSingletonClass.{u}
    (σ : Measure (AddCircle (2 * Real.pi))) [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (A : Set X) (ε : ℝ),
      MeasureTheory.IsWeaklyMixing (⇑T) μ ∧ MeasurableSet A ∧ μ.real A = 1 / 2 ∧ 0 < ε ∧
      ∀ m : ℤ, ∫ θ : AddCircle (2 * Real.pi), (fourier m θ).re ∂σ ≤ -1 / 4 →
        μ.real (A ∩ (T.toEquiv ^ (-m)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε := by
  let μ₀ : Measure (ℤ → ℝ) := spectralCosGaussianProcessLaw σ
  let T₀ : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ) := MeasureTheory.bilateralCoordShift ℝ
  let e : (ℤ → ℝ) ≃ᵐ ULift.{u} (ℤ → ℝ) := MeasurableEquiv.ulift.symm
  let X := ULift.{u} (ℤ → ℝ)
  let μ : Measure X := μ₀.map e
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let T : X ≃ᵐ X := e.symm.trans (T₀.trans e)
  let A : Set X := {x : X | 0 ≤ x.down 0}
  have hA_meas : MeasurableSet A :=
    ((measurable_pi_apply 0).comp MeasurableEquiv.ulift.measurable) measurableSet_Ici
  have hT_wm : MeasureTheory.IsWeaklyMixing (⇑T) μ := by
    have he : MeasurePreserving e μ₀ μ := ⟨e.measurable, rfl⟩
    have hT_eq : (⇑T : X → X) = e ∘ T₀ ∘ e.symm := rfl
    rw [hT_eq, he.isWeaklyMixing_conjugate_iff]
    exact isWeaklyMixing_bilateralCoordShift_gaussianProcessLaw σ
  have hA_pre : e ⁻¹' A = {ω : ℤ → ℝ | 0 ≤ ω 0} := by ext ω; rfl
  have hA_half : μ.real A = 1 / 2 := by
    rw [Measure.real, Measure.map_apply e.measurable hA_meas, hA_pre]
    exact spectralCosGaussianProcessLaw_halfSpace_real σ
  let ε : ℝ := (gaussianReal 0 1).real (Set.Ici 1) * (gaussianReal 0 1).real (Set.Ico 0 (1 / 4))
  have hε_pos : 0 < ε := gaussianReal_std_tail_slab_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hzpow : ∀ (m : ℤ) (x : X), (T.toEquiv ^ m) x = e ((T₀.toEquiv ^ m) (e.symm x)) := by
    have h1 : ∀ x : X, T x = e (T₀ (e.symm x)) := fun _ ↦ rfl
    have hm1 : ∀ x : X, T.symm x = e (T₀.symm (e.symm x)) := fun _ ↦ rfl
    have hnat : ∀ (n : ℕ) (x : X), (T^[n]) x = e ((T₀^[n]) (e.symm x)) := fun n ↦ by
      induction n with
      | zero => intro x; simp
      | succ k ih => intro x; rw [iterate_succ_apply', iterate_succ_apply', ih, h1,
        e.symm_apply_apply]
    have hneg : ∀ (n : ℕ) (x : X), (T.symm^[n]) x = e ((T₀.symm^[n]) (e.symm x)) := fun n ↦ by
      induction n with
      | zero => intro x; simp
      | succ k ih => intro x; rw [iterate_succ_apply', iterate_succ_apply', ih, hm1,
        e.symm_apply_apply]
    intro m x
    cases m with
    | ofNat n => simpa [Equiv.Perm.coe_pow] using hnat n x
    | negSucc n =>
      simpa [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow] using
        hneg (n + 1) x
  refine ⟨X, inferInstance, μ, inferInstance, T, A, ε, hT_wm, hA_meas, hA_half, hε_pos,
    fun m hm ↦ ?_⟩
  have hpre_inter : e ⁻¹' (A ∩ (T.toEquiv ^ (-m)) ⁻¹' A) =
      {ω : ℤ → ℝ | 0 ≤ ω 0 ∧ 0 ≤ ω (-m)} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, hzpow (-m) (e ω), e.symm_apply_apply]
    have hdown : ∀ y : ℤ → ℝ, (e y).down 0 = y 0 := fun _ ↦ rfl
    rw [hdown, hdown, bilateralCoordShift_zpow_apply, zero_add]
  have hmeas_inter : MeasurableSet (A ∩ (T.toEquiv ^ (-m)) ⁻¹' A) :=
    hA_meas.inter ((MeasureTheory.measurable_zpow_measurableEquiv T (-m)) hA_meas)
  have hμ_inter : μ.real (A ∩ (T.toEquiv ^ (-m)) ⁻¹' A) =
      μ₀.real {ω : ℤ → ℝ | 0 ≤ ω 0 ∧ 0 ≤ ω (-m)} := by
    rw [Measure.real, Measure.map_apply e.measurable hmeas_inter, hpre_inter]; rfl
  have hXY : HasGaussianLaw (fun (ω : ℤ → ℝ) (i : Fin 2) ↦ ![ω 0, ω (-m)] i) μ₀ := by
    classical
    let I : Finset ℤ := {0, -m}
    have hI : HasGaussianLaw (I.restrict : (ℤ → ℝ) → (I → ℝ)) μ₀ :=
      ⟨(Finset.measurable_restrict I).aemeasurable, by
        rw [show μ₀ = gaussianProcessLaw 0 (spectralCosKernel σ)
            (isCovarianceKernel_spectralCosKernel σ) from
            spectralCosGaussianProcessLaw_def σ,
          map_restrict_gaussianProcessLaw]
        infer_instance⟩
    let L : (I → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => ContinuousLinearMap.proj (R := ℝ) ⟨0, by simp [I]⟩
      | 1 => ContinuousLinearMap.proj (R := ℝ) ⟨-m, by simp [I]⟩
    have hL_eq : (fun (ω : ℤ → ℝ) ↦ L (I.restrict ω)) =
        fun ω (i : Fin 2) ↦ ![ω 0, ω (-m)] i := by
      ext ω i; fin_cases i <;> rfl
    simpa [hL_eq] using hI.map_fun L
  have hmX : ∫ ω : ℤ → ℝ, ω 0 ∂μ₀ = 0 := integral_eval_spectralCosKernel σ 0
  have hmY : ∫ ω : ℤ → ℝ, ω (-m) ∂μ₀ = 0 := integral_eval_spectralCosKernel σ (-m)
  have hvX : Var[fun ω : ℤ → ℝ ↦ ω 0; μ₀] = 1 := by
    rw [← covariance_self (measurable_pi_apply 0).aemeasurable, covariance_eval_spectralCosKernel,
      spectralCosKernel_diag, probReal_univ]
  have hvY : Var[fun ω : ℤ → ℝ ↦ ω (-m); μ₀] = 1 := by
    rw [← covariance_self (measurable_pi_apply (-m)).aemeasurable,
      covariance_eval_spectralCosKernel,
      spectralCosKernel_diag, probReal_univ]
  have hcov : cov[fun ω : ℤ → ℝ ↦ ω 0, fun ω : ℤ → ℝ ↦ ω (-m); μ₀] ≤ -(1 / 4) := by
    rw [covariance_eval_spectralCosKernel, spectralCosKernel_apply, sub_neg_eq_add, zero_add]
    exact hm.trans_eq (by norm_num)
  have hquad := gaussianReal_prod_quadrant_le_of_cov_le_neg hXY hmX hmY hvX hvY
    (by norm_num : (0 : ℝ) < 1 / 4) hcov
  rw [hμ_inter, hA_half]
  linarith [hquad.1]

end QuadrantBound

/-! ### 4. Concrete positive and negative spectral witnesses -/

section Witnesses

/-- **Positive witness**: for Lebesgue/Haar probability measure `AddCircle.haarAddCircle` on
`AddCircle (2 * Real.pi)`, `spectralCosGaussianProcessLaw AddCircle.haarAddCircle` is a
nontrivial probability measure for which `MeasureTheory.bilateralCoordShift ℝ` is weakly mixing. -/
theorem exists_nontrivial_bilateralCoordShift_isWeaklyMixing_gaussian :
    let σ : Measure (AddCircle (2 * Real.pi)) :=
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
    let μ := spectralCosGaussianProcessLaw σ
    IsProbabilityMeasure μ ∧
      (∃ A : Set (ℤ → ℝ), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
      MeasureTheory.IsWeaklyMixing (MeasureTheory.bilateralCoordShift ℝ) μ := by
  let σ : Measure (AddCircle (2 * Real.pi)) :=
    @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩
  have _ : NullSingletonClass σ := nullSingletonClass_haarAddCircle
  let μ := spectralCosGaussianProcessLaw σ
  let A : Set (ℤ → ℝ) := {ω : ℤ → ℝ | 0 ≤ ω 0}
  have hA_meas : MeasurableSet A := (measurable_pi_apply (0 : ℤ)) measurableSet_Ici
  have hA_half : μ.real A = 1 / 2 := spectralCosGaussianProcessLaw_halfSpace_real σ
  have hA_ne : μ A ≠ 0 := fun h0 ↦ by
    have : μ.real A = 0 := by simp [Measure.real, h0]
    linarith
  have hAc_ne : μ Aᶜ ≠ 0 := fun h0 ↦ by
    have h1 : μ.real Aᶜ = 1 - μ.real A := by
      rw [measureReal_compl hA_meas, probReal_univ]
    have h2 : μ.real Aᶜ = 0 := by simp [Measure.real, h0]
    linarith
  exact ⟨inferInstance, ⟨A, hA_meas, hA_ne, hAc_ne⟩,
    isWeaklyMixing_bilateralCoordShift_gaussianProcessLaw σ⟩

/-- **Negative witness**: for the Dirac mass `Measure.dirac (0 : AddCircle (2 * Real.pi))`
(concentrated at frequency `0`), the bilateral coordinate shift is not weakly mixing on
`spectralCosGaussianProcessLaw (Measure.dirac 0)`. -/
theorem not_isWeaklyMixing_bilateralCoordShift_dirac_zero :
    ¬ MeasureTheory.IsWeaklyMixing (MeasureTheory.bilateralCoordShift ℝ)
      (spectralCosGaussianProcessLaw (Measure.dirac (0 : AddCircle (2 * Real.pi)))) := by
  intro hwm
  let σ : Measure (AddCircle (2 * Real.pi)) := Measure.dirac (0 : AddCircle (2 * Real.pi))
  let μ := spectralCosGaussianProcessLaw σ
  have herg : Ergodic (MeasureTheory.bilateralCoordShift ℝ) μ := hwm.ergodic
  have hkernel : ∀ s t : ℤ, spectralCosKernel σ s t = 1 := fun s t ↦ by
    rw [spectralCosKernel_apply]
    have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (fourier (s - t) θ).re) :=
      Complex.continuous_re.comp (fourier (s - t)).continuous
    rw [integral_dirac' _ 0 hcont.stronglyMeasurable]
    simp
  have hgauss_id := isGaussianProcess_eval_spectralCosKernel σ
  have h1_lp : MemLp (fun ω : ℤ → ℝ ↦ ω 1) 2 μ := (hgauss_id.hasGaussianLaw_eval 1).memLp_two
  have h0_lp : MemLp (fun ω : ℤ → ℝ ↦ ω 0) 2 μ := (hgauss_id.hasGaussianLaw_eval 0).memLp_two
  have hdiff_lp : MemLp (fun ω : ℤ → ℝ ↦ ω 1 - ω 0) 2 μ := h1_lp.sub h0_lp
  have hdiff_mean : ∫ ω : ℤ → ℝ, (ω 1 - ω 0) ∂μ = 0 := by
    rw [integral_sub (h1_lp.integrable (by norm_num)) (h0_lp.integrable (by norm_num)),
      integral_eval_spectralCosKernel σ 1, integral_eval_spectralCosKernel σ 0, sub_zero]
  have hvar_zero : Var[fun ω : ℤ → ℝ ↦ ω 1 - ω 0; μ] = 0 := by
    have hcov_eq : ∀ s t : ℤ,
        cov[fun ω : ℤ → ℝ ↦ ω s, fun ω : ℤ → ℝ ↦ ω t; μ] = 1 := fun s t ↦
      (covariance_eval_spectralCosKernel σ s t).trans (hkernel s t)
    rw [← covariance_self hdiff_lp.aemeasurable,
      covariance_fun_sub_left h1_lp h0_lp hdiff_lp,
      covariance_fun_sub_right h1_lp h1_lp h0_lp,
      covariance_fun_sub_right h0_lp h1_lp h0_lp,
      hcov_eq 1 1, hcov_eq 1 0, hcov_eq 0 1, hcov_eq 0 0]
    ring
  have hint_sq : ∫ ω : ℤ → ℝ, (ω 1 - ω 0) ^ 2 ∂μ = 0 := by
    rw [variance_eq_integral hdiff_lp.aemeasurable, hdiff_mean] at hvar_zero
    simpa using hvar_zero
  have hae_eq : ∀ᵐ ω ∂μ, ω 1 = ω 0 := by
    have hsq_int : Integrable (fun ω : ℤ → ℝ ↦ (ω 1 - ω 0) ^ 2) μ :=
      (hdiff_lp.integrable_mul hdiff_lp).congr
        (Filter.Eventually.of_forall fun ω ↦ (sq (ω 1 - ω 0)).symm)
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω : ℤ → ℝ ↦ sq_nonneg (ω 1 - ω 0)) hsq_int).mp hint_sq
    filter_upwards [hsq_ae] with ω hω
    have hsub : ω 1 - ω 0 = 0 := sq_eq_zero_iff.mp hω
    linarith
  let A : Set (ℤ → ℝ) := {ω : ℤ → ℝ | 0 ≤ ω 0}
  have hA_meas : MeasurableSet A := (measurable_pi_apply (0 : ℤ)) measurableSet_Ici
  have hpre_ae : (MeasureTheory.bilateralCoordShift ℝ ⁻¹' A : Set (ℤ → ℝ)) =ᵐ[μ] A :=
    eventuallyEqSet_iff.mpr <| by
      filter_upwards [hae_eq] with ω hω
      change 0 ≤ ω (0 + 1) ↔ 0 ≤ ω 0
      simp [hω]
  have hA_half : μ.real A = 1 / 2 := spectralCosGaussianProcessLaw_halfSpace_real σ
  have hle : A ≤ᵐ[μ] MeasureTheory.bilateralCoordShift ℝ ⁻¹' A :=
    Filter.Eventually.mono (eventuallyEqSet_iff.mp hpre_ae) fun ω hω hmem ↦ hω.mpr hmem
  rcases herg.ae_empty_or_univ_of_ae_le_preimage hA_meas.nullMeasurableSet hle with h0 | h1
  · have hA0 : μ A = 0 := ae_eq_empty.mp h0
    have : μ.real A = 0 := by simp [Measure.real, hA0]
    linarith
  · have hAc0 : μ Aᶜ = 0 := ae_eq_univ.mp h1
    have h1' : μ.real Aᶜ = 1 - μ.real A := by
      rw [measureReal_compl hA_meas, probReal_univ]
    have h2 : μ.real Aᶜ = 0 := by simp [Measure.real, hAc0]
    linarith

end Witnesses

end PaperLib.ProbabilityTheory
