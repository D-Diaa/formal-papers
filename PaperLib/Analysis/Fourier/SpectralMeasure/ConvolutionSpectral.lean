module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Analytic Spectral Sums, Convolution Non-Spectrality, and Factorization

Harmonic-analytic tools for spectral measures under convolution and compact support:

1. **1D Euclidean bridge (`eucl1`, `eucl1Equiv`)**: canonical identification between $\mathbb{R}$
   and `EuclideanSpace ℝ (Fin 1)` with coordinate, inner-product, norm, and distance lemmas.
2. **Uniform Lipschitz bound and equicontinuity**: Fourier transforms of probability measures
   supported in `Metric.closedBall 0 R` are $2\pi R$-Lipschitz in any dimension $d$, giving
   equicontinuity on families with a common compact support.
3. **Analyticity of spectral sums in 1D**: if $\mu$ is a compactly supported Borel probability
   measure on $\mathbb{R}$ and $\Lambda$ is orthonormal in $L^2(\mu)$, then $Q_{\mu,\Lambda}$
   extends to an entire function on $\mathbb{C}$, so $Q_{\mu,\Lambda} \equiv 1$ on $[-\rho, \rho]$
   ($\rho > 0$) forces $(\mu, \Lambda)$ to be a spectral pair.
4. **Dai–He–Lau convolution non-spectrality**: if $\Lambda$ is orthonormal in $L^2(\mu_1)$ and
   $\mu_2$ is not a Dirac mass, then $\Lambda$ is orthonormal in $L^2(\mu_1 * \mu_2)$ but
   $(\mu_1 * \mu_2, \Lambda)$ is not a spectral pair.
5. **Wu's spectral factorization theorem in 1D**: if $\mu_1$ is finitely supported, $\mu_2$ is
   compactly supported, $\mu_1 * \mu_2$ is spectral, and the difference-zero separation condition
   holds, then both $\mu_1$ and $\mu_2$ are spectral measures.

## Main declarations

* `eucl1`, `eucl1Equiv`, `eucl1_apply`, `eucl1_coord_zero`, `inner_eucl1`, `norm_eucl1`
* `norm_fourierMeasure_sub_le_of_compl_closedBall_eq_zero`,
  `equicontinuous_fourierMeasure_of_forall_compl_closedBall_eq_zero`
* `orthonormal_of_spectralSum_le_one`, `orthonormal_iff_spectralSum_le_one`
* `analytic_spectralSum_of_orthonormal`, `isSpectralPair_of_spectralSum_eq_one_on_ball`
* `orthonormal_conv_of_orthonormal_left`, `not_isSpectralPair_conv_of_orthonormal_left`
* `isSpectralMeasure_both_and_const_norm_of_conv_finite_support`,
  `isSpectralMeasure_both_of_conv_finite_support`
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. 1D Euclidean bridge helpers -/

section Eucl1

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def eucl1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x)

@[simp] lemma eucl1_apply (x : ℝ) (i : Fin 1) : eucl1 x i = x := rfl

@[simp] lemma eucl1_zero : eucl1 0 = 0 := by ext i; simp

@[simp] lemma eucl1_add (x y : ℝ) : eucl1 (x + y) = eucl1 x + eucl1 y := by ext i; simp

@[simp] lemma eucl1_sub (x y : ℝ) : eucl1 (x - y) = eucl1 x - eucl1 y := by ext i; simp

@[simp] lemma eucl1_neg (x : ℝ) : eucl1 (-x) = -eucl1 x := by ext i; simp

@[simp] lemma eucl1_smul (c x : ℝ) : eucl1 (c * x) = c • eucl1 x := by ext i; simp

lemma eucl1_injective : Function.Injective eucl1 := fun _ _ h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

@[simp] lemma eucl1_eq_iff (x y : ℝ) : eucl1 x = eucl1 y ↔ x = y := eucl1_injective.eq_iff

@[simp] lemma eucl1_coord_zero (v : EuclideanSpace ℝ (Fin 1)) : eucl1 (v 0) = v := by
  ext i; fin_cases i; rfl

@[simp] lemma inner_eucl1 (x y : ℝ) : ⟪eucl1 x, eucl1 y⟫_ℝ = x * y := by
  simp [PiLp.inner_apply, mul_comm]

@[simp] lemma norm_eucl1 (x : ℝ) : ‖eucl1 x‖ = |x| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

@[simp] lemma dist_eucl1 (x y : ℝ) : dist (eucl1 x) (eucl1 y) = |x - y| := by
  rw [dist_eq_norm, ← eucl1_sub, norm_eucl1]

/-- Continuous linear equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def eucl1Equiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := eucl1
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := eucl1_coord_zero v
  map_add' := eucl1_add
  map_smul' := eucl1_smul
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  continuous_invFun := PiLp.continuous_apply 2 _ 0

@[simp] lemma eucl1Equiv_apply (x : ℝ) : eucl1Equiv x = eucl1 x := rfl

@[simp] lemma eucl1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    eucl1Equiv.symm v = v 0 := rfl

end Eucl1

/-! ### 2. Uniform Lipschitz bound and equicontinuity on common compact support -/

section Equicontinuity

private lemma norm_expChar_sub_expChar_le {d : ℕ} (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    ‖expChar ξ₁ x - expChar ξ₂ x‖ ≤ 2 * Real.pi * ‖ξ₁ - ξ₂‖ * ‖x‖ := by
  have hfact : expChar ξ₁ x - expChar ξ₂ x =
      expChar ξ₂ x *
        (Complex.exp (Complex.I * (-(2 * Real.pi * ⟪ξ₁ - ξ₂, x⟫_ℝ) : ℝ)) - 1) := by
    rw [expChar_def, expChar_def, mul_sub_left_distrib, ← Complex.exp_add, mul_one]
    congr 1; rw [inner_sub_left]; push_cast; ring_nf
  rw [hfact, norm_mul, norm_expChar, one_mul]
  calc
    ‖Complex.exp (Complex.I * (-(2 * Real.pi * ⟪ξ₁ - ξ₂, x⟫_ℝ) : ℝ)) - 1‖
        ≤ ‖-(2 * Real.pi * ⟪ξ₁ - ξ₂, x⟫_ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |⟪ξ₁ - ξ₂, x⟫_ℝ| := by
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * Real.pi * (‖ξ₁ - ξ₂‖ * ‖x‖) := by
        gcongr; exact abs_real_inner_le_norm (ξ₁ - ξ₂) x
    _ = 2 * Real.pi * ‖ξ₁ - ξ₂‖ * ‖x‖ := by ring

/-- If `μ` is a Borel probability measure supported in `Metric.closedBall 0 R`, then its Fourier
transform `fourierMeasure μ` is `2πR`-Lipschitz. -/
theorem norm_fourierMeasure_sub_le_of_compl_closedBall_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {R : ℝ} (_hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure μ ξ₁ - fourierMeasure μ ξ₂‖ ≤ 2 * Real.pi * R * ‖ξ₁ - ξ₂‖ := by
  rw [fourierMeasure_def, fourierMeasure_def,
    ← integral_sub (integrable_expChar ξ₁) (integrable_expChar ξ₂)]
  have hae : ∀ᵐ x ∂μ, ‖expChar ξ₁ x - expChar ξ₂ x‖ ≤ 2 * Real.pi * R * ‖ξ₁ - ξ₂‖ := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc
      ‖expChar ξ₁ x - expChar ξ₂ x‖ ≤ 2 * Real.pi * ‖ξ₁ - ξ₂‖ * ‖x‖ :=
        norm_expChar_sub_expChar_le ξ₁ ξ₂ x
      _ ≤ 2 * Real.pi * ‖ξ₁ - ξ₂‖ * R := by gcongr
      _ = 2 * Real.pi * R * ‖ξ₁ - ξ₂‖ := by ring
  calc
    ‖∫ x, expChar ξ₁ x - expChar ξ₂ x ∂μ‖
        ≤ ∫ x, ‖expChar ξ₁ x - expChar ξ₂ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * Real.pi * R * ‖ξ₁ - ξ₂‖) ∂μ := by
        refine integral_mono_ae ?_ (integrable_const _) hae
        exact ((integrable_expChar ξ₁).sub (integrable_expChar ξ₂)).norm
    _ = 2 * Real.pi * R * ‖ξ₁ - ξ₂‖ := by simp

/-- Any family of Borel probability measures supported in a common ball `Metric.closedBall 0 R` has
equicontinuous Fourier transforms. -/
theorem equicontinuous_fourierMeasure_of_forall_compl_closedBall_eq_zero {ι : Type*} {d : ℕ}
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hprob : ∀ k, IsProbabilityMeasure (μ k))
    (hsupp : ∀ k, (μ k) (Metric.closedBall 0 R)ᶜ = 0) :
    Equicontinuous (fun k ↦ fourierMeasure (μ k)) := by
  by_cases hR : 0 ≤ R
  · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ 2 * Real.pi * R * t) ?_ _ ?_
    · have hcont : Continuous fun t : ℝ ↦ 2 * Real.pi * R * t := by fun_prop
      simpa using hcont.tendsto 0
    · intro ξ₁ ξ₂ k
      have : IsProbabilityMeasure (μ k) := hprob k
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_fourierMeasure_sub_le_of_compl_closedBall_eq_zero hR (hsupp k) ξ₁ ξ₂
  · intro ξ ε hε
    rw [eventually_nhds_iff]
    refine ⟨Set.univ, fun _ _ k ↦ ?_, isOpen_univ, mem_univ _⟩
    have : IsProbabilityMeasure (μ k) := hprob k
    have hcb : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = ∅ :=
      Metric.closedBall_eq_empty.mpr (not_le.mp hR)
    have huniv : (μ k) Set.univ = 0 := by simpa [hcb] using hsupp k
    have h10 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := μ k), huniv]
    exact False.elim (one_ne_zero h10)

end Equicontinuity

/-! ### 3. Compact-support analyticity and identity criterion in 1D -/

section AnalyticSpectral

private def cExpMinus (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    (l : EuclideanSpace ℝ (Fin 1)) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp (-(2 * Real.pi * Complex.I) * ((z + (l 0 : ℂ)) * (t 0 : ℂ))) ∂μ

private def cExpPlus (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    (l : EuclideanSpace ℝ (Fin 1)) (z : ℂ) : ℂ :=
  ∫ t, Complex.exp ((2 * Real.pi * Complex.I) * ((z + (l 0 : ℂ)) * (t 0 : ℂ))) ∂μ

private lemma norm_cexp_neg_two_pi_I_le {R M : ℝ} {z : ℂ} {t : EuclideanSpace ℝ (Fin 1)}
    (ht : t ∈ Metric.closedBall 0 R) (hz : ‖z‖ ≤ M) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ)))‖ ≤
      Real.exp (2 * Real.pi * M * R) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-(2 * (Real.pi : ℂ) * Complex.I) * (z * (t 0 : ℂ))).re =
      2 * Real.pi * z.im * t 0 := by simp [Complex.mul_re, Complex.mul_im]; ring
  have ht0 : |t 0| ≤ R := by
    have : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    rwa [← eucl1_coord_zero t, norm_eucl1] at this
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hz
  rw [hre]
  calc
    2 * Real.pi * z.im * t 0 ≤ |2 * Real.pi * z.im * t 0| := le_abs_self _
    _ = 2 * Real.pi * |z.im| * |t 0| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    _ ≤ 2 * Real.pi * M * R := by
        gcongr; exact (Complex.abs_im_le_norm z).trans hz

private lemma memLp_psiFun (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (z : ℂ) :
    MemLp ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).indicator
      (fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ))))) 2 μ := by
  refine MemLp.of_bound
    (Measurable.indicator (by fun_prop) measurableSet_closedBall).aestronglyMeasurable
    (Real.exp (2 * Real.pi * ‖z‖ * R)) (ae_of_all μ fun t ↦ ?_)
  by_cases ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
  · simp only [Set.indicator_of_mem ht]
    exact norm_cexp_neg_two_pi_I_le ht le_rfl
  · simp only [Set.indicator_of_notMem ht, norm_zero]
    exact (Real.exp_pos _).le

private def psiLp (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (z : ℂ) : Lp ℂ 2 μ :=
  (memLp_psiFun μ R z).toLp
    ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).indicator
      (fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ)))))

private lemma psiLp_ae_eq (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) (z : ℂ) :
    (psiLp μ R z : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ]
      fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ))) := by
  have hae1 : (psiLp μ R z : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).indicator
        (fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ)))) :=
    MemLp.coeFn_toLp (memLp_psiFun μ R z)
  filter_upwards [hae1, ae_iff.mpr hsupp] with t ht1 ht2
  rw [ht1, Set.indicator_of_mem]; simpa using ht2

private def phiLp (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (z : ℂ) : Lp ℂ 2 μ := psiLp μ R (-z)

private lemma phiLp_ae_eq (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) (z : ℂ) :
    (phiLp μ R z : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ]
      fun t ↦ Complex.exp ((2 * Real.pi * Complex.I) * (z * (t 0 : ℂ))) := by
  filter_upwards [psiLp_ae_eq μ R hsupp (-z)] with t ht
  change (psiLp μ R (-z) : EuclideanSpace ℝ (Fin 1) → ℂ) t = _
  rw [ht]; congr 1; ring

private lemma cExpMinus_eq_inner (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (l : EuclideanSpace ℝ (Fin 1)) (z : ℂ) :
    cExpMinus μ l z = ⟪expCharLp μ (-l), psiLp μ R z⟫_ℂ := by
  rw [L2.inner_def, cExpMinus]
  refine integral_congr_ae ?_
  filter_upwards [expCharLp_ae_eq μ (-l), psiLp_ae_eq μ R hsupp z] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, ← Complex.star_def, star_expChar, neg_neg, expChar_def,
    ← Complex.exp_add]
  congr 1
  have hinn : ⟪l, t⟫_ℝ = l 0 * t 0 := by
    simpa [eucl1_coord_zero] using inner_eucl1 (l 0) (t 0)
  rw [hinn]; push_cast; ring

private lemma cExpPlus_eq_inner (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (l : EuclideanSpace ℝ (Fin 1)) (z : ℂ) :
    cExpPlus μ l z = ⟪expCharLp μ l, phiLp μ R z⟫_ℂ := by
  rw [L2.inner_def, cExpPlus]
  refine integral_congr_ae ?_
  filter_upwards [expCharLp_ae_eq μ l, phiLp_ae_eq μ R hsupp z] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, ← Complex.star_def, star_expChar, expChar_def, ← Complex.exp_add]
  congr 1
  have hinn : ⟪-l, t⟫_ℝ = -(l 0 * t 0) := by
    rw [inner_neg_left]; simpa [eucl1_coord_zero] using inner_eucl1 (l 0) (t 0)
  rw [hinn]; push_cast; ring

private lemma differentiable_cExpMinus (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (l : EuclideanSpace ℝ (Fin 1)) :
    Differentiable ℂ (cExpMinus μ l) := by
  intro z₀
  let F : ℂ → EuclideanSpace ℝ (Fin 1) → ℂ := fun z t ↦
    Complex.exp (-(2 * Real.pi * Complex.I) * ((z + (l 0 : ℂ)) * (t 0 : ℂ)))
  let F' : ℂ → EuclideanSpace ℝ (Fin 1) → ℂ := fun z t ↦
    -(2 * Real.pi * Complex.I) * (t 0 : ℂ) * F z t
  let B : ℝ := (2 * Real.pi * R) * Real.exp (2 * Real.pi * (‖z₀‖ + 1 + |l 0|) * R)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by fun_prop
  have hF_int : Integrable (F z₀) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (2 * Real.pi * (‖z₀‖ + |l 0|) * R)))
      (hF_meas z₀) ?_
    filter_upwards [ae_iff.mpr hsupp] with t ht
    have hnorm_zl : ‖z₀ + (l 0 : ℂ)‖ ≤ ‖z₀‖ + |l 0| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
    exact norm_cexp_neg_two_pi_I_le (by simpa using ht) hnorm_zl
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    filter_upwards [ae_iff.mpr hsupp] with t ht z hz
    have ht' : t ∈ Metric.closedBall 0 R := by simpa using ht
    have ht0 : |t 0| ≤ R := by
      have : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht'
      rwa [← eucl1_coord_zero t, norm_eucl1] at this
    have hz_norm : ‖z + (l 0 : ℂ)‖ ≤ ‖z₀‖ + 1 + |l 0| := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      calc ‖z + (l 0 : ℂ)‖ ≤ ‖z‖ + ‖(l 0 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 + |l 0| := by simpa [Complex.norm_real, Real.norm_eq_abs] using hzn
    dsimp only [F', F]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by gcongr) (norm_cexp_neg_two_pi_I_le ht' hz_norm) (norm_nonneg _)
      (by positivity)
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine ae_of_all μ fun t z _ ↦ ?_
    have hd1 : HasDerivAt (fun w : ℂ ↦ -(2 * Real.pi * Complex.I) * ((w + (l 0 : ℂ)) * (t 0 : ℂ)))
        (-(2 * Real.pi * Complex.I) * (t 0 : ℂ)) z := by
      simpa using ((hasDerivAt_id z).add_const (l 0 : ℂ)).mul_const (t 0 : ℂ)
        |>.const_mul (-(2 * Real.pi * Complex.I))
    simpa [F', F, mul_comm] using hd1.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int (by fun_prop) h_bound (integrable_const B)
    h_diff).2.differentiableAt

private lemma differentiable_cExpPlus (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (l : EuclideanSpace ℝ (Fin 1)) :
    Differentiable ℂ (cExpPlus μ l) := by
  have heq : cExpPlus μ l = fun z ↦ cExpMinus μ (-l) (-z) := by
    ext z; dsimp only [cExpPlus, cExpMinus]
    congr 1; ext t; congr 1; simp only [PiLp.neg_apply, Complex.ofReal_neg]; ring_nf
  rw [heq]
  exact (differentiable_cExpMinus μ R hR hsupp (-l)).comp differentiable_neg

private lemma continuous_psiLp (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) :
    Continuous (psiLp μ R) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  let M : ℝ := ‖z₀‖ + 1
  let C : ℝ := 2 * Real.pi * R * Real.exp (2 * Real.pi * M * R)
  have hCpos : 0 ≤ C := by positivity
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun z hz ↦ ?_⟩
  have hlt1 : dist z z₀ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hlt2 : dist z z₀ < ε / (C + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  have hsub_ae : ((psiLp μ R z - psiLp μ R z₀ : Lp ℂ 2 μ) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ]
      fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (t 0 : ℂ))) -
        Complex.exp (-(2 * Real.pi * Complex.I) * (z₀ * (t 0 : ℂ))) := by
    filter_upwards [Lp.coeFn_sub (psiLp μ R z) (psiLp μ R z₀),
      psiLp_ae_eq μ R hsupp z, psiLp_ae_eq μ R hsupp z₀] with t hsub h1 h0
    rw [hsub, Pi.sub_apply, h1, h0]
  have hbound : ∀ᵐ t ∂μ, ‖((psiLp μ R z - psiLp μ R z₀ : Lp ℂ 2 μ) :
      EuclideanSpace ℝ (Fin 1) → ℂ) t‖ ≤ C * ‖z - z₀‖ := by
    filter_upwards [hsub_ae, ae_iff.mpr hsupp] with t ht htmem
    have ht' : t ∈ Metric.closedBall 0 R := by simpa using htmem
    have ht0 : |t 0| ≤ R := by
      have : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ht'
      rwa [← eucl1_coord_zero t, norm_eucl1] at this
    rw [ht]
    let φ : ℂ → ℂ := fun w ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (w * (t 0 : ℂ)))
    have hdiff : ∀ w ∈ Set.univ,
        HasDerivAt φ (-(2 * Real.pi * Complex.I) * (t 0 : ℂ) * φ w) w := fun w _ ↦ by
      have hd1 : HasDerivAt (fun u : ℂ ↦ -(2 * Real.pi * Complex.I) * (u * (t 0 : ℂ)))
          (-(2 * Real.pi * Complex.I) * (t 0 : ℂ)) w := by
        simpa using ((hasDerivAt_id w).mul_const (t 0 : ℂ)).const_mul (-(2 * Real.pi * Complex.I))
      simpa [φ, mul_comm] using hd1.cexp
    refine convex_segment z₀ z |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hdiff w (mem_univ w)).hasDerivWithinAt) (fun w hw ↦ ?_)
      (left_mem_segment ℝ z₀ z) (right_mem_segment ℝ z₀ z)
    have hznorm : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hlt1
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hz0norm : ‖z₀‖ ≤ M := by simp [M]
    have hwnorm : ‖w‖ ≤ M := by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      calc ‖a • z₀ + b • z‖ ≤ ‖a • z₀‖ + ‖b • z‖ := norm_add_le _ _
        _ = a * ‖z₀‖ + b * ‖z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * M + b * M := by gcongr
        _ = M := by rw [← add_mul, hab, one_mul]
    rw [norm_mul, Complex.norm_mul, norm_neg, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by gcongr) (norm_cexp_neg_two_pi_I_le ht' hwnorm) (norm_nonneg _)
      (by positivity)
  have hnorm_le : ‖psiLp μ R z - psiLp μ R z₀‖ ≤ C * ‖z - z₀‖ := by
    rw [Lp.norm_def]
    have heLp : eLpNorm ((psiLp μ R z - psiLp μ R z₀ : Lp ℂ 2 μ) :
        EuclideanSpace ℝ (Fin 1) → ℂ) 2 μ ≤ ENNReal.ofReal (C * ‖z - z₀‖) := by
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := 2)
        (Lp.aestronglyMeasurable (psiLp μ R z - psiLp μ R z₀)) hbound
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  rw [dist_eq_norm]
  calc ‖psiLp μ R z - psiLp μ R z₀‖ ≤ C * ‖z - z₀‖ := hnorm_le
    _ = C * dist z z₀ := by rw [dist_eq_norm]
    _ ≤ C * (ε / (C + 1)) := by gcongr
    _ < (C + 1) * (ε / (C + 1)) := by
        have hpos : 0 < ε / (C + 1) := div_pos hε (by linarith)
        nlinarith
    _ = ε := by field_simp

private lemma continuous_phiLp (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) : Continuous (phiLp μ R) :=
  (continuous_psiLp μ R hR hsupp).comp continuous_neg

private lemma tsum_compl_le_of_subset {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) {F₁ F : Finset ι} (hsub : F₁ ⊆ F) :
    ∑' i : {i : ι // i ∉ F}, f i.1 ≤ ∑' i : {i : ι // i ∉ F₁}, f i.1 := by
  let g : {i : ι // i ∉ F} → {i : ι // i ∉ F₁} := fun i ↦ ⟨i.1, fun hm ↦ i.2 (hsub hm)⟩
  have hinj : Function.Injective g := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : {i : ι // i ∉ F₁} ↦ z.1) h)
  exact (hf.subtype _).tsum_le_tsum_of_inj g hinj (fun _ _ ↦ hf0 _) (fun _ ↦ le_rfl) (hf.subtype _)

private lemma uniform_tail_of_compact_orthonormal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, ∀ x ∈ K, ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x⟫_ℂ‖ ^ 2 < ε := by
  classical
  rcases eq_empty_or_nonempty K with rfl | hK_ne
  · exact ⟨∅, fun _ hx ↦ False.elim hx⟩
  let δ : ℝ := Real.sqrt (ε / 4)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨T, -, hTfin, hTcov⟩ := hK.finite_cover_balls hδ
  let TF : Finset E := hTfin.toFinset
  have hsum_each : ∀ y ∈ TF, ∃ Fy : Finset ι,
      ∑' i : {i : ι // i ∉ Fy}, ‖⟪v i.1, y⟫_ℂ‖ ^ 2 < ε / 4 := by
    intro y _
    have hlt := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun i ↦ ‖⟪v i, y⟫_ℂ‖ ^ 2))).2
      (ε / 4) (by positivity)
    rw [eventually_atTop] at hlt
    obtain ⟨Fy, hFy⟩ := hlt
    exact ⟨Fy, hFy Fy le_rfl⟩
  choose Fy hFy using fun y : TF ↦ hsum_each y.1 y.2
  refine ⟨Finset.univ.biUnion (fun y : TF ↦ Fy y), fun x hx ↦ ?_⟩
  set F : Finset ι := Finset.univ.biUnion (fun y : TF ↦ Fy y)
  have hx' : x ∈ ⋃ y ∈ T, Metric.ball y δ := hTcov hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨y, hyT, hxy⟩ := hx'
  have hyTF : y ∈ TF := hTfin.mem_toFinset.mpr hyT
  have hFy_sub : Fy ⟨y, hyTF⟩ ⊆ F := Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)
  have hsx := hv.inner_products_summable x
  have hsy := hv.inner_products_summable y
  have hs_diff := hv.inner_products_summable (x - y)
  have hle_sum : ∀ i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ 2 * ‖⟪v i, x - y⟫_ℂ‖ ^ 2 + 2 * ‖⟪v i, y⟫_ℂ‖ ^ 2 := by
    intro i
    have hlin : ⟪v i, x⟫_ℂ = ⟪v i, x - y⟫_ℂ + ⟪v i, y⟫_ℂ := by
      rw [← inner_add_right, sub_add_cancel]
    have hn : ‖⟪v i, x⟫_ℂ‖ ≤ ‖⟪v i, x - y⟫_ℂ‖ + ‖⟪v i, y⟫_ℂ‖ := by
      simpa [hlin] using norm_add_le ⟪v i, x - y⟫_ℂ ⟪v i, y⟫_ℂ
    nlinarith [sq_nonneg (‖⟪v i, x - y⟫_ℂ‖ - ‖⟪v i, y⟫_ℂ‖), norm_nonneg ⟪v i, x⟫_ℂ]
  have htsum_sub : ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x - y⟫_ℂ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h1 : ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x - y⟫_ℂ‖ ^ 2 ≤ ∑' i : ι, ‖⟪v i, x - y⟫_ℂ‖ ^ 2 :=
      (hs_diff.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hs_diff
    exact h1.trans (hv.tsum_inner_products_le (x - y))
  have htsum_y : ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, y⟫_ℂ‖ ^ 2 ≤
      ∑' i : {i : ι // i ∉ Fy ⟨y, hyTF⟩}, ‖⟪v i.1, y⟫_ℂ‖ ^ 2 :=
    tsum_compl_le_of_subset hsy (fun _ ↦ sq_nonneg _) hFy_sub
  have htsum_x : ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x⟫_ℂ‖ ^ 2 ≤
      2 * ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x - y⟫_ℂ‖ ^ 2 +
        2 * ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, y⟫_ℂ‖ ^ 2 := by
    have hs1 : Summable fun i : {i : ι // i ∉ F} ↦ 2 * ‖⟪v i.1, x - y⟫_ℂ‖ ^ 2 :=
      (hs_diff.subtype _).mul_left 2
    have hs2 : Summable fun i : {i : ι // i ∉ F} ↦ 2 * ‖⟪v i.1, y⟫_ℂ‖ ^ 2 :=
      (hsy.subtype _).mul_left 2
    have h2 : ∑' i : {i : ι // i ∉ F}, ‖⟪v i.1, x⟫_ℂ‖ ^ 2 ≤
        ∑' i : {i : ι // i ∉ F}, (2 * ‖⟪v i.1, x - y⟫_ℂ‖ ^ 2 + 2 * ‖⟪v i.1, y⟫_ℂ‖ ^ 2) :=
      (hsx.subtype _).tsum_le_tsum (fun i ↦ hle_sum i.1) (hs1.add hs2)
    rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left] at h2
    exact h2
  have hxy_sq : ‖x - y‖ ^ 2 < ε / 4 := by
    have hd : dist x y < δ := hxy
    rw [dist_eq_norm] at hd
    have hd_sq : ‖x - y‖ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (x - y)]) hd
    rwa [Real.sq_sqrt (by positivity)] at hd_sq
  have hy_lt : ∑' i : {i : ι // i ∉ Fy ⟨y, hyTF⟩}, ‖⟪v i.1, y⟫_ℂ‖ ^ 2 < ε / 4 := hFy ⟨y, hyTF⟩
  linarith

private lemma orthonormal_neg_expCharLp (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin 1))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ (-l.1)) := by
  refine ⟨fun l ↦ by simp, fun l₁ l₂ hne ↦ ?_⟩
  have h : ⟪expCharLp μ l₁.1, expCharLp μ l₂.1⟫_ℂ = 0 := horth.inner_eq_zero hne
  change ⟪expCharLp μ (-l₁.1), expCharLp μ (-l₂.1)⟫_ℂ = 0
  rw [inner_expCharLp, show -l₂.1 - -l₁.1 = -(l₂.1 - l₁.1) by abel,
    fourierMeasure_neg, ← inner_expCharLp μ l₁.1 l₂.1, h, star_zero]

private lemma cExpMinus_mul_cExpPlus_summable
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    (R : ℝ) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    (Λ : Set (EuclideanSpace ℝ (Fin 1)))
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) (z : ℂ) :
    Summable fun l : Λ ↦ cExpMinus μ l.1 z * cExpPlus μ l.1 z := by
  have hs1 : Summable fun l : Λ ↦ ‖cExpMinus μ l.1 z‖ ^ 2 := by
    simpa only [cExpMinus_eq_inner μ R hsupp] using
      (orthonormal_neg_expCharLp μ horth).inner_products_summable (psiLp μ R z)
  have hs2 : Summable fun l : Λ ↦ ‖cExpPlus μ l.1 z‖ ^ 2 := by
    simpa only [cExpPlus_eq_inner μ R hsupp] using
      horth.inner_products_summable (phiLp μ R z)
  refine Summable.of_norm_bounded ((hs1.add hs2).mul_left (1 / 2)) fun l ↦ ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖cExpMinus μ l.1 z‖ - ‖cExpPlus μ l.1 z‖)]

/-- **Analyticity of 1D spectral sums**: if `μ` is a compactly supported Borel probability measure
on `EuclideanSpace ℝ (Fin 1)` and `Λ` is orthonormal in `L^2(μ)`, then there exists an entire
function `Q : ℂ → ℂ` restricting to `spectralSum μ Λ (eucl1 x)` on `ℝ`. -/
theorem analytic_spectralSum_of_orthonormal
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    {Λ : Set (EuclideanSpace ℝ (Fin 1))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ x : ℝ, Q x = (spectralSum μ Λ (eucl1 x) : ℂ) := by
  have hR : 0 ≤ R := by
    by_contra hlt
    have hcb : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) = ∅ :=
      Metric.closedBall_eq_empty.mpr (not_le.mp hlt)
    have huniv : μ Set.univ = 0 := by simp [hcb] at hsupp
    have h10 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := μ), huniv]
    exact one_ne_zero h10
  let f : Λ → ℂ → ℂ := fun l z ↦ cExpMinus μ l.1 z * cExpPlus μ l.1 z
  let Q : ℂ → ℂ := fun z ↦ ∑' l : Λ, f l z
  have h_orth_neg := orthonormal_neg_expCharLp μ horth
  have htend_loc : TendstoLocallyUniformly (fun F : Finset Λ ↦ fun z ↦ ∑ l ∈ F, f l z) Q atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨F₁, hF₁⟩ := uniform_tail_of_compact_orthonormal h_orth_neg
      (hK.image (continuous_psiLp μ R hR hsupp)) hε
    obtain ⟨F₂, hF₂⟩ := uniform_tail_of_compact_orthonormal horth
      (hK.image (continuous_phiLp μ R hR hsupp)) hε
    refine eventually_atTop.mpr ⟨F₁ ∪ F₂, fun F hF z hz ↦ ?_⟩
    have hs := cExpMinus_mul_cExpPlus_summable μ R hsupp Λ horth z
    have hsum_diff : Q z - ∑ l ∈ F, f l z = ∑' l : {l : Λ // l ∉ F}, f l.1 z := by
      dsimp only [Q]; rw [← hs.sum_add_tsum_subtype_compl F]; ring
    rw [dist_eq_norm, hsum_diff]
    have h_abs_summ : Summable fun l : {l : Λ // l ∉ F} ↦ ‖f l.1 z‖ := hs.norm.subtype _
    have h_norm_le : ‖∑' l : {l : Λ // l ∉ F}, f l.1 z‖ ≤
        ∑' l : {l : Λ // l ∉ F}, ‖f l.1 z‖ := norm_tsum_le_tsum_norm h_abs_summ
    have h_sq1 : ∀ l : {l : Λ // l ∉ F}, ‖cExpMinus μ l.1.1 z‖ ^ 2 =
        ‖⟪expCharLp μ (-l.1.1), psiLp μ R z⟫_ℂ‖ ^ 2 := fun l ↦ by rw [cExpMinus_eq_inner μ R hsupp]
    have h_sq2 : ∀ l : {l : Λ // l ∉ F}, ‖cExpPlus μ l.1.1 z‖ ^ 2 =
        ‖⟪expCharLp μ l.1.1, phiLp μ R z⟫_ℂ‖ ^ 2 := fun l ↦ by rw [cExpPlus_eq_inner μ R hsupp]
    have hs1_sub : Summable fun l : {l : Λ // l ∉ F} ↦ ‖cExpMinus μ l.1.1 z‖ ^ 2 := by
      simp_rw [h_sq1]; exact (h_orth_neg.inner_products_summable (psiLp μ R z)).subtype _
    have hs2_sub : Summable fun l : {l : Λ // l ∉ F} ↦ ‖cExpPlus μ l.1.1 z‖ ^ 2 := by
      simp_rw [h_sq2]; exact (horth.inner_products_summable (phiLp μ R z)).subtype _
    have h_amgm : ∑' l : {l : Λ // l ∉ F}, ‖f l.1 z‖ ≤
        (1 / 2) * (∑' l : {l : Λ // l ∉ F}, ‖cExpMinus μ l.1.1 z‖ ^ 2 +
          ∑' l : {l : Λ // l ∉ F}, ‖cExpPlus μ l.1.1 z‖ ^ 2) := by
      have hterm : ∀ l : {l : Λ // l ∉ F}, ‖f l.1 z‖ ≤
          (1 / 2) * (‖cExpMinus μ l.1.1 z‖ ^ 2 + ‖cExpPlus μ l.1.1 z‖ ^ 2) := fun l ↦ by
        dsimp only [f]; rw [norm_mul]
        nlinarith [sq_nonneg (‖cExpMinus μ l.1.1 z‖ - ‖cExpPlus μ l.1.1 z‖)]
      have h1 := h_abs_summ.tsum_le_tsum hterm ((hs1_sub.add hs2_sub).mul_left (1 / 2))
      rwa [tsum_mul_left, hs1_sub.tsum_add hs2_sub] at h1
    have h_tail1 : ∑' l : {l : Λ // l ∉ F}, ‖cExpMinus μ l.1.1 z‖ ^ 2 < ε := by
      simp_rw [h_sq1]
      exact (tsum_compl_le_of_subset (h_orth_neg.inner_products_summable (psiLp μ R z))
        (fun _ ↦ sq_nonneg _) (Finset.subset_union_left.trans hF)).trans_lt
        (hF₁ (psiLp μ R z) (mem_image_of_mem _ hz))
    have h_tail2 : ∑' l : {l : Λ // l ∉ F}, ‖cExpPlus μ l.1.1 z‖ ^ 2 < ε := by
      simp_rw [h_sq2]
      exact (tsum_compl_le_of_subset (horth.inner_products_summable (phiLp μ R z))
        (fun _ ↦ sq_nonneg _) (Finset.subset_union_right.trans hF)).trans_lt
        (hF₂ (phiLp μ R z) (mem_image_of_mem _ hz))
    linarith
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    refine (tendstoLocallyUniformlyOn_univ.mpr htend_loc).differentiableOn
      (Eventually.of_forall fun F ↦ (Differentiable.fun_sum fun l _ ↦
        (differentiable_cExpMinus μ R hR hsupp l.1).mul
          (differentiable_cExpPlus μ R hR hsupp l.1)).differentiableOn) isOpen_univ
  refine ⟨Q, hQ_diff, fun x ↦ ?_⟩
  have hreal : ∀ l : Λ,
      f l (x : ℂ) = ((‖fourierMeasure μ (eucl1 x + l.1)‖ ^ 2 : ℝ) : ℂ) := fun l ↦ by
    have hinn : ∀ t : EuclideanSpace ℝ (Fin 1),
        ⟪eucl1 x + l.1, t⟫_ℝ = (x + l.1 0) * t 0 := fun t ↦ by
      simpa [eucl1_coord_zero] using inner_eucl1 (x + l.1 0) (t 0)
    have ha : cExpMinus μ l.1 (x : ℂ) = fourierMeasure μ (eucl1 x + l.1) := by
      rw [cExpMinus, fourierMeasure_def]
      refine integral_congr_ae (ae_of_all μ fun t ↦ ?_)
      rw [expChar_def, hinn]
      change Complex.exp (-(2 * Real.pi * Complex.I) * ((x + (l.1 0 : ℂ)) * (t 0 : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I) * (((x + l.1 0) * t 0 : ℝ) : ℂ))
      congr 1; push_cast; ring
    have hb : cExpPlus μ l.1 (x : ℂ) = star (fourierMeasure μ (eucl1 x + l.1)) := by
      rw [cExpPlus, fourierMeasure_def, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all μ fun t ↦ ?_)
      change Complex.exp ((2 * Real.pi * Complex.I) * ((x + (l.1 0 : ℂ)) * (t 0 : ℂ))) =
        (starRingEnd ℂ) (expChar (eucl1 x + l.1) t)
      rw [expChar_def, ← Complex.exp_conj, hinn]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    dsimp only [f]
    rw [ha, hb, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [spectralSum_def]
  dsimp only [Q]
  simp_rw [hreal]
  exact (Complex.ofReal_tsum (fun l : Λ ↦ ‖fourierMeasure μ (eucl1 x + l.1)‖ ^ 2)).symm

/-- **Jorgensen–Pedersen orthonormality criterion**: if `μ` is a Borel probability measure on
`EuclideanSpace ℝ (Fin d)` and at every frequency `ξ` the exponential Fourier sum over `Λ` is
summable and bounded by `1`, then `Λ` is orthonormal in `L^2(μ)`. -/
theorem orthonormal_of_spectralSum_le_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hsumm : ∀ ξ, Summable fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2)
    (hle : ∀ ξ, spectralSum μ Λ ξ ≤ 1) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) := by
  classical
  rw [orthonormal_expCharLp_iff]
  intro l₁ hl₁ l₂ hl₂ hne
  have hsum := hsumm (-l₁)
  have h2 : ∑ l ∈ ({⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩} : Finset Λ), ‖fourierMeasure μ (-l₁ + l.1)‖ ^ 2 ≤
      spectralSum μ Λ (-l₁) := by
    rw [spectralSum_def]
    exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hne_sub : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  rw [Finset.sum_pair hne_sub, neg_add_cancel, fourierMeasure_zero_eq_one, norm_one, one_pow,
    neg_add_eq_sub] at h2
  have hsq0 : ‖fourierMeasure μ (l₂ - l₁)‖ ^ 2 ≤ 0 := by linarith [hle (-l₁)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

/-- Equivalence form of the Jorgensen–Pedersen orthonormality criterion. -/
theorem orthonormal_iff_spectralSum_le_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) ↔
      ∀ ξ, Summable (fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2) ∧ spectralSum μ Λ ξ ≤ 1 :=
  ⟨fun h ξ ↦ ⟨summable_norm_fourierMeasure_sq_of_orthonormal h ξ,
      spectralSum_le_one_of_orthonormal h ξ⟩,
    fun h ↦ orthonormal_of_spectralSum_le_one (fun ξ ↦ (h ξ).1) (fun ξ ↦ (h ξ).2)⟩

/-- **1D analytic identity criterion**: if `μ` is a compactly supported Borel probability measure
on `EuclideanSpace ℝ (Fin 1)`, `Λ` is orthonormal in `L^2(μ)`, and `spectralSum μ Λ (eucl1 x) = 1`
for all `|x| ≤ ρ` (`0 < ρ`), then `(μ, Λ)` is a spectral pair. -/
theorem isSpectralPair_of_spectralSum_eq_one_on_ball
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0)
    {Λ : Set (EuclideanSpace ℝ (Fin 1))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ∀ x : ℝ, |x| ≤ ρ → spectralSum μ Λ (eucl1 x) = 1) :
    IsSpectralPair μ Λ := by
  obtain ⟨Q, hQdiff, hQreal⟩ := analytic_spectralSum_of_orthonormal hsupp horth
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hQdiff
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q z = (1 : ℂ) := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro s hs hs_open
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp hs_open 0 hs
    let x : ℝ := min ρ (δ / 2)
    have hx_pos : 0 < x := lt_min hρ (by positivity)
    have hx_lt : x < δ := (min_le_right ρ (δ / 2)).trans_lt (by linarith)
    have hx_ball : (x : ℂ) ∈ Metric.ball 0 δ := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx_pos] using hx_lt
    refine ⟨(x : ℂ), hδs hx_ball, ?_, ?_⟩
    · rw [hQreal x, hball x (by rw [abs_of_pos hx_pos]; exact min_le_left _ _), Complex.ofReal_one]
    · simpa [Complex.ofReal_eq_zero] using hx_pos.ne'
  have hQ_eq : Q = fun _ ↦ (1 : ℂ) := hQ_an.eq_of_frequently_eq analyticOnNhd_const hfreq
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  have hξ := congrFun hQ_eq ((ξ 0 : ℝ) : ℂ)
  rw [hQreal (ξ 0), eucl1_coord_zero] at hξ
  exact Complex.ofReal_inj.mp hξ

end AnalyticSpectral

/-! ### 4. Dai–He–Lau convolution non-spectrality -/

section ConvolutionNonSpectral

/-- If `Λ` is orthonormal in `L^2(μ₁)`, then `Λ` remains orthonormal in `L^2(μ₁ ∗ μ₂)` for
any probability measure `μ₂`. -/
theorem orthonormal_conv_of_orthonormal_left {d : ℕ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ₁ l.1)) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp (μ₁ ∗ μ₂) l.1) := by
  rw [orthonormal_expCharLp_iff] at horth ⊢
  intro l₁ hl₁ l₂ hl₂ hne
  rw [fourierMeasure_conv, horth l₁ hl₁ l₂ hl₂ hne, zero_mul]

private lemma measure_eq_dirac_of_ae_eq' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {a : α}
    (h : ∀ᵐ x ∂μ, x = a) : μ = Measure.dirac a := by
  ext s hs
  have hcompl : μ {a}ᶜ = 0 := ae_iff.mp h
  by_cases ha : a ∈ s
  · have hsub : sᶜ ⊆ ({a} : Set α)ᶜ := fun x hx hxa ↦
      hx (by simp only [Set.mem_singleton_iff] at hxa; rwa [hxa])
    have hμsc : μ sᶜ = 0 := measure_mono_null hsub hcompl
    rw [measure_compl hs (measure_ne_top μ s), measure_univ] at hμsc
    rw [le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hμsc), Measure.dirac_apply_of_mem ha]
  · have hsub : s ⊆ ({a} : Set α)ᶜ := fun x hx hxa ↦
      ha (by simp only [Set.mem_singleton_iff] at hxa; rwa [← hxa])
    have hμs : μ s = 0 := measure_mono_null hsub hcompl
    simp [Measure.dirac_apply' _ hs, ha, hμs]

private lemma ae_expChar_eq_of_norm_fourierMeasure_eq_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {y : EuclideanSpace ℝ (Fin d)} (hnorm : ‖fourierMeasure μ y‖ = 1) :
    ∀ᵐ x ∂μ, expChar y x = fourierMeasure μ y := by
  set w : ℂ := fourierMeasure μ y
  have hw_norm : ‖w‖ = 1 := hnorm
  have hw_mul : star w * w = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
    norm_num
  have hnonneg : ∀ x, 0 ≤ 1 - (star w * expChar y x).re := fun x ↦ by
    have hre : (star w * expChar y x).re ≤ ‖star w * expChar y x‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star, norm_expChar, hw_norm, mul_one] at hre
    linarith
  have hint_z : Integrable (fun x ↦ star w * expChar y x) μ :=
    (integrable_expChar y).const_mul (star w)
  have hint_re : Integrable (fun x ↦ 1 - (star w * expChar y x).re) μ :=
    (integrable_const (1 : ℝ)).sub (Complex.reCLM.integrable_comp hint_z)
  have hint_zero : ∫ x, (1 - (star w * expChar y x).re) ∂μ = 0 := by
    have hre_int : ∫ x, (star w * expChar y x).re ∂μ = (∫ x, star w * expChar y x ∂μ).re := by
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_z
      simpa only [Complex.reCLM_apply] using hcomm
    change ∫ x, (1 : ℝ) - Complex.reCLM (star w * expChar y x) ∂μ = 0
    rw [integral_sub (integrable_const (1 : ℝ)) (Complex.reCLM.integrable_comp hint_z)]
    change (∫ _, (1 : ℝ) ∂μ) - ∫ x, (star w * expChar y x).re ∂μ = 0
    rw [hre_int, integral_const_mul, ← fourierMeasure_def, hw_mul]
    simp
  have hae_re : ∀ᵐ x ∂μ, 1 - (star w * expChar y x).re = 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_re).mp hint_zero
  filter_upwards [hae_re] with x hx
  have hre1 : (star w * expChar y x).re = 1 := by linarith
  have hnorm1 : ‖star w * expChar y x‖ = 1 := by
    rw [norm_mul, norm_star, norm_expChar, hw_norm, mul_one]
  have him0 : (star w * expChar y x).im = 0 := by
    have hsq := Complex.normSq_apply (star w * expChar y x)
    rw [Complex.normSq_eq_norm_sq, hnorm1, hre1] at hsq
    nlinarith
  have hprod1 : star w * expChar y x = 1 := Complex.ext hre1 him0
  calc expChar y x = (w * star w) * expChar y x := by rw [mul_comm w (star w), hw_mul, one_mul]
    _ = w * (star w * expChar y x) := mul_assoc _ _ _
    _ = w := by rw [hprod1, mul_one]

private lemma int_of_expChar_single_eq {d : ℕ} {i : Fin d} {c : ℝ} {x x₀ : EuclideanSpace ℝ (Fin d)}
    (heq : expChar (c • EuclideanSpace.single i (1 : ℝ)) x =
      expChar (c • EuclideanSpace.single i (1 : ℝ)) x₀) :
    ∃ k : ℤ, -(c * (x i - x₀ i)) = k := by
  let y : EuclideanSpace ℝ (Fin d) := c • EuclideanSpace.single i (1 : ℝ)
  have h1 : Complex.exp (-(2 * Real.pi * Complex.I) * ((⟪y, x⟫_ℝ - ⟪y, x₀⟫_ℝ : ℝ) : ℂ)) = 1 := by
    calc
      Complex.exp (-(2 * Real.pi * Complex.I) * ((⟪y, x⟫_ℝ - ⟪y, x₀⟫_ℝ : ℝ) : ℂ))
          = Complex.exp (-(2 * Real.pi * Complex.I) * ⟪y, x⟫_ℝ) *
              (Complex.exp (-(2 * Real.pi * Complex.I) * ⟪y, x₀⟫_ℝ))⁻¹ := by
            rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      _ = expChar y x * (expChar y x₀)⁻¹ := rfl
      _ = expChar y x₀ * (expChar y x₀)⁻¹ := by rw [heq]
      _ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hinn : ⟪y, x⟫_ℝ - ⟪y, x₀⟫_ℝ = c * (x i - x₀ i) := by
    rw [← inner_sub_right]
    dsimp only [y]
    rw [inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [hinn] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨k, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcmp : ((-(c * (x i - x₀ i)) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((-(c * (x i - x₀ i)) : ℝ) : ℂ)
          = -(2 * Real.pi * Complex.I) * ((c * (x i - x₀ i) : ℝ) : ℂ) := by push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
  exact Complex.ofReal_inj.mp hcmp

private lemma not_rational_sqrt_two_of_two_int {c : ℝ} (hc : 0 < c) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (h1 : ∃ k₁ : ℤ, -(c * Δ) = k₁) (h2 : ∃ k₂ : ℤ, -(c * Real.sqrt 2 / 2 * Δ) = k₂) : False := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero, neg_eq_zero] at hk₁
    exact (mul_ne_zero hc.ne' hΔ) hk₁
  have hk₁_real : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₁_ne
  have hmul : (Real.sqrt 2 : ℝ) * (k₁ : ℝ) = ((2 * k₂ : ℤ) : ℝ) := by
    calc Real.sqrt 2 * (k₁ : ℝ) = Real.sqrt 2 * (-(c * Δ)) := by rw [hk₁]
      _ = 2 * (-(c * Real.sqrt 2 / 2 * Δ)) := by ring
      _ = 2 * (k₂ : ℝ) := by rw [hk₂]
      _ = ((2 * k₂ : ℤ) : ℝ) := by push_cast; ring
  have hrat : Real.sqrt 2 = ((2 * k₂ : ℤ) : ℝ) / (k₁ : ℝ) := (eq_div_iff hk₁_real).mpr hmul
  exact irrational_sqrt_two.ne_rational (2 * k₂) k₁ hrat

private lemma fourierMeasure_norm_eq_one_near_zero_of_conv {d : ℕ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ₁ l.1))
    (hspec : IsSpectralPair (μ₁ ∗ μ₂) Λ)
    {l₀ : EuclideanSpace ℝ (Fin d)} (hl₀ : l₀ ∈ Λ)
    {δ : ℝ} (hδ : ∀ y : EuclideanSpace ℝ (Fin d), dist y 0 < δ →
      dist (fourierMeasure μ₁ y) (fourierMeasure μ₁ 0) < 1 / 2)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < δ) :
    ‖fourierMeasure μ₂ y‖ = 1 := by
  have horth_conv := orthonormal_conv_of_orthonormal_left (μ₂ := μ₂) horth
  have hy_ne0 : fourierMeasure μ₁ y ≠ 0 := by
    have hclose := hδ y (by simpa [dist_zero_right] using hy)
    rw [fourierMeasure_zero_eq_one, dist_eq_norm] at hclose
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hclose; norm_num at hclose
  let ξ : EuclideanSpace ℝ (Fin d) := y - l₀
  have hsum_conv : spectralSum (μ₁ ∗ μ₂) Λ ξ = 1 :=
    (isSpectralPair_iff_spectralSum_eq_one (μ₁ ∗ μ₂) Λ).mp hspec ξ
  have hsum_le1 : spectralSum μ₁ Λ ξ ≤ 1 := spectralSum_le_one_of_orthonormal horth ξ
  have hs1 := summable_norm_fourierMeasure_sq_of_orthonormal horth ξ
  have hs2 := summable_norm_fourierMeasure_sq_of_orthonormal horth_conv ξ
  have hterm_le : ∀ l : Λ,
      ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2 ≤ ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 := fun l ↦ by
    rw [fourierMeasure_conv, norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_fourierMeasure_le_one μ₂ (ξ + l.1)))
  have hdiff_nonneg : 0 ≤ ∑' l : Λ,
      (‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 - ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2) :=
    tsum_nonneg fun l ↦ sub_nonneg.mpr (hterm_le l)
  have hdiff_zero : ∑' l : Λ,
      (‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 - ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2) = 0 := by
    have hsub : ∑' l : Λ,
        (‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 - ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2) =
        spectralSum μ₁ Λ ξ - spectralSum (μ₁ ∗ μ₂) Λ ξ := hs1.tsum_sub hs2
    have hle0 : spectralSum μ₁ Λ ξ - spectralSum (μ₁ ∗ μ₂) Λ ξ ≤ 0 := by linarith
    linarith [hdiff_nonneg, hsub, hle0]
  have hall : ∀ l : Λ,
      ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 - ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2 = 0 := by
    intro l
    have hnn : ∀ i : Λ,
        0 ≤ ‖fourierMeasure μ₁ (ξ + i.1)‖ ^ 2 - ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + i.1)‖ ^ 2 :=
      fun i ↦ sub_nonneg.mpr (hterm_le i)
    have hle := (hs1.sub hs2).le_tsum l (fun i _ ↦ hnn i)
    linarith [hnn l]
  have hl := hall ⟨l₀, hl₀⟩
  have hξl : ξ + l₀ = y := by simp [ξ]
  rw [hξl, fourierMeasure_conv, norm_mul, mul_pow, sub_eq_zero] at hl
  have hsq1 : ‖fourierMeasure μ₂ y‖ ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne0)) (by linarith)
  nlinarith [norm_nonneg (fourierMeasure μ₂ y)]

/-- **Dai–He–Lau convolution non-spectrality**: if `Λ` is orthonormal in `L^2(μ₁)` and `μ₂` is not
a Dirac mass, then `(μ₁ ∗ μ₂, Λ)` is never a spectral pair. -/
theorem not_isSpectralPair_conv_of_orthonormal_left {d : ℕ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hndirac : ∀ x : EuclideanSpace ℝ (Fin d), μ₂ ≠ Measure.dirac x)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ₁ l.1)) :
    ¬ IsSpectralPair (μ₁ ∗ μ₂) Λ := by
  intro hspec
  rcases Set.eq_empty_or_nonempty Λ with rfl | ⟨l₀, hl₀⟩
  · have h0 := (isSpectralPair_iff_spectralSum_eq_one (μ₁ ∗ μ₂) ∅).mp hspec 0
    rw [spectralSum_empty] at h0
    norm_num at h0
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_fourierMeasure μ₁).continuousAt (1 / 2) (by norm_num)
  have hnorm_mu2 : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ → ‖fourierMeasure μ₂ y‖ = 1 :=
    fun y hy ↦ fourierMeasure_norm_eq_one_near_zero_of_conv horth hspec hl₀ hδ hy
  let y₁ : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ (δ / 2) • EuclideanSpace.single i 1
  let y₂ : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (δ / 2 * Real.sqrt 2 / 2) • EuclideanSpace.single i 1
  have hsingle_norm : ∀ i : Fin d,
      ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := fun i ↦ by
    simp
  have hy₁_norm : ∀ i, ‖y₁ i‖ < δ := fun i ↦ by
    have hpos : 0 ≤ δ / 2 := by positivity
    simp only [y₁, norm_smul, Real.norm_of_nonneg hpos, hsingle_norm, mul_one]; linarith
  have hy₂_norm : ∀ i, ‖y₂ i‖ < δ := fun i ↦ by
    have hpos : 0 ≤ δ / 2 * Real.sqrt 2 / 2 := by positivity
    simp only [y₂, norm_smul, Real.norm_of_nonneg hpos, hsingle_norm, mul_one]
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hae_all : ∀ᵐ x ∂μ₂, ∀ i : Fin d,
      expChar (y₁ i) x = fourierMeasure μ₂ (y₁ i) ∧
        expChar (y₂ i) x = fourierMeasure μ₂ (y₂ i) := by
    rw [ae_all_iff]
    intro i
    exact (ae_expChar_eq_of_norm_fourierMeasure_eq_one (hnorm_mu2 (y₁ i) (hy₁_norm i))).and
      (ae_expChar_eq_of_norm_fourierMeasure_eq_one (hnorm_mu2 (y₂ i) (hy₂_norm i)))
  obtain ⟨x₀, hx₀⟩ := hae_all.exists
  have hae_eq : ∀ᵐ x ∂μ₂, x = x₀ := by
    filter_upwards [hae_all] with x hx
    ext i
    by_contra hne
    exact not_rational_sqrt_two_of_two_int (by positivity : 0 < δ / 2) (sub_ne_zero.mpr hne)
      (int_of_expChar_single_eq ((hx i).1.trans (hx₀ i).1.symm))
      (by
        obtain ⟨k₂, hk₂⟩ := int_of_expChar_single_eq ((hx i).2.trans (hx₀ i).2.symm)
        refine ⟨k₂, ?_⟩
        linarith)
  exact hndirac x₀ (measure_eq_dirac_of_ae_eq' hae_eq)

end ConvolutionNonSpectral

/-! ### 5. Wu's spectral factorization theorem in 1D -/

section WuFactorization

private lemma linearIndependent_expChar_of_orthonormal {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : μ (S : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d)}
    (horth : Orthonormal ℂ (fun i : ι ↦ expCharLp μ (f i))) :
    LinearIndependent ℂ (fun i : ι ↦ fun x : S ↦ expChar (f i) x.1) := by
  classical
  rw [linearIndependent_iff']
  intro t α hsum i hi
  have hL2 : ∑ j ∈ t, α j • expCharLp μ (f j) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hae_sum : ∀ u : Finset ι, ((∑ j ∈ u, α j • expCharLp μ (f j) : Lp ℂ 2 μ) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] fun x ↦ ∑ j ∈ u, α j * expChar (f j) x := by
      have hterm : ∀ j : ι, ((α j • expCharLp μ (f j) : Lp ℂ 2 μ) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] fun x ↦ α j * expChar (f j) x := fun j ↦ by
        filter_upwards [Lp.coeFn_smul (α j) (expCharLp μ (f j)), expCharLp_ae_eq μ (f j)] with
          x hsmul hfa
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hfa]
      intro u
      induction u using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x _
        simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (α a • expCharLp μ (f a)) (∑ j ∈ s, α j • expCharLp μ (f j)),
          hterm a, ih] with x hadd ha_eq hs_eq
        rw [hadd, Pi.add_apply, ha_eq, hs_eq, Finset.sum_insert ha]
    filter_upwards [hae_sum t, ae_iff.mpr hS] with x hx1 hxS
    have hxval := congrFun hsum ⟨x, hxS⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxval
    rw [hx1, hxval]; rfl
  have hli := horth.linearIndependent
  rw [linearIndependent_iff'] at hli
  exact hli t α hL2 i hi

/-- **Wu's spectral factorization theorem in 1D (with constant-modulus fiber spectrum)**: under
the hypotheses of `isSpectralMeasure_both_of_conv_finite_support`, `μ₁` is spectral and `μ₂`
admits a spectrum `Λ₂` along which `ξ ↦ ‖fourierMeasure μ₁ (ξ + l)‖` is independent of `l ∈ Λ₂`. -/
theorem isSpectralMeasure_both_and_const_norm_of_conv_finite_support
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfin : ∃ S : Finset (EuclideanSpace ℝ (Fin 1)), μ₁ (S : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = 0)
    (hcomp : ∃ R : ℝ, 0 ≤ R ∧ μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hspec : IsSpectralMeasure (μ₁ ∗ μ₂))
    (hcond : ∀ l₁ l₂ : EuclideanSpace ℝ (Fin 1),
      fourierMeasure μ₂ l₁ = 0 → fourierMeasure μ₁ l₁ ≠ 0 →
      fourierMeasure μ₂ l₂ = 0 → fourierMeasure μ₁ l₂ ≠ 0 →
      fourierMeasure (μ₁ ∗ μ₂) (l₁ - l₂) = 0 →
      fourierMeasure μ₂ (l₁ - l₂) = 0 ∧ fourierMeasure μ₁ (l₁ - l₂) ≠ 0) :
    IsSpectralMeasure μ₁ ∧
      ∃ Λ₂ : Set (EuclideanSpace ℝ (Fin 1)), IsSpectralPair μ₂ Λ₂ ∧
        ∀ l₁ ∈ Λ₂, ∀ l₂ ∈ Λ₂, ∀ ξ : EuclideanSpace ℝ (Fin 1),
          ‖fourierMeasure μ₁ (ξ + l₁)‖ = ‖fourierMeasure μ₁ (ξ + l₂)‖ := by
  classical
  obtain ⟨S, hS⟩ := hfin
  obtain ⟨R, hR, hsupp₂⟩ := hcomp
  obtain ⟨Λ, hΛ⟩ := hspec
  have hΛ_ne : Λ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 := (isSpectralPair_iff_spectralSum_eq_one (μ₁ ∗ μ₂) Λ).mp hΛ 0
    rw [hne, spectralSum_empty] at h0
    norm_num at h0
  let rel : Λ → Λ → Prop := fun a b ↦
    a = b ∨ (fourierMeasure μ₂ (a.1 - b.1) = 0 ∧ fourierMeasure μ₁ (a.1 - b.1) ≠ 0)
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨h2, h1⟩)
      · exact Or.inl rfl
      · right
        rw [show b.1 - a.1 = -(a.1 - b.1) by abel, fourierMeasure_neg, fourierMeasure_neg,
          star_eq_zero, ne_eq, star_eq_zero]
        exact ⟨h2, h1⟩
    · rintro a b c hab hbc
      by_cases hac : a = c
      · exact Or.inl hac
      rcases hab with rfl | ⟨ha2, ha1⟩
      · exact hbc
      rcases hbc with rfl | ⟨hb2, hb1⟩
      · exact Or.inr ⟨ha2, ha1⟩
      have hcb2 : fourierMeasure μ₂ (c.1 - b.1) = 0 := by
        rw [show c.1 - b.1 = -(b.1 - c.1) by abel, fourierMeasure_neg, star_eq_zero]; exact hb2
      have hcb1 : fourierMeasure μ₁ (c.1 - b.1) ≠ 0 := by
        rw [show c.1 - b.1 = -(b.1 - c.1) by abel, fourierMeasure_neg, ne_eq, star_eq_zero]
        exact hb1
      have hconv0 : fourierMeasure (μ₁ ∗ μ₂) ((a.1 - b.1) - (c.1 - b.1)) = 0 := by
        rw [show (a.1 - b.1) - (c.1 - b.1) = a.1 - c.1 by abel]
        exact (orthonormal_expCharLp_iff (μ₁ ∗ μ₂) Λ).mp hΛ.orthonormal c.1 c.2 a.1 a.2
          (fun h ↦ hac (Subtype.ext h.symm))
      have hc := hcond (a.1 - b.1) (c.1 - b.1) ha2 ha1 hcb2 hcb1 hconv0
      rw [show (a.1 - b.1) - (c.1 - b.1) = a.1 - c.1 by abel] at hc
      exact Or.inr hc
  let st : Setoid Λ := ⟨rel, hrel_equiv⟩
  let Q := Quotient st
  let C : Q → Set (EuclideanSpace ℝ (Fin 1)) := fun q ↦
    {x | ∃ a : Λ, Quotient.mk st a = q ∧ a.1 = x}
  have hC_ne : ∀ q : Q, (C q).Nonempty := fun q ↦
    ⟨(Quotient.out q).1, Quotient.out q, Quotient.out_eq q, rfl⟩
  have hC_sub : ∀ q : Q, C q ⊆ Λ := by rintro q x ⟨a, _, rfl⟩; exact a.2
  have hC_orth2 : ∀ q : Q, Orthonormal ℂ (fun l : C q ↦ expCharLp μ₂ l.1) := by
    intro q; rw [orthonormal_expCharLp_iff]
    rintro x₁ ⟨a₁, hq₁, rfl⟩ x₂ ⟨a₂, hq₂, rfl⟩ hne
    rcases Quotient.exact (hq₂.trans hq₁.symm) with heq | ⟨h2, _⟩
    · exact False.elim (hne (congrArg Subtype.val heq).symm)
    · exact h2
  have hcross_orth1 : ∀ f : Q → EuclideanSpace ℝ (Fin 1), (∀ q, f q ∈ C q) →
      Orthonormal ℂ (fun q : Q ↦ expCharLp μ₁ (f q)) := by
    intro f hf
    refine ⟨fun q ↦ by simp, fun q₁ q₂ hne ↦ ?_⟩
    obtain ⟨a₁, hq₁, ha₁⟩ := hf q₁
    obtain ⟨a₂, hq₂, ha₂⟩ := hf q₂
    have hnrel : ¬ rel a₂ a₁ := fun hr ↦ hne (hq₂.symm.trans ((Quotient.sound hr).trans hq₁)).symm
    have ha_ne : a₂.1 ≠ a₁.1 := fun heq ↦ hnrel (Or.inl (Subtype.ext heq))
    have hconv0 : fourierMeasure (μ₁ ∗ μ₂) (f q₂ - f q₁) = 0 := by
      rw [← ha₁, ← ha₂]
      exact (orthonormal_expCharLp_iff (μ₁ ∗ μ₂) Λ).mp hΛ.orthonormal a₁.1 a₁.2 a₂.1 a₂.2 ha_ne.symm
    rw [fourierMeasure_conv, mul_eq_zero] at hconv0
    have h1_zero : fourierMeasure μ₁ (f q₂ - f q₁) = 0 := by
      rcases hconv0 with h1 | h2
      · exact h1
      · by_contra h1ne; apply hnrel; right; rw [ha₁, ha₂]; exact ⟨h2, h1ne⟩
    rw [inner_expCharLp, h1_zero]
  have hQ_fin : Finite Q := by
    let rep : Q → EuclideanSpace ℝ (Fin 1) := fun q ↦ (Quotient.out q).1
    have hrep_orth : Orthonormal ℂ (fun q : Q ↦ expCharLp μ₁ (rep q)) :=
      hcross_orth1 rep (fun q ↦ ⟨Quotient.out q, Quotient.out_eq q, rfl⟩)
    by_contra hinf
    have : Infinite Q := not_finite_iff_infinite.mp hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq Q (S.card + 1)
    let fT : T → EuclideanSpace ℝ (Fin 1) := fun q ↦ rep q.1
    have hT_orth : Orthonormal ℂ (fun q : T ↦ expCharLp μ₁ (fT q)) :=
      hrep_orth.comp Subtype.val Subtype.val_injective
    have hli := linearIndependent_expChar_of_orthonormal hS hT_orth
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hT, Module.finrank_pi, Fintype.card_coe] at hcard
    omega
  have : Fintype Q := Fintype.ofFinite Q
  have hQ_ne : Nonempty Q := ⟨Quotient.mk st ⟨hΛ_ne.some, hΛ_ne.some_mem⟩⟩
  let P : Q → EuclideanSpace ℝ (Fin 1) → ℝ := fun q ξ ↦
    ⨆ l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2
  have hP_bdd : ∀ q ξ, BddAbove (Set.range fun l : C q ↦ ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2) :=
    fun q ξ ↦ ⟨1, by
      rintro _ ⟨l, rfl⟩
      have h1 : ‖fourierMeasure μ₁ (ξ + l.1)‖ ≤ 1 := norm_fourierMeasure_le_one μ₁ (ξ + l.1)
      exact (sq_le_one_iff₀ (norm_nonneg (fourierMeasure μ₁ (ξ + l.1)))).mpr h1⟩
  have hP_le : ∀ q ξ (l : C q), ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 ≤ P q ξ := fun q ξ l ↦
    le_ciSup (hP_bdd q ξ) l
  have hP_nonneg : ∀ q ξ, 0 ≤ P q ξ := fun q ξ ↦
    (sq_nonneg _).trans (hP_le q ξ ⟨(hC_ne q).some, (hC_ne q).some_mem⟩)
  have hP_sum_le : ∀ ξ, ∑ q : Q, P q ξ ≤ 1 := by
    intro ξ
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (∑ q : Q, P q ξ - 1) / (2 * Fintype.card Q)
    have hQpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    have hε : 0 < ε := by positivity
    have hex_f : ∀ q : Q, ∃ l : C q, P q ξ - ε < ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 := fun q ↦ by
      have : Nonempty (C q) := ⟨⟨(hC_ne q).some, (hC_ne q).some_mem⟩⟩
      exact exists_lt_of_lt_ciSup (by linarith)
    choose f hf using hex_f
    have horth_f := hcross_orth1 (fun q ↦ (f q).1) (fun q ↦ (f q).2)
    have hbessel : ∑ q : Q, ‖fourierMeasure μ₁ (ξ + (f q).1)‖ ^ 2 ≤ 1 := by
      have h1 := horth_f.sum_inner_products_le (expCharLp μ₁ (-ξ)) (s := Finset.univ)
      have hnorm : ‖expCharLp μ₁ (-ξ)‖ ^ 2 = 1 := by simp
      rw [hnorm] at h1
      refine (Finset.sum_le_sum fun q _ ↦ ?_).trans h1
      rw [inner_expCharLp, show -ξ - (f q).1 = -(ξ + (f q).1) by abel, fourierMeasure_neg,
        norm_star]
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun q _ ↦ hf q)
    have hsum_sub : ∑ q : Q, (P q ξ - ε) = ∑ q : Q, P q ξ - Fintype.card Q * ε := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcalc : (Fintype.card Q : ℝ) * ε = (∑ q : Q, P q ξ - 1) / 2 := by
      dsimp only [ε]; field_simp [hQpos.ne']
    linarith
  let hequiv : (Σ q : Q, C q) ≃ Λ :=
    { toFun := fun p ↦ ⟨p.2.1, hC_sub p.1 p.2.2⟩
      invFun := fun a ↦ ⟨Quotient.mk st a, ⟨a.1, a, rfl, rfl⟩⟩
      left_inv := fun ⟨q, ⟨x, a, hq, hax⟩⟩ ↦ by subst hax; subst hq; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpart_eq : ∀ ξ, ∑ q : Q, P q ξ = 1 ∧
      (∀ q : Q, P q ξ * spectralSum μ₂ (C q) ξ = P q ξ) ∧
      (∀ q : Q, ∑' l : C q, (P q ξ - ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2) *
        ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 = 0) := by
    intro ξ
    let g : Λ → ℝ := fun l ↦ ‖fourierMeasure (μ₁ ∗ μ₂) (ξ + l.1)‖ ^ 2
    have hs_conv : Summable g := summable_norm_fourierMeasure_sq_of_orthonormal hΛ.orthonormal ξ
    have hs_sigma : Summable (fun p : Σ q : Q, C q ↦ g (hequiv p)) :=
      (Equiv.summable_iff hequiv).mpr hs_conv
    have hs_q : ∀ q : Q, Summable fun l : C q ↦ g (hequiv ⟨q, l⟩) :=
      fun q ↦ hs_sigma.comp_injective (fun _ _ h ↦ by cases h; rfl)
    have hs2_q : ∀ q : Q, Summable fun l : C q ↦ ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 :=
      fun q ↦ summable_norm_fourierMeasure_sq_of_orthonormal (hC_orth2 q) ξ
    have hspec_one := (isSpectralPair_iff_spectralSum_eq_one (μ₁ ∗ μ₂) Λ).mp hΛ ξ
    have hg_prod : ∀ q : Q, ∀ l : C q,
        g (hequiv ⟨q, l⟩) = ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 :=
      fun q l ↦ by
        have hval : (hequiv ⟨q, l⟩).1 = l.1 := by dsimp [hequiv]
        dsimp only [g]
        rw [hval, fourierMeasure_conv, norm_mul, mul_pow]
    have hsigma_eq : spectralSum (μ₁ ∗ μ₂) Λ ξ =
        ∑ q : Q, ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 *
          ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 := by
      change ∑' l : Λ, g l = _
      rw [← Equiv.tsum_eq hequiv g, hs_sigma.tsum_sigma' hs_q, tsum_fintype]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1; ext l; exact hg_prod q l
    have hq_le_P : ∀ q : Q,
        ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 ≤
          P q ξ * spectralSum μ₂ (C q) ξ := fun q ↦ by
      have hs_lhs : Summable fun l : C q ↦
          ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 := by
        simpa only [hg_prod q] using hs_q q
      have hle := hs_lhs.tsum_le_tsum
        (fun l ↦ mul_le_mul_of_nonneg_right (hP_le q ξ l) (sq_nonneg _))
        ((hs2_q q).mul_left (P q ξ))
      rw [tsum_mul_left] at hle
      exact hle
    have hq_P_le : ∀ q : Q, P q ξ * spectralSum μ₂ (C q) ξ ≤ P q ξ := fun q ↦
      mul_le_of_le_one_right (hP_nonneg q ξ) (spectralSum_le_one_of_orthonormal (hC_orth2 q) ξ)
    have hone_le_mid : 1 ≤ ∑ q : Q, P q ξ * spectralSum μ₂ (C q) ξ := by
      calc 1 = spectralSum (μ₁ ∗ μ₂) Λ ξ := hspec_one.symm
        _ = ∑ q : Q, ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 *
              ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 := hsigma_eq
        _ ≤ ∑ q : Q, P q ξ * spectralSum μ₂ (C q) ξ := Finset.sum_le_sum fun q _ ↦ hq_le_P q
    have hP_sum_one : ∑ q : Q, P q ξ = 1 :=
      le_antisymm (hP_sum_le ξ) (hone_le_mid.trans (Finset.sum_le_sum fun q _ ↦ hq_P_le q))
    have hmid_eq : ∀ q : Q, P q ξ * spectralSum μ₂ (C q) ξ = P q ξ := by
      have hdiff0 : ∑ q : Q, (P q ξ - P q ξ * spectralSum μ₂ (C q) ξ) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsum_mid_le : ∑ q : Q, P q ξ * spectralSum μ₂ (C q) ξ ≤ ∑ q : Q, P q ξ :=
          Finset.sum_le_sum fun q _ ↦ hq_P_le q
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sub_nonneg.mpr (hq_P_le q))).mp
        hdiff0
      intro q; linarith [hzero q (Finset.mem_univ q)]
    have hinner_eq : ∀ q : Q,
        ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 =
          P q ξ * spectralSum μ₂ (C q) ξ := by
      have hdiff0 : ∑ q : Q, (P q ξ * spectralSum μ₂ (C q) ξ -
          ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 *
            ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ← hsigma_eq, hspec_one]
        have : ∑ q : Q, P q ξ * spectralSum μ₂ (C q) ξ = 1 := by
          rw [Finset.sum_congr rfl fun q _ ↦ hmid_eq q, hP_sum_one]
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sub_nonneg.mpr (hq_le_P q))).mp
        hdiff0
      intro q; linarith [hzero q (Finset.mem_univ q)]
    refine ⟨hP_sum_one, hmid_eq, fun q ↦ ?_⟩
    have hs_lhs : Summable fun l : C q ↦
        ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 := by
      simpa only [hg_prod q] using hs_q q
    have hsub_eq : (fun l : C q ↦ (P q ξ - ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2) *
        ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2) =
        fun l : C q ↦ P q ξ * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 -
          ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 := by ext l; ring
    rw [hsub_eq, ((hs2_q q).mul_left (P q ξ)).tsum_sub hs_lhs, tsum_mul_left]
    change P q ξ * spectralSum μ₂ (C q) ξ -
      ∑' l : C q, ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure μ₂ (ξ + l.1)‖ ^ 2 = 0
    rw [hinner_eq q, sub_self]
  have hspec₂_pair : ∃ q₀ : Q, IsSpectralPair μ₂ (C q₀) := by
    obtain ⟨q₀⟩ := hQ_ne
    obtain ⟨l₀, hl₀⟩ := hC_ne q₀
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_fourierMeasure μ₁).continuousAt (1 / 2) (by norm_num)
    let ρ : ℝ := δ / 2
    let C' : Set (EuclideanSpace ℝ (Fin 1)) := (· + (-l₀)) '' C q₀
    have hC'_orth : Orthonormal ℂ (fun l : C' ↦ expCharLp μ₂ l.1) := by
      rw [orthonormal_expCharLp_iff]
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
      have h2 := (orthonormal_expCharLp_iff μ₂ (C q₀)).mp (hC_orth2 q₀) x₁ hx₁ x₂ hx₂
        (fun h ↦ hne (by rw [h]))
      simpa [show x₂ + -l₀ - (x₁ + -l₀) = x₂ - x₁ by abel] using h2
    have hC'_ball : ∀ x : ℝ, |x| ≤ ρ → spectralSum μ₂ C' (eucl1 x) = 1 := by
      intro x hx
      have hx_lt : ‖eucl1 x‖ < δ := by rw [norm_eucl1]; dsimp only [ρ] at hx; linarith
      have h1_ne : fourierMeasure μ₁ (eucl1 x) ≠ 0 := by
        have hclose := hδ (by rw [dist_zero_right]; exact hx_lt)
        rw [fourierMeasure_zero_eq_one, dist_eq_norm] at hclose
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hclose; norm_num at hclose
      have hP_pos : 0 < P q₀ (eucl1 x - l₀) := by
        have hle := hP_le q₀ (eucl1 x - l₀) ⟨l₀, hl₀⟩
        rw [show eucl1 x - l₀ + l₀ = eucl1 x by abel] at hle
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr h1_ne) 2) hle
      have hmid := (hpart_eq (eucl1 x - l₀)).2.1 q₀
      have hspec_C : spectralSum μ₂ (C q₀) (eucl1 x - l₀) = 1 :=
        mul_left_cancel₀ hP_pos.ne' (by rw [hmid, mul_one])
      rwa [spectralSum_image_add_right, show eucl1 x + -l₀ = eucl1 x - l₀ by abel]
    have hpair' :=
      isSpectralPair_of_spectralSum_eq_one_on_ball hsupp₂ hC'_orth (by positivity) hC'_ball
    have himg : (· + l₀) '' C' = C q₀ := by
      ext y; simp only [C', Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
        fun hy ↦ ⟨y + -l₀, ⟨y, hy, rfl⟩, by abel⟩⟩
    exact ⟨q₀, himg ▸ hpair'.image_add_right l₀⟩
  have hdense_nonzero : ∀ l : EuclideanSpace ℝ (Fin 1),
      Dense {x : ℝ | fourierMeasure μ₂ (eucl1 x + l) ≠ 0} := by
    intro l; rw [Metric.dense_iff]; intro x₀ ε hε; by_contra hnone; push Not at hnone
    let g : ℂ → ℂ := cExpMinus μ₂ l
    have hg_an : AnalyticOnNhd ℂ g Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_cExpMinus μ₂ R hR hsupp₂ l)
    have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), g z = 0 := by
      rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
      intro s hs hs_open
      obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp hs_open (x₀ : ℂ) hs
      let r : ℝ := min (ε / 2) (δ / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      let x : ℝ := x₀ + r
      have hx_ball_r : x ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, show |x - x₀| = r by simp [x, abs_of_pos hr_pos]]
        linarith [min_le_left (ε / 2) (δ / 2)]
      have hx_ball_c : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, show |x - x₀| = r by simp [x, abs_of_pos hr_pos]]
        linarith [min_le_right (ε / 2) (δ / 2)]
      have hg_val : g (x : ℂ) = fourierMeasure μ₂ (eucl1 x + l) := by
        dsimp only [g, cExpMinus]
        rw [fourierMeasure_def]
        refine integral_congr_ae (ae_of_all μ₂ fun t ↦ ?_)
        rw [expChar_def]
        have hinn : ⟪eucl1 x + l, t⟫_ℝ = (x + l 0) * t 0 := by
          simpa [eucl1_coord_zero] using inner_eucl1 (x + l 0) (t 0)
        rw [hinn]; push_cast; ring
      refine ⟨(x : ℂ), hδs hx_ball_c, ?_, ?_⟩
      · rw [hg_val]
        by_contra hne0
        have hmem : x ∈ Metric.ball x₀ ε ∩ {x : ℝ | fourierMeasure μ₂ (eucl1 x + l) ≠ 0} :=
          ⟨hx_ball_r, hne0⟩
        rw [hnone] at hmem
        exact hmem
      · change (x : ℂ) ≠ (x₀ : ℂ)
        rw [ne_eq, Complex.ofReal_inj]; linarith
    have hg_zero : g = 0 := hg_an.eq_of_frequently_eq analyticOnNhd_const hfreq
    have hg_one : g ((-l 0 : ℝ) : ℂ) = 1 := by dsimp only [g, cExpMinus]; simp
    exact one_ne_zero (by rw [← hg_one, hg_zero, Pi.zero_apply] : (1 : ℂ) = 0)
  have hconst : ∀ q : Q, ∀ l₁ ∈ C q, ∀ l₂ ∈ C q, ∀ ξ : EuclideanSpace ℝ (Fin 1),
      ‖fourierMeasure μ₁ (ξ + l₁)‖ ^ 2 = ‖fourierMeasure μ₁ (ξ + l₂)‖ ^ 2 := by
    intro q l₁ hl₁ l₂ hl₂ ξ
    have h_eq_on : ∀ x ∈ ({x : ℝ | fourierMeasure μ₂ (eucl1 x + l₁) ≠ 0} ∩
        {x : ℝ | fourierMeasure μ₂ (eucl1 x + l₂) ≠ 0}),
        ‖fourierMeasure μ₁ (eucl1 x + l₁)‖ ^ 2 = ‖fourierMeasure μ₁ (eucl1 x + l₂)‖ ^ 2 := by
      rintro x ⟨hx₁, hx₂⟩
      have htsum0 := (hpart_eq (eucl1 x)).2.2 q
      have hs2_q := summable_norm_fourierMeasure_sq_of_orthonormal (hC_orth2 q) (eucl1 x)
      have hs_term : Summable fun l : C q ↦
          (P q (eucl1 x) - ‖fourierMeasure μ₁ (eucl1 x + l.1)‖ ^ 2) *
            ‖fourierMeasure μ₂ (eucl1 x + l.1)‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (sub_nonneg.mpr (hP_le q (eucl1 x) l)) (sq_nonneg _))
          (fun l ↦ mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
          (hs2_q.mul_left (P q (eucl1 x)))
      have hall : ∀ l : C q,
          (P q (eucl1 x) - ‖fourierMeasure μ₁ (eucl1 x + l.1)‖ ^ 2) *
            ‖fourierMeasure μ₂ (eucl1 x + l.1)‖ ^ 2 = 0 := by
        intro l
        have hnn : ∀ i : C q,
            0 ≤ (P q (eucl1 x) - ‖fourierMeasure μ₁ (eucl1 x + i.1)‖ ^ 2) *
              ‖fourierMeasure μ₂ (eucl1 x + i.1)‖ ^ 2 :=
          fun i ↦ mul_nonneg (sub_nonneg.mpr (hP_le q (eucl1 x) i)) (sq_nonneg _)
        have hle := hs_term.le_tsum l (fun i _ ↦ hnn i)
        linarith [hnn l]
      have hP1 : P q (eucl1 x) - ‖fourierMeasure μ₁ (eucl1 x + l₁)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (hall ⟨l₁, hl₁⟩)).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₁))
      have hP2 : P q (eucl1 x) - ‖fourierMeasure μ₁ (eucl1 x + l₂)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (hall ⟨l₂, hl₂⟩)).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₂))
      linarith
    have hU₁_open : IsOpen {x : ℝ | fourierMeasure μ₂ (eucl1 x + l₁) ≠ 0} :=
      isOpen_ne_fun ((continuous_fourierMeasure μ₂).comp
        (eucl1Equiv.continuous.add continuous_const)) continuous_const
    have hdense_inter : Dense ({x : ℝ | fourierMeasure μ₂ (eucl1 x + l₁) ≠ 0} ∩
        {x : ℝ | fourierMeasure μ₂ (eucl1 x + l₂) ≠ 0}) := by
      rw [Metric.dense_iff]
      intro x₀ ε hε
      obtain ⟨y, hyball, hyU₁⟩ :=
        (hdense_nonzero l₁).inter_open_nonempty (Metric.ball x₀ ε) Metric.isOpen_ball
          ⟨x₀, Metric.mem_ball_self hε⟩
      have hopen_int : IsOpen (Metric.ball x₀ ε ∩
          {x : ℝ | fourierMeasure μ₂ (eucl1 x + l₁) ≠ 0}) :=
        Metric.isOpen_ball.inter hU₁_open
      obtain ⟨z, hz_int, hzU₂⟩ :=
        (hdense_nonzero l₂).inter_open_nonempty _ hopen_int ⟨y, hyball, hyU₁⟩
      exact ⟨z, ⟨hz_int.1, hz_int.2, hzU₂⟩⟩
    have hc : ∀ l : EuclideanSpace ℝ (Fin 1),
        Continuous fun x : ℝ ↦ ‖fourierMeasure μ₁ (eucl1 x + l)‖ ^ 2 := fun l ↦ by
      have hcont : Continuous fun x : ℝ ↦ fourierMeasure μ₁ (eucl1 x + l) :=
        (continuous_fourierMeasure μ₁).comp (eucl1Equiv.continuous.add continuous_const)
      fun_prop
    have hall_real : ∀ x : ℝ,
        ‖fourierMeasure μ₁ (eucl1 x + l₁)‖ ^ 2 = ‖fourierMeasure μ₁ (eucl1 x + l₂)‖ ^ 2 :=
      fun x ↦ ((isClosed_eq (hc l₁) (hc l₂)).closure_subset_iff.mpr h_eq_on)
        (hdense_inter.closure_eq ▸ mem_univ x)
    simpa [eucl1_coord_zero] using hall_real (ξ 0)
  have hspec₁ : IsSpectralMeasure μ₁ := by
    let rep : Q → EuclideanSpace ℝ (Fin 1) := fun q ↦ (Quotient.out q).1
    have hrep_mem : ∀ q : Q, rep q ∈ C q := fun q ↦ ⟨Quotient.out q, Quotient.out_eq q, rfl⟩
    have hrep_inj : Function.Injective rep := fun q₁ q₂ heq ↦ by
      have h1 := hrep_mem q₁; have h2 := hrep_mem q₂; rw [heq] at h1
      obtain ⟨a₁, hq₁, ha₁⟩ := h1; obtain ⟨a₂, hq₂, ha₂⟩ := h2
      rw [← hq₁, ← hq₂, Subtype.ext (ha₁.trans ha₂.symm)]
    refine ⟨Set.range rep, ?_⟩
    rw [isSpectralPair_iff_spectralSum_eq_one]
    intro ξ
    let e : Q ≃ Set.range rep := Equiv.ofBijective (fun q ↦ ⟨rep q, q, rfl⟩)
      ⟨fun _ _ h ↦ hrep_inj (congrArg (fun x : Set.range rep ↦ x.1) h),
        fun ⟨_, q, rfl⟩ ↦ ⟨q, rfl⟩⟩
    have hsum_eq : spectralSum μ₁ (Set.range rep) ξ =
        ∑ q : Q, ‖fourierMeasure μ₁ (ξ + rep q)‖ ^ 2 := by
      rw [spectralSum_def, ← e.tsum_eq (fun l : Set.range rep ↦ ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2),
        tsum_fintype]
      rfl
    have hP_eq : ∀ q : Q, P q ξ = ‖fourierMeasure μ₁ (ξ + rep q)‖ ^ 2 := fun q ↦ by
      have : Nonempty (C q) := ⟨⟨rep q, hrep_mem q⟩⟩
      have hfun : (fun l : C q ↦ ‖fourierMeasure μ₁ (ξ + l.1)‖ ^ 2) =
          fun _ ↦ ‖fourierMeasure μ₁ (ξ + rep q)‖ ^ 2 := by
        ext l; exact hconst q l.1 l.2 (rep q) (hrep_mem q) ξ
      dsimp only [P]; rw [hfun, ciSup_const]
    rw [hsum_eq]; simp_rw [← hP_eq]; exact (hpart_eq ξ).1
  obtain ⟨q₀, hq₀⟩ := hspec₂_pair
  refine ⟨hspec₁, C q₀, hq₀, fun l₁ hl₁ l₂ hl₂ ξ ↦ ?_⟩
  have hsq := hconst q₀ l₁ hl₁ l₂ hl₂ ξ
  nlinarith [norm_nonneg (fourierMeasure μ₁ (ξ + l₁)), norm_nonneg (fourierMeasure μ₁ (ξ + l₂))]

/-- **Wu's spectral factorization theorem in 1D**: if `μ₁, μ₂` are Borel probability measures on
`EuclideanSpace ℝ (Fin 1)` with `μ₁` finitely supported and `μ₂` compactly supported, if `μ₁ ∗ μ₂`
is spectral, and if the difference-zero separation condition holds, then both `μ₁` and `μ₂` are
spectral measures. -/
theorem isSpectralMeasure_both_of_conv_finite_support
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfin : ∃ S : Finset (EuclideanSpace ℝ (Fin 1)), μ₁ (S : Set (EuclideanSpace ℝ (Fin 1)))ᶜ = 0)
    (hcomp : ∃ R : ℝ, 0 ≤ R ∧ μ₂ (Metric.closedBall 0 R)ᶜ = 0)
    (hspec : IsSpectralMeasure (μ₁ ∗ μ₂))
    (hcond : ∀ l₁ l₂ : EuclideanSpace ℝ (Fin 1),
      fourierMeasure μ₂ l₁ = 0 → fourierMeasure μ₁ l₁ ≠ 0 →
      fourierMeasure μ₂ l₂ = 0 → fourierMeasure μ₁ l₂ ≠ 0 →
      fourierMeasure (μ₁ ∗ μ₂) (l₁ - l₂) = 0 →
      fourierMeasure μ₂ (l₁ - l₂) = 0 ∧ fourierMeasure μ₁ (l₁ - l₂) ≠ 0) :
    IsSpectralMeasure μ₁ ∧ IsSpectralMeasure μ₂ :=
  let ⟨h1, Λ₂, hΛ₂, _⟩ :=
    isSpectralMeasure_both_and_const_norm_of_conv_finite_support hfin hcomp hspec hcond
  ⟨h1, Λ₂, hΛ₂⟩

end WuFactorization

end MeasureTheory
