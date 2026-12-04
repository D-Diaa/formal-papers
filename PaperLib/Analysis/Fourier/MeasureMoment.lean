module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# Positive-Kernel $L^6$ Fourier Moment Inequalities for Finite Borel Measures

Two-sided estimates comparing the truncated $L^6$ Fourier moment
$\int_{B(0, R)} |\widehat{\mu}(\xi)|^6\,\mathrm{d}\xi$ of a finite Borel measure $\mu$ on
`EuclideanSpace ℝ (Fin d)` to the $R^{-1}$-scale six-fold additive energy
$\mu^{\otimes 6}\bigl(\{p \in (\mathbb{R}^d)^6 : \|p_0 + p_1 + p_2 - p_3 - p_4 - p_5\| \le
\alpha / R\}\bigr)$.

1. **Positive-kernel test functions** (`exists_positive_fourier_kernel`): smooth, compactly
   supported, even, nonnegative real test functions $\varphi$ whose Fourier transform
   $\widehat{\varphi}$ is real, everywhere nonnegative, and uniformly bounded below by a positive
   constant on the closed unit ball.
2. **Fubini–Plancherel duality** (`integral_fourierMeasure_mul_fourier_scale`): for any finite
   Borel measure $\nu$, smooth compactly supported even $\varphi$, and $R > 0$,
   $\int \widehat{\nu}(\xi)\,\widehat{\varphi}(R^{-1}\xi)\,\mathrm{d}\xi =
   R^d \int \varphi(R x)\,\mathrm{d}\nu(x)$.
3. **Six-fold symmetrized convolution** (`sixFoldSymmMeasure`): identifying
   $\widehat{\nu_{\mu, 6}}(\xi) = |\widehat{\mu}(\xi)|^6$ and equating $\nu_{\mu, 6}$ with the
   pushforward of $\mu^{\otimes 6}$ under $p \mapsto p_0 + p_1 + p_2 - p_3 - p_4 - p_5$.
4. **Two-sided $L^6$ moment inequalities**:
   - Upper bound on open and closed balls (`exists_const_integral_norm_fourierMeasure_pow_six_le`,
     `exists_const_integral_closedBall_norm_fourierMeasure_pow_six_le`).
   - Matching lower bound on open balls (`exists_const_le_integral_norm_fourierMeasure_pow_six`).
5. **Nontrivial Dirac witnesses**: exact scaling `volume.real (Metric.ball 0 R)` for
   `Measure.dirac 0` and active non-vacuity checks confirming that both upper and lower bounds are
   strictly positive and match the $R^d$ volume scaling.

## Main declarations

* `MeasureTheory.exists_positive_fourier_kernel`
* `MeasureTheory.integral_fourierMeasure_mul_fourier_scale`
* `MeasureTheory.exists_const_integral_norm_fourierMeasure_pow_six_le`
* `MeasureTheory.exists_const_integral_closedBall_norm_fourierMeasure_pow_six_le`
* `MeasureTheory.exists_const_le_integral_norm_fourierMeasure_pow_six`
* `MeasureTheory.integral_ball_norm_fourierMeasure_dirac_zero_pow_six`
* `MeasureTheory.pi_dirac_zero_sixFoldDiff_toReal`
* `MeasureTheory.integral_ball_norm_fourierMeasure_dirac_zero_pow_six_eq_pow_mul`
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### Helper lemmas on Euclidean Fourier transform, scaling, and convolution -/

section Helpers

variable {d : ℕ}

private lemma expChar_eq_fourierChar_neg_inner (ξ x : EuclideanSpace ℝ (Fin d)) :
    expChar ξ x = (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by
  rw [expChar_def, Real.fourierChar_apply, real_inner_comm]
  congr 1; push_cast; ring

private lemma real_convolution_even {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfeven : ∀ x, f (-x) = f x) (x : EuclideanSpace ℝ (Fin d)) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ] f) (-x) = (f ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_neg_eq_self (fun t ↦ f t * f (-x - t)) volume]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have h1 : -x - -t = -(x - t) := by abel
  rw [hfeven t, h1, hfeven (x - t)]

private lemma real_convolution_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  exact integral_nonneg fun t ↦ mul_nonneg (hf t) (hf (x - t))

private lemma real_convolution_eq_zero_of_norm_gt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ} (hsupp : ∀ x, r < ‖x‖ → f x = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * r < ‖x‖) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x = 0 := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : r < ‖t‖
  · simp [hsupp t ht]
  · have hxt : r < ‖x - t‖ := by
      have htri := norm_le_norm_add_norm_sub' x t
      linarith
    simp [hsupp (x - t) hxt]

private lemma ofReal_convolution {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) :
    (((f ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x : ℝ) : ℂ) =
      ((fun y ↦ (f y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (f y : ℂ))) x := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
  exact integral_ofReal.symm

private lemma fourier_comp_inv_smul {f : EuclideanSpace ℝ (Fin d) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ f (ρ⁻¹ • x)) ξ = (ρ ^ d : ℂ) * 𝓕 f (ρ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ Real.fourierChar (-⟪u, ρ • ξ⟫_ℝ) • f u
  have hconv : (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.fourierChar (-⟪v, ξ⟫_ℝ) • f (ρ⁻¹ • v)) =
      fun v ↦ F (ρ⁻¹ • v) := by
    ext v
    dsimp only [F]
    have hinner : ⟪ρ⁻¹ • v, ρ • ξ⟫_ℝ = ⟪v, ξ⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hρ.ne']
    rw [hinner]
  rw [hconv, Measure.integral_comp_inv_smul_of_nonneg volume F hρ.le,
    finrank_euclideanSpace_fin, Complex.real_smul]
  norm_cast

private lemma fourier_ofReal_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    𝓕 (fun x ↦ (f x : ℂ)) 0 = ((∫ x, f x : ℝ) : ℂ) := by
  simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  exact integral_ofReal

private lemma integrable_fourier_of_contDiff_hasCompactSupport {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (𝓕 (fun x ↦ (φ x : ℂ))) := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ x : ℂ)
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hφs
  have hfc : HasCompactSupport f := hφc.comp_left Complex.ofReal_zero
  let S : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := hfc.toSchwartzMap hfs
  let FS : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 S
  have hcoe : (FS : EuclideanSpace ℝ (Fin d) → ℂ) = 𝓕 f := SchwartzMap.fourier_coe S
  rw [← hcoe]
  exact FS.integrable

private lemma continuous_uncurry_expChar :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      expChar p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ expChar p.1 p.2) =
      fun p ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪p.1, p.2⟫_ℝ : ℂ)) :=
    funext fun p ↦ expChar_def p.1 p.2
  rw [h]
  fun_prop

end Helpers

/-! ### Positive-kernel test functions -/

section PositiveKernel

variable {d : ℕ}

/-- On `EuclideanSpace ℝ (Fin d)`, there exists a smooth, compactly supported, even, nonnegative
real test function `φ` supported in `Metric.closedBall 0 A` and bounded above by `M`, whose Fourier
transform is real, everywhere nonnegative, and uniformly bounded below by `c > 0` on the closed
unit ball `Metric.closedBall 0 1`. -/
theorem exists_positive_fourier_kernel (d : ℕ) :
    ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (A c M : ℝ),
      0 < A ∧ 0 < c ∧ 0 < M ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ (-x) = φ x) ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ M) ∧
      (∀ x, A < ‖x‖ → φ x = 0) ∧
      (∀ ξ, 0 ≤ (𝓕 (fun x ↦ (φ x : ℂ)) ξ).re) ∧
      (∀ ξ, (𝓕 (fun x ↦ (φ x : ℂ)) ξ).im = 0) ∧
      (∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        c ≤ (𝓕 (fun x ↦ (φ x : ℂ)) ξ).re) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := b
  let gC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ] g
  have hgs : ContDiff ℝ ∞ g := b.contDiff
  have hgc : HasCompactSupport g := b.hasCompactSupport
  have hgi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hgCi : Integrable gC := Complex.ofRealCLM.integrable_comp hgi
  have hge : ∀ x, g (-x) = g x := fun x ↦ b.neg x
  have hgn : ∀ x, 0 ≤ g x := fun x ↦ b.nonneg
  have hgsupp : ∀ x, (2 : ℝ) < ‖x‖ → g x = 0 := fun x hx ↦ by
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    exact hx.le
  have hφ₀s : ContDiff ℝ ∞ φ₀ := hgc.contDiff_convolution_left _ hgs hgi.locallyIntegrable
  have hφ₀c : HasCompactSupport φ₀ := hgc.convolution _ hgc
  have hφ₀e : ∀ x, φ₀ (-x) = φ₀ x := real_convolution_even hge
  have hφ₀n : ∀ x, 0 ≤ φ₀ x := real_convolution_nonneg hgn
  have hφ₀supp : ∀ x, (4 : ℝ) < ‖x‖ → φ₀ x = 0 := fun x hx ↦
    real_convolution_eq_zero_of_norm_gt hgsupp (by linarith)
  have hφ₀C : (fun x ↦ (φ₀ x : ℂ)) = gC ⋆[ContinuousLinearMap.mul ℂ ℂ] gC :=
    funext ofReal_convolution
  have hgre : ∀ ξ, 𝓕 gC ξ = ((𝓕 gC ξ).re : ℂ) :=
    TauCeti.fourier_eq_re_of_map_neg_eq_conj gC (fun v ↦ by simp [gC, hge])
  have hφ₀F : ∀ ξ, 𝓕 (fun x ↦ (φ₀ x : ℂ)) ξ =
      (((𝓕 gC ξ).re * (𝓕 gC ξ).re : ℝ) : ℂ) := fun ξ ↦ by
    rw [hφ₀C, Real.fourier_mul_convolution_eq hgCi hgCi, hgre, Complex.ofReal_mul,
      Complex.ofReal_re]
  have hφ₀F0 : 0 < (𝓕 (fun x ↦ (φ₀ x : ℂ)) 0).re := by
    rw [hφ₀F 0, Complex.ofReal_re]
    have h0 : (𝓕 gC 0).re = ∫ x, g x := by rw [fourier_ofReal_zero, Complex.ofReal_re]
    rw [h0]
    exact mul_pos b.integral_pos b.integral_pos
  have hφ₀Fi : Integrable (fun x ↦ (φ₀ x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hφ₀s).continuous.integrable_of_hasCompactSupport
      (hφ₀c.comp_left Complex.ofReal_zero)
  have hcont : Continuous (fun ξ ↦ (𝓕 (fun x ↦ (φ₀ x : ℂ)) ξ).re) :=
    Complex.continuous_re.comp hφ₀Fi.continuous_fourier
  set c₀ := (𝓕 (fun x ↦ (φ₀ x : ℂ)) 0).re
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (c₀ / 2)
    (half_pos hφ₀F0)
  set ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hρ_bound : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      c₀ / 2 ≤ (𝓕 (fun x ↦ (φ₀ x : ℂ)) (ρ • ξ)).re := by
    intro ξ hξ
    have hdist : dist (ρ • ξ) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hξ
      have : ρ * ‖ξ‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hξ hρ.le
      have hρlt : ρ < δ := by dsimp [ρ]; linarith
      linarith
    have hdiff := hball hdist
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ₀ (ρ⁻¹ • x)
  obtain ⟨x₀, hx₀⟩ := hφ₀s.continuous.exists_forall_ge_of_hasCompactSupport hφ₀c
  set M := φ₀ x₀ + 1
  have hM : 0 < M := by linarith [hφ₀n x₀]
  have hφ_fourier : ∀ ξ, 𝓕 (fun x ↦ (φ x : ℂ)) ξ =
      ((ρ ^ d * ((𝓕 gC (ρ • ξ)).re * (𝓕 gC (ρ • ξ)).re) : ℝ) : ℂ) := fun ξ ↦ by
    have hsc := fourier_comp_inv_smul (f := fun y ↦ (φ₀ y : ℂ)) hρ ξ
    rw [hsc, hφ₀F, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  refine ⟨φ, 4 * ρ, ρ ^ d * (c₀ / 2), M, by positivity, by positivity, hM, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact hφ₀s.comp (contDiff_const_smul ρ⁻¹)
  · exact hφ₀c.comp_smul (inv_ne_zero hρ.ne')
  · intro x; simp only [φ, smul_neg, hφ₀e]
  · intro x; exact hφ₀n _
  · intro x; linarith [hx₀ (ρ⁻¹ • x)]
  · intro x hx
    apply hφ₀supp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have : 4 * ρ * ρ⁻¹ < ‖x‖ * ρ⁻¹ := mul_lt_mul_of_pos_right hx (inv_pos.mpr hρ)
    rw [mul_inv_cancel_right₀ hρ.ne', mul_comm] at this
    exact this
  · intro ξ
    rw [hφ_fourier, Complex.ofReal_re]
    exact mul_nonneg (pow_nonneg hρ.le d) (mul_self_nonneg _)
  · intro ξ
    rw [hφ_fourier, Complex.ofReal_im]
  · intro ξ hξ
    rw [hφ_fourier, Complex.ofReal_re]
    have hre := hρ_bound ξ hξ
    rw [hφ₀F, Complex.ofReal_re] at hre
    exact mul_le_mul_of_nonneg_left hre (pow_nonneg hρ.le d)

end PositiveKernel

/-! ### Fubini–Plancherel duality for finite Borel measures -/

section FubiniPlancherel

variable {d : ℕ}

/-- **Fubini–Plancherel duality at scale `R > 0`.** For any finite Borel measure `ν` on
`EuclideanSpace ℝ (Fin d)` and any smooth, compactly supported, even test function `φ`,
`∫ ξ, fourierMeasure ν ξ * 𝓕 φ (R⁻¹ • ξ) = R ^ d * ∫ x, φ (R • x) ∂ν`. -/
theorem integral_fourierMeasure_mul_fourier_scale
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφe : ∀ x, φ (-x) = φ x) {R : ℝ} (hR : 0 < R) :
    ∫ ξ, fourierMeasure ν ξ * 𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ) =
      (R ^ d : ℂ) * ∫ x, (φ (R • x) : ℂ) ∂ν := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ x : ℂ)
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hφs
  have hfc : HasCompactSupport f := hφc.comp_left Complex.ofReal_zero
  have hfi : Integrable f := hfs.continuous.integrable_of_hasCompactSupport hfc
  have hFf_int : Integrable (𝓕 f) := integrable_fourier_of_contDiff_hasCompactSupport hφs hφc
  have hFf_scale : Integrable (fun ξ ↦ 𝓕 f (R⁻¹ • ξ)) :=
    hFf_int.comp_smul (inv_ne_zero hR.ne')
  have hFf_cont : Continuous (𝓕 f) := hfi.continuous_fourier
  have hprod_int : Integrable
      (Function.uncurry fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * 𝓕 f (R⁻¹ • ξ))
      (volume.prod ν) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * 𝓕 f (R⁻¹ • ξ))
        (volume.prod ν) := by
      have hcont_F : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          𝓕 f (R⁻¹ • p.1)) :=
        hFf_cont.comp ((continuous_const_smul R⁻¹).comp continuous_fst)
      exact (continuous_uncurry_expChar.mul hcont_F).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun ξ ↦ ?_, ?_⟩
    · exact (integrable_expChar ξ).mul_const (𝓕 f (R⁻¹ • ξ))
    · have hnorm : (fun ξ ↦ ∫ x, ‖Function.uncurry
          (fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * 𝓕 f (R⁻¹ • ξ)) (ξ, x)‖ ∂ν) =
          fun ξ ↦ ν.real Set.univ * ‖𝓕 f (R⁻¹ • ξ)‖ := by
        ext ξ
        simp only [Function.uncurry, norm_mul, norm_expChar, one_mul, integral_const, smul_eq_mul]
      rw [hnorm]
      exact hFf_scale.norm.const_mul _
  have hlhs : ∫ ξ, fourierMeasure ν ξ * 𝓕 f (R⁻¹ • ξ) =
      ∫ ξ, ∫ x, expChar ξ x * 𝓕 f (R⁻¹ • ξ) ∂ν := by
    congr 1; ext ξ
    rw [fourierMeasure_def, integral_mul_const]
  rw [hlhs, integral_integral_swap hprod_int]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ ξ, expChar ξ x * 𝓕 f (R⁻¹ • ξ) = (R ^ d : ℂ) * (φ (R • x) : ℂ) := by
    intro x
    let G : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun η ↦ Real.fourierChar (-⟪η, R • x⟫_ℝ) • 𝓕 f η
    have hstep1 : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * 𝓕 f (R⁻¹ • ξ)) =
        fun ξ ↦ G (R⁻¹ • ξ) := by
      ext ξ
      dsimp only [G]
      rw [expChar_eq_fourierChar_neg_inner, Circle.smul_def]
      congr 2
      have hinner : ⟪R⁻¹ • ξ, R • x⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm]
        field_simp [hR.ne']
      rw [hinner]
    rw [hstep1, Measure.integral_comp_inv_smul_of_nonneg volume G hR.le,
      finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_pow]
    congr 1
    have hGeq : ∫ η, G η = 𝓕 (𝓕 f) (R • x) := (Real.fourier_eq (𝓕 f) (R • x)).symm
    rw [hGeq]
    have hinv := hfs.continuous.fourierInv_fourier_eq hfi hFf_int
    have hRx : 𝓕 (𝓕 f) (R • x) = 𝓕⁻ (𝓕 f) (-(R • x)) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hRx, congrFun hinv (-(R • x))]
    simp only [f, hφe]
  simp_rw [hinner]
  rw [integral_const_mul]

end FubiniPlancherel

/-! ### Six-fold symmetrized convolution and `Measure.pi` identification -/

section SixFoldConvolution

variable {d : ℕ}

/-- The signed six-fold sum map `p ↦ p 0 + p 1 + p 2 - p 3 - p 4 - p 5` on
`Fin 6 → EuclideanSpace ℝ (Fin d)`. -/
private def sixFoldDiff (p : Fin 6 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  p 0 + p 1 + p 2 - p 3 - p 4 - p 5

private lemma measurable_sixFoldDiff :
    Measurable (sixFoldDiff (d := d)) := by
  unfold sixFoldDiff
  fun_prop

/-- The symmetrized six-fold convolution `(μ ∗ μ ∗ μ) ∗ (μ ∗ μ ∗ μ).map (-·)` of a finite Borel
measure `μ`. -/
private def sixFoldSymm (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ ∗ (μ ∗ μ)) ∗ (μ ∗ (μ ∗ μ)).map Neg.neg

private lemma isFiniteMeasure_sixFoldSymm (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] : IsFiniteMeasure (sixFoldSymm μ) := by
  unfold sixFoldSymm
  have : IsFiniteMeasure (μ ∗ μ) := inferInstance
  have : IsFiniteMeasure (μ ∗ (μ ∗ μ)) := inferInstance
  have : IsFiniteMeasure ((μ ∗ (μ ∗ μ)).map Neg.neg) :=
    Measure.isFiniteMeasure_map _ Neg.neg
  infer_instance

private lemma fourierMeasure_map_neg (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (ν.map Neg.neg) ξ = star (fourierMeasure ν ξ) := by
  rw [fourierMeasure_def, integral_map measurable_neg.aemeasurable
    (measurable_expChar ξ).aestronglyMeasurable, ← fourierMeasure_neg, fourierMeasure_def]
  congr 1; ext x; rw [expChar_neg_right, expChar_neg_left]

private lemma fourierMeasure_sixFoldSymm (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (sixFoldSymm μ) ξ = ((‖fourierMeasure μ ξ‖ ^ 6 : ℝ) : ℂ) := by
  have : IsFiniteMeasure (μ ∗ μ) := inferInstance
  have : IsFiniteMeasure (μ ∗ (μ ∗ μ)) := inferInstance
  have : IsFiniteMeasure ((μ ∗ (μ ∗ μ)).map Neg.neg) :=
    Measure.isFiniteMeasure_map _ Neg.neg
  unfold sixFoldSymm
  rw [fourierMeasure_conv, fourierMeasure_map_neg, fourierMeasure_conv, fourierMeasure_conv]
  set z := fourierMeasure μ ξ
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc z * (z * z) * star (z * (z * z))
      = (z * star z) * (z * star z) * (z * star z) := by
        simp only [star_mul]; ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz]
    _ = ((‖z‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring

private lemma sixFoldSymm_eq_map_pi (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    sixFoldSymm μ = (Measure.pi (fun _ : Fin 6 ↦ μ)).map sixFoldDiff := by
  have : IsFiniteMeasure (sixFoldSymm μ) := isFiniteMeasure_sixFoldSymm μ
  have : IsFiniteMeasure ((Measure.pi (fun _ : Fin 6 ↦ μ)).map sixFoldDiff) :=
    Measure.isFiniteMeasure_map _ sixFoldDiff
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [fourierMeasure_sixFoldSymm]
  symm
  rw [fourierMeasure_def,
    integral_map measurable_sixFoldDiff.aemeasurable (measurable_expChar ξ).aestronglyMeasurable]
  let f : Fin 6 → EuclideanSpace ℝ (Fin d) → ℂ := fun i x ↦
    if i.val < 3 then expChar ξ x else star (expChar ξ x)
  have hprod : (fun p : Fin 6 → EuclideanSpace ℝ (Fin d) ↦ expChar ξ (sixFoldDiff p)) =
      fun p ↦ ∏ i : Fin 6, f i (p i) := by
    ext p
    rw [Fin.prod_univ_six]
    simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
      Nat.reduceLT, lt_self_iff_false, ↓reduceIte,
      sixFoldDiff, sub_eq_add_neg, expChar_add_right, expChar_neg_right]
  rw [hprod, integral_fin_nat_prod_eq_prod f, Fin.prod_univ_six]
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    Nat.reduceLT, lt_self_iff_false, ↓reduceIte]
  have hstar : ∫ x, star (expChar ξ x) ∂μ = star (fourierMeasure μ ξ) := by
    rw [fourierMeasure_def, Complex.star_def, ← integral_conj]
  rw [hstar, ← fourierMeasure_def]
  set z := fourierMeasure μ ξ
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc z * z * z * star z * star z * star z
      = (z * star z) * (z * star z) * (z * star z) := by ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz]
    _ = ((‖z‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring

end SixFoldConvolution

/-! ### Main $L^6$ Fourier moment upper bounds -/

section UpperBound

variable {d : ℕ}

private lemma integral_closedBall_norm_fourierMeasure_pow_six_le_of_kernel
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {A c M : ℝ}
    (hc : 0 < c)
    (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφe : ∀ x, φ (-x) = φ x) (hφn : ∀ x, 0 ≤ φ x) (hφM : ∀ x, φ x ≤ M)
    (hφsupp : ∀ x, A < ‖x‖ → φ x = 0)
    (hFre : ∀ ξ, 0 ≤ (𝓕 (fun x ↦ (φ x : ℂ)) ξ).re)
    (hFball : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      c ≤ (𝓕 (fun x ↦ (φ x : ℂ)) ξ).re)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 ≤
      (M / c) * R ^ d *
        ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal := by
  have : IsFiniteMeasure (sixFoldSymm μ) := isFiniteMeasure_sixFoldSymm μ
  have hduality := integral_fourierMeasure_mul_fourier_scale (sixFoldSymm μ) hφs hφc hφe hR
  have hduality_re := congrArg Complex.re hduality
  have hFf_int : Integrable (𝓕 (fun x ↦ (φ x : ℂ))) :=
    integrable_fourier_of_contDiff_hasCompactSupport hφs hφc
  have hFf_scale : Integrable (fun ξ ↦ 𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)) :=
    hFf_int.comp_smul (inv_ne_zero hR.ne')
  have hlhs_int : Integrable
      (fun ξ ↦ fourierMeasure (sixFoldSymm μ) ξ * 𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)) := by
    refine hFf_scale.norm.const_mul ((μ.real Set.univ) ^ 6) |>.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((continuous_fourierMeasure _).aestronglyMeasurable).mul hFf_scale.aestronglyMeasurable
    · rw [fourierMeasure_sixFoldSymm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 6) (norm_nonneg _)
  have hlhs_re : (∫ ξ, fourierMeasure (sixFoldSymm μ) ξ *
        𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re =
      ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hlhs_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, fourierMeasure_sixFoldSymm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (R • x)) :=
    hφs.continuous.comp (continuous_const_smul R)
  have hφ_int : Integrable (fun x ↦ φ (R • x)) (sixFoldSymm μ) := by
    refine (integrable_const M).mono' hφ_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hφn _)]
    exact hφM _
  have hrhs_re : ((R ^ d : ℂ) * ∫ x, (φ (R • x) : ℂ) ∂sixFoldSymm μ).re =
      R ^ d * ∫ x, φ (R • x) ∂sixFoldSymm μ := by
    have hofR : ∫ x, (φ (R • x) : ℂ) ∂sixFoldSymm μ =
        ((∫ x, φ (R • x) ∂sixFoldSymm μ : ℝ) : ℂ) := integral_ofReal
    rw [hofR, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs_re, hrhs_re] at hduality_re
  have hreal_int : Integrable
      (fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re) := by
    have := Complex.reCLM.integrable_comp hlhs_int
    refine this.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, fourierMeasure_sixFoldSymm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hball_int : IntegrableOn (fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 6)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    ((continuous_fourierMeasure μ).norm.pow 6).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  have hlower_c : c * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖fourierMeasure μ ξ‖ ^ 6 ≤
      ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re := by
    calc c * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖fourierMeasure μ ξ‖ ^ 6
        = ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖fourierMeasure μ ξ‖ ^ 6 * c := by
          rw [integral_mul_const, mul_comm]
      _ ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re := by
          refine setIntegral_mono_on (hball_int.mul_const c) hreal_int.integrableOn
            measurableSet_closedBall fun ξ hξ ↦ ?_
          have hξ1 : R⁻¹ • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
            calc R⁻¹ * ‖ξ‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hξ (inv_nonneg.mpr hR.le)
              _ = 1 := inv_mul_cancel₀ hR.ne'
          exact mul_le_mul_of_nonneg_left (hFball (R⁻¹ • ξ) hξ1) (pow_nonneg (norm_nonneg _) 6)
      _ ≤ ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re :=
          setIntegral_le_integral hreal_int
            (ae_of_all _ fun ξ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 6) (hFre _))
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (A / R)
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hupper_M : ∫ x, φ (R • x) ∂sixFoldSymm μ ≤
      M * (sixFoldSymm μ S).toReal := by
    have hpt : ∀ x, φ (R • x) ≤ S.indicator (fun _ ↦ M) x := fun x ↦ by
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx, hφM]
      · simp only [Set.indicator_of_notMem hx]
        have hgt : A < ‖R • x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          rw [norm_smul, Real.norm_of_nonneg hR.le]
          have := mul_lt_mul_of_pos_left hx hR
          rwa [mul_div_cancel₀ _ hR.ne'] at this
        rw [hφsupp (R • x) hgt]
    calc ∫ x, φ (R • x) ∂sixFoldSymm μ
        ≤ ∫ x, S.indicator (fun _ ↦ M) x ∂sixFoldSymm μ :=
          integral_mono hφ_int ((integrable_const M).indicator hS_meas) hpt
      _ = M * (sixFoldSymm μ S).toReal := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have hmeas_eq : sixFoldSymm μ S =
      (Measure.pi (fun _ : Fin 6 ↦ μ))
        {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
          ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R} := by
    rw [sixFoldSymm_eq_map_pi, Measure.map_apply measurable_sixFoldDiff hS_meas]
    congr 1; ext p
    simp [S, sixFoldDiff, Metric.mem_closedBall, dist_zero_right]
  have hcomb : c * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖fourierMeasure μ ξ‖ ^ 6 ≤
      R ^ d * (M * ((Measure.pi (fun _ : Fin 6 ↦ μ))
        {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
          ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal) := by
    calc c * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖fourierMeasure μ ξ‖ ^ 6
        ≤ ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * (𝓕 (fun x ↦ (φ x : ℂ)) (R⁻¹ • ξ)).re := hlower_c
      _ = R ^ d * ∫ x, φ (R • x) ∂sixFoldSymm μ := hduality_re
      _ ≤ R ^ d * (M * (sixFoldSymm μ S).toReal) :=
          mul_le_mul_of_nonneg_left hupper_M (pow_nonneg hR.le d)
      _ = _ := by rw [hmeas_eq]
  have hdiv := (le_div_iff₀' hc).mpr hcomb
  calc ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6
      ≤ R ^ d * (M * ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal) / c := hdiv
    _ = (M / c) * R ^ d * ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal := by ring

/-- **Upper $L^6$ Fourier moment bound on closed balls.** For every dimension `d`, there exist
universal positive constants `A` and `C` such that for every finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` and every `R > 0`, the $L^6$ Fourier moment over `Metric.closedBall 0 R`
is bounded by `C * R ^ d` times the six-fold additive energy at scale `A / R`. -/
theorem exists_const_integral_closedBall_norm_fourierMeasure_pow_six_le (d : ℕ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {R : ℝ}, 0 < R →
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 ≤
          C * R ^ d *
            ((Measure.pi (fun _ : Fin 6 ↦ μ))
              {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
                ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal := by
  obtain ⟨φ, A, c, M, hA, hc, hM, hφs, hφc, hφe, hφn, hφM, hφsupp, hFre, _, hFball⟩ :=
    exists_positive_fourier_kernel d
  exact ⟨A, M / c, hA, div_pos hM hc, fun μ _ R hR ↦
    integral_closedBall_norm_fourierMeasure_pow_six_le_of_kernel
      hc hφs hφc hφe hφn hφM hφsupp hFre hFball μ hR⟩

/-- **Upper $L^6$ Fourier moment bound on open balls.** For every dimension `d`, there exist
universal positive constants `A` and `C` such that for every finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` and every `R > 0`, the $L^6$ Fourier moment over `Metric.ball 0 R` is
bounded by `C * R ^ d` times the six-fold additive energy at scale `A / R`. -/
theorem exists_const_integral_norm_fourierMeasure_pow_six_le (d : ℕ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {R : ℝ}, 0 < R →
        ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 ≤
          C * R ^ d *
            ((Measure.pi (fun _ : Fin 6 ↦ μ))
              {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
                ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ A / R}).toReal := by
  obtain ⟨A, C, hA, hC, hclosed⟩ :=
    exists_const_integral_closedBall_norm_fourierMeasure_pow_six_le d
  refine ⟨A, C, hA, hC, fun μ _ R hR ↦ ?_⟩
  have hInt : IntegrableOn (fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 6)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    ((continuous_fourierMeasure μ).norm.pow 6).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  exact (setIntegral_mono_set hInt (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 6)
    (Eventually.of_forall Metric.ball_subset_closedBall)).trans (hclosed μ hR)

end UpperBound

/-! ### Main $L^6$ Fourier moment lower bound -/

section LowerBound

variable {d : ℕ}

private lemma integral_fourierMeasure_mul_scale_eq
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hhs : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    {R : ℝ} (hR : 0 < R) :
    ∫ ξ, fourierMeasure ν ξ * (h (R⁻¹ • ξ) : ℂ) =
      (R ^ d : ℂ) * ∫ x, 𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x) ∂ν := by
  have hhi : Integrable (fun ξ ↦ (h ξ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hhs).continuous.integrable_of_hasCompactSupport
      (hhc.comp_left Complex.ofReal_zero)
  have hh_scale : Integrable (fun ξ ↦ (h (R⁻¹ • ξ) : ℂ)) :=
    hhi.comp_smul (inv_ne_zero hR.ne')
  have hprod_int : Integrable
      (Function.uncurry fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * (h (R⁻¹ • ξ) : ℂ))
      (volume.prod ν) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * (h (R⁻¹ • ξ) : ℂ))
        (volume.prod ν) := by
      have hcont_h : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (h (R⁻¹ • p.1) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hhs.continuous.comp ((continuous_const_smul R⁻¹).comp continuous_fst))
      exact (continuous_uncurry_expChar.mul hcont_h).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun ξ ↦ ?_, ?_⟩
    · exact (integrable_expChar ξ).mul_const ((h (R⁻¹ • ξ) : ℂ))
    · have hnorm : (fun ξ ↦ ∫ x, ‖Function.uncurry
          (fun ξ x : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * (h (R⁻¹ • ξ) : ℂ)) (ξ, x)‖ ∂ν) =
          fun ξ ↦ ν.real Set.univ * ‖(h (R⁻¹ • ξ) : ℂ)‖ := by
        ext ξ
        simp only [Function.uncurry, norm_mul, norm_expChar, one_mul, integral_const, smul_eq_mul]
      rw [hnorm]
      exact hh_scale.norm.const_mul _
  have hlhs : ∫ ξ, fourierMeasure ν ξ * (h (R⁻¹ • ξ) : ℂ) =
      ∫ ξ, ∫ x, expChar ξ x * (h (R⁻¹ • ξ) : ℂ) ∂ν := by
    congr 1; ext ξ
    rw [fourierMeasure_def, integral_mul_const]
  rw [hlhs, integral_integral_swap hprod_int]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ ξ, expChar ξ x * (h (R⁻¹ • ξ) : ℂ) =
        (R ^ d : ℂ) * 𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x) := by
    intro x
    let G : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun η ↦ Real.fourierChar (-⟪η, R • x⟫_ℝ) • (h η : ℂ)
    have hstep : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ expChar ξ x * (h (R⁻¹ • ξ) : ℂ)) =
        fun ξ ↦ G (R⁻¹ • ξ) := by
      ext ξ
      dsimp only [G]
      rw [expChar_eq_fourierChar_neg_inner, Circle.smul_def]
      congr 2
      have hinner : ⟪R⁻¹ • ξ, R • x⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm]
        field_simp [hR.ne']
      rw [hinner]
    rw [hstep, Measure.integral_comp_inv_smul_of_nonneg volume G hR.le,
      finrank_euclideanSpace_fin, Complex.real_smul, ← Real.fourier_eq]
    norm_cast
  simp_rw [hinner]
  rw [integral_const_mul]

/-- **Lower $L^6$ Fourier moment bound on open balls.** For every dimension `d`, there exist
universal positive constants `r₀` and `c` such that for every finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` and every `R > 0`, `c * R ^ d` times the six-fold additive energy at
scale `r₀ / R` is bounded above by the $L^6$ Fourier moment over `Metric.ball 0 R`. -/
theorem exists_const_le_integral_norm_fourierMeasure_pow_six (d : ℕ) :
    ∃ r₀ c : ℝ, 0 < r₀ ∧ 0 < c ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {R : ℝ}, 0 < R →
        c * R ^ d *
          ((Measure.pi (fun _ : Fin 6 ↦ μ))
            {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
              ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R}).toReal ≤
          ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := b
  let gC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ] g
  have hgs : ContDiff ℝ ∞ g := b.contDiff
  have hgc : HasCompactSupport g := b.hasCompactSupport
  have hgi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hgCi : Integrable gC := Complex.ofRealCLM.integrable_comp hgi
  have hge : ∀ x, g (-x) = g x := fun x ↦ b.neg x
  have hgn : ∀ x, 0 ≤ g x := fun x ↦ b.nonneg
  have hgsupp : ∀ x, (1 / 4 : ℝ) < ‖x‖ → g x = 0 := fun x hx ↦ by
    apply b.zero_of_le_dist; rw [dist_zero_right]; exact hx.le
  have hhs : ContDiff ℝ ∞ h := hgc.contDiff_convolution_left _ hgs hgi.locallyIntegrable
  have hhc : HasCompactSupport h := hgc.convolution _ hgc
  have hhn : ∀ x, 0 ≤ h x := real_convolution_nonneg hgn
  have hhsupp : ∀ x, (1 / 2 : ℝ) < ‖x‖ → h x = 0 := fun x hx ↦
    real_convolution_eq_zero_of_norm_gt hgsupp (by linarith)
  have hhC : (fun x ↦ (h x : ℂ)) = gC ⋆[ContinuousLinearMap.mul ℂ ℂ] gC :=
    funext ofReal_convolution
  have hgre : ∀ ξ, 𝓕 gC ξ = ((𝓕 gC ξ).re : ℂ) :=
    TauCeti.fourier_eq_re_of_map_neg_eq_conj gC (fun v ↦ by simp [gC, hge])
  have hhF : ∀ x, 𝓕 (fun ξ ↦ (h ξ : ℂ)) x = (((𝓕 gC x).re * (𝓕 gC x).re : ℝ) : ℂ) := fun x ↦ by
    rw [hhC, Real.fourier_mul_convolution_eq hgCi hgCi, hgre, Complex.ofReal_mul, Complex.ofReal_re]
  have hhF_re_nonneg : ∀ x, 0 ≤ (𝓕 (fun ξ ↦ (h ξ : ℂ)) x).re := fun x ↦ by
    rw [hhF, Complex.ofReal_re]; exact mul_self_nonneg _
  have hhF0 : 0 < (𝓕 (fun ξ ↦ (h ξ : ℂ)) 0).re := by
    rw [hhF 0, Complex.ofReal_re]
    have h0 : (𝓕 gC 0).re = ∫ x, g x := by rw [fourier_ofReal_zero, Complex.ofReal_re]
    rw [h0]
    exact mul_pos b.integral_pos b.integral_pos
  have hhCi : Integrable (fun ξ ↦ (h ξ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hhs).continuous.integrable_of_hasCompactSupport
      (hhc.comp_left Complex.ofReal_zero)
  have hcont : Continuous (fun x ↦ (𝓕 (fun ξ ↦ (h ξ : ℂ)) x).re) :=
    Complex.continuous_re.comp hhCi.continuous_fourier
  set c₀ := (𝓕 (fun ξ ↦ (h ξ : ℂ)) 0).re
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (c₀ / 2)
    (half_pos hhF0)
  set r₀ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hr₀_bound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      c₀ / 2 ≤ (𝓕 (fun ξ ↦ (h ξ : ℂ)) x).re := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    have hr₀lt : r₀ < δ := by dsimp [r₀]; linarith
    have hdiff := hball (hx.trans_lt hr₀lt)
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  obtain ⟨x₀, hx₀⟩ := hhs.continuous.exists_forall_ge_of_hasCompactSupport hhc
  set M := h x₀ + 1
  have hM : 0 < M := by linarith [hhn x₀]
  have hhM : ∀ ξ, h ξ ≤ M := fun ξ ↦ by linarith [hx₀ ξ]
  refine ⟨r₀, (c₀ / 2) / M, hr₀, div_pos (half_pos hhF0) hM, fun μ _ R hR ↦ ?_⟩
  have : IsFiniteMeasure (sixFoldSymm μ) := isFiniteMeasure_sixFoldSymm μ
  have hduality := integral_fourierMeasure_mul_scale_eq (sixFoldSymm μ) hhs hhc hR
  have hduality_re := congrArg Complex.re hduality
  have hh_scale : Integrable (fun ξ ↦ (h (R⁻¹ • ξ) : ℂ)) :=
    hhCi.comp_smul (inv_ne_zero hR.ne')
  have hlhs_int : Integrable
      (fun ξ ↦ fourierMeasure (sixFoldSymm μ) ξ * (h (R⁻¹ • ξ) : ℂ)) := by
    refine hh_scale.norm.const_mul ((μ.real Set.univ) ^ 6) |>.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((continuous_fourierMeasure _).aestronglyMeasurable).mul hh_scale.aestronglyMeasurable
    · rw [fourierMeasure_sixFoldSymm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 6) (norm_nonneg _)
  have hlhs_re : (∫ ξ, fourierMeasure (sixFoldSymm μ) ξ * (h (R⁻¹ • ξ) : ℂ)).re =
      ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hlhs_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, fourierMeasure_sixFoldSymm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
  have hFh_int_C : Integrable (fun x ↦ 𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)) (sixFoldSymm μ) := by
    have hbd : ∀ x, ‖𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)‖ ≤ ∫ ξ, ‖(h ξ : ℂ)‖ := fun x ↦
      Real.norm_fourier_le_integral_norm _ _
    exact (integrable_const (∫ ξ, ‖(h ξ : ℂ)‖)).mono'
      (hhCi.continuous_fourier.comp (continuous_const_smul R)).aestronglyMeasurable
      (ae_of_all _ hbd)
  have hrhs_re : ((R ^ d : ℂ) * ∫ x, 𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x) ∂sixFoldSymm μ).re =
      R ^ d * ∫ x, (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re ∂sixFoldSymm μ := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hFh_int_C]
    rfl
  rw [hlhs_re, hrhs_re] at hduality_re
  have hFh_int_R : Integrable (fun x ↦ (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re) (sixFoldSymm μ) :=
    Complex.reCLM.integrable_comp hFh_int_C
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (r₀ / R)
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hlower_rhs : (c₀ / 2) * (sixFoldSymm μ S).toReal ≤
      ∫ x, (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re ∂sixFoldSymm μ := by
    have hpt : ∀ x, S.indicator (fun _ ↦ c₀ / 2) x ≤ (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        apply hr₀_bound
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        calc R * ‖x‖ ≤ R * (r₀ / R) := mul_le_mul_of_nonneg_left hx hR.le
          _ = r₀ := mul_div_cancel₀ _ hR.ne'
      · rw [Set.indicator_of_notMem hx]
        exact hhF_re_nonneg _
    calc (c₀ / 2) * (sixFoldSymm μ S).toReal
        = ∫ x, S.indicator (fun _ ↦ c₀ / 2) x ∂sixFoldSymm μ := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ ∫ x, (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re ∂sixFoldSymm μ :=
          integral_mono ((integrable_const (c₀ / 2)).indicator hS_meas) hFh_int_R hpt
  have hreal_int : Integrable (fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ)) := by
    have := Complex.reCLM.integrable_comp hlhs_int
    refine this.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, fourierMeasure_sixFoldSymm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
  have hball_int : IntegrableOn (fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 6)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (((continuous_fourierMeasure μ).norm.pow 6).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hupper_lhs : ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ) ≤
      M * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 := by
    have hpt : ∀ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ) ≤
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun ξ ↦ M * ‖fourierMeasure μ ξ‖ ^ 6) ξ := by
      intro ξ
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [Set.indicator_of_mem hξ, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hhM _) (pow_nonneg (norm_nonneg _) 6)
      · rw [Set.indicator_of_notMem hξ]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hξ
        have hgt : (1 / 2 : ℝ) < ‖R⁻¹ • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          calc (1 / 2 : ℝ) < 1 := by norm_num
            _ = R⁻¹ * R := (inv_mul_cancel₀ hR.ne').symm
            _ ≤ R⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ (inv_nonneg.mpr hR.le)
        rw [hhsupp _ hgt, mul_zero]
    calc ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ)
        ≤ ∫ ξ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun ξ ↦ M * ‖fourierMeasure μ ξ‖ ^ 6) ξ :=
          integral_mono hreal_int
            ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
              (hball_int.const_mul M)) hpt
      _ = M * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
  have hmeas_eq : sixFoldSymm μ S =
      (Measure.pi (fun _ : Fin 6 ↦ μ))
        {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
          ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R} := by
    rw [sixFoldSymm_eq_map_pi, Measure.map_apply measurable_sixFoldDiff hS_meas]
    congr 1; ext p
    simp [S, sixFoldDiff, Metric.mem_closedBall, dist_zero_right]
  have hcomb : R ^ d * ((c₀ / 2) * ((Measure.pi (fun _ : Fin 6 ↦ μ))
        {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
          ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R}).toReal) ≤
      M * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 := by
    calc R ^ d * ((c₀ / 2) * ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R}).toReal)
        = R ^ d * ((c₀ / 2) * (sixFoldSymm μ S).toReal) := by rw [hmeas_eq]
      _ ≤ R ^ d * ∫ x, (𝓕 (fun ξ ↦ (h ξ : ℂ)) (R • x)).re ∂sixFoldSymm μ :=
          mul_le_mul_of_nonneg_left hlower_rhs (pow_nonneg hR.le d)
      _ = ∫ ξ, ‖fourierMeasure μ ξ‖ ^ 6 * h (R⁻¹ • ξ) := hduality_re.symm
      _ ≤ M * ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 :=
          hupper_lhs
  have hdiv := (div_le_iff₀' hM).mpr hcomb
  calc (c₀ / 2) / M * R ^ d *
        ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R}).toReal
      = R ^ d * ((c₀ / 2) * ((Measure.pi (fun _ : Fin 6 ↦ μ))
          {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
            ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r₀ / R}).toReal) / M := by ring
    _ ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fourierMeasure μ ξ‖ ^ 6 := hdiv

end LowerBound

/-! ### Nontrivial Dirac witnesses -/

section Witnesses

variable {d : ℕ}

/-- For the Dirac measure at the origin, the truncated $L^6$ Fourier moment over `Metric.ball 0 R`
equals the exact Lebesgue volume `volume.real (Metric.ball 0 R)`. -/
theorem integral_ball_norm_fourierMeasure_dirac_zero_pow_six (d : ℕ) (R : ℝ) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fourierMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ξ‖ ^ 6 =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ξ‖ ^ 6) = fun _ ↦ (1 : ℝ) := by
    ext ξ; rw [fourierMeasure_dirac]; simp
  rw [heq, setIntegral_const, smul_eq_mul, mul_one]

/-- For the Dirac measure at the origin and any nonnegative threshold `t`, the six-fold additive
energy equals `1`. -/
theorem pi_dirac_zero_sixFoldDiff_toReal (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi (fun _ : Fin 6 ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin d))))
      {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
        ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ t}).toReal = 1 := by
  have hpi : Measure.pi (fun _ : Fin 6 ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
      Measure.dirac 0 := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h0 : (0 : Fin 6 → EuclideanSpace ℝ (Fin d)) ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h0]
      symm
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : (0 : EuclideanSpace ℝ (Fin d)) ∈ s i := h0 i (Set.mem_univ i)
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem hi]; rfl
    · rw [Set.indicator_of_notMem h0]
      simp only [Set.mem_univ_pi, Pi.zero_apply, not_forall] at h0
      obtain ⟨i, hi⟩ := h0
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]
  rw [hpi, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) measurable_const)]
  have hmem : (0 : Fin 6 → EuclideanSpace ℝ (Fin d)) ∈
      {p : Fin 6 → EuclideanSpace ℝ (Fin d) |
        ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ t} := by
    simpa using ht
  simp [Set.indicator_of_mem hmem]

/-- Exact scaling witness on `Measure.dirac 0`: for every `R > 0`, the truncated $L^6$ Fourier
moment equals `R ^ d * volume.real (Metric.ball 0 1)`, matching the `R ^ d` factor in both the
upper and lower moment inequalities. -/
theorem integral_ball_norm_fourierMeasure_dirac_zero_pow_six_eq_pow_mul (d : ℕ) {R : ℝ}
    (hR : 0 < R) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fourierMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ξ‖ ^ 6 =
      R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [integral_ball_norm_fourierMeasure_dirac_zero_pow_six, measureReal_def,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d), measureReal_def]

end Witnesses

end MeasureTheory
