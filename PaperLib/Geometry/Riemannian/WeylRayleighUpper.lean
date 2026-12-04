module

public import PaperLib.Geometry.Riemannian.LaplaceBeltramiSpectrum

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Poincare
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Spectral Rayleigh Inequalities and Upper Weyl Eigenvalue Bound on Compact Manifolds

This module proves unconditionally under standard Lean axioms the upper and lower spectral
Rayleigh-quotient inequalities, strict positivity of the first nonzero Laplace--Beltrami eigenvalue
$\lambda_1 > 0$ on connected compact smooth boundaryless Riemannian manifolds, and the upper Weyl
eigenvalue bound $\lambda_k \le c_2 k^{2/d}$ ($k \ge 1$) via disjointly supported smooth bumps
packed into a single coordinate cube.

## Main results

* `PaperLib.Riemannian.eigenval_mul_integral_sq_le_integral_norm_sq_mgradient`: upper Rayleigh
  inequality $\lambda_k \int_M u^2\,dV \le \int_M \|\nabla u\|^2\,dV$ for $C^2$ real functions
  orthogonal to the first $k$ eigenfunctions.
* `PaperLib.Riemannian.integral_norm_sq_mgradient_le_eigenval_mul_integral_sq`: lower Rayleigh
  inequality and $L^2$ norm identity for finite linear combinations of the first $k + 1$
  eigenfunctions.
* `PaperLib.Riemannian.eigenval_one_pos`: strict positivity $0 < \lambda_1$ on connected compact
  smooth boundaryless Riemannian manifolds.
* `PaperLib.Riemannian.weyl_eigenvalue_upper_bound`: upper Weyl eigenvalue bound
  $\lambda_k \le c_2 k^{2/d}$ ($k \ge 1$) on nonempty compact smooth boundaryless Riemannian
  manifolds of positive dimension $d$.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, Chapter I, §I.3, and Chapter VI, Theorem 1,
  ISBN 978-0-12-170640-3.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Interscience, New York,
  1953, Chapter VI, §4.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.Riemannian

private abbrev UpperModelEuclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def upperBasisAlign (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] UpperModelEuclid E :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma map_upperBasisAlign_addHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (upperBasisAlign E) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (UpperModelEuclid E)) := by
  have hmap : (Module.finBasis ℝ E).map (upperBasisAlign E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
    ext k
    simp [upperBasisAlign]
  rw [Module.Basis.map_addHaar, hmap, OrthonormalBasis.addHaar_eq_volume]

section RayleighUpper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Spectral Rayleigh inequalities and strict positivity of `λ₁` -/

omit [I.Boundaryless] [T2Space M] in
private lemma integral_normalized_eq_inv_mul
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : M → F) :
    ∫ x, g x ∂normalizedRiemannianVolume I M =
      (riemannianTotalVolume I M)⁻¹ • ∫ x, g x ∂riemannianVolume I M := by
  have hV_pos : 0 < riemannianTotalVolume I M := riemannianTotalVolume_pos (I := I) (M := M)
  have hinv : ((riemannianVolume I M Set.univ)⁻¹).toReal = (riemannianTotalVolume I M)⁻¹ := by
    rw [← ofReal_riemannianTotalVolume (I := I) (M := M), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hV_pos.le]
  change ∫ x, g x ∂((riemannianVolume I M Set.univ)⁻¹ • riemannianVolume I M) = _
  rw [integral_smul_measure, hinv]

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private lemma contMDiff_re_eigenfun (S : LaplaceBeltramiSpectralResolution I M) (j : ℕ) :
    ContMDiff I 𝓘(ℝ) 2 (fun x ↦ (S.eigenfun j x).re) :=
  (Complex.reCLM.contDiff.contMDiff.of_le le_top).comp (S.mem_eigenspace j).1

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private lemma contMDiff_im_eigenfun (S : LaplaceBeltramiSpectralResolution I M) (j : ℕ) :
    ContMDiff I 𝓘(ℝ) 2 (fun x ↦ (S.eigenfun j x).im) :=
  (Complex.imCLM.contDiff.contMDiff.of_le le_top).comp (S.mem_eigenspace j).1

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private lemma laplaceBeltrami_re_eigenfun (S : LaplaceBeltramiSpectralResolution I M) (j : ℕ)
    (x : M) :
    laplaceBeltrami I (fun y ↦ (S.eigenfun j y).re) x = -S.eigenval j * (S.eigenfun j x).re := by
  have h := congrArg Complex.re ((S.mem_eigenspace j).2 x)
  simpa [complexLaplaceBeltrami_re] using h

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private lemma laplaceBeltrami_im_eigenfun (S : LaplaceBeltramiSpectralResolution I M) (j : ℕ)
    (x : M) :
    laplaceBeltrami I (fun y ↦ (S.eigenfun j y).im) x = -S.eigenval j * (S.eigenfun j x).im := by
  have h := congrArg Complex.im ((S.mem_eigenspace j).2 x)
  simpa [complexLaplaceBeltrami_im] using h

omit [I.Boundaryless] [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma integral_ofReal_riemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (g : M → ℝ)
    (hg : Integrable g (riemannianVolume I M)) :
    ∫ x, (g x : ℂ) ∂riemannianVolume I M = ((∫ x, g x ∂riemannianVolume I M : ℝ) : ℂ) := by
  simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg

/-- **Upper Rayleigh inequality**: any real $C^2$ function orthogonal to the real and imaginary
parts of the first $k$ eigenfunctions satisfies
$\lambda_k \int_M u^2\,dV \le \int_M \|\nabla u\|^2\,dV$. -/
theorem eigenval_mul_integral_sq_le_integral_norm_sq_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (S : LaplaceBeltramiSpectralResolution I M) {k : ℕ} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (horth : ∀ j : ℕ, j < k →
      ∫ x, (S.eigenfun j x).re * u x ∂riemannianVolume I M = 0 ∧
        ∫ x, (S.eigenfun j x).im * u x ∂riemannianVolume I M = 0) :
    S.eigenval k * ∫ x, u x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M := by
  set dV := riemannianVolume I M
  set V := riemannianTotalVolume I M
  set μ := normalizedRiemannianVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos (I := I) (M := M)
  let uC : M → ℂ := fun x ↦ (u x : ℂ)
  let gC : M → ℂ := fun x ↦ (-laplaceBeltrami I u x : ℂ)
  have huC_cont : Continuous uC := Complex.continuous_ofReal.comp hu.continuous
  have hgC_cont : Continuous gC :=
    (Complex.continuous_ofReal.comp (continuous_laplaceBeltrami hu)).neg
  have hu_mem : MemLp uC 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn huC_cont.continuousOn
    exact MemLp.of_bound huC_cont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
  have hg_mem : MemLp gC 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hgC_cont.continuousOn
    exact MemLp.of_bound hgC_cont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
  let B := S.hilbertBasis.1
  let uLp : Lp ℂ 2 μ := hu_mem.toLp uC
  let gLp : Lp ℂ 2 μ := hg_mem.toLp gC
  have hcoeff_u : ∀ j : ℕ, ⟪B j, uLp⟫_ℂ =
      ((V⁻¹ * ∫ x, (S.eigenfun j x).re * u x ∂dV : ℝ) : ℂ) -
        Complex.I * ((V⁻¹ * ∫ x, (S.eigenfun j x).im * u x ∂dV : ℝ) : ℂ) := by
    intro j
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪B j x, uLp x⟫_ℂ) =ᵐ[μ] fun x ↦
        (((S.eigenfun j x).re * u x : ℝ) : ℂ) -
          Complex.I * (((S.eigenfun j x).im * u x : ℝ) : ℂ) := by
      filter_upwards [S.hilbertBasis.2 j, hu_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      apply Complex.ext <;> simp [uC] <;> ring
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul]
    have h1 : Integrable (fun x ↦ (((S.eigenfun j x).re * u x : ℝ) : ℂ)) dV :=
      (Complex.continuous_ofReal.comp
        ((contMDiff_re_eigenfun S j).continuous.mul hu.continuous)).integrable_of_compactSpace
    have h2 : Integrable (fun x ↦ Complex.I * (((S.eigenfun j x).im * u x : ℝ) : ℂ)) dV :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((contMDiff_im_eigenfun S j).continuous.mul hu.continuous))).integrable_of_compactSpace
    rw [integral_sub h1 h2, integral_const_mul,
      integral_ofReal_riemannianVolume (I := I) (fun x ↦ (S.eigenfun j x).re * u x)
        (((contMDiff_re_eigenfun S j).continuous.mul hu.continuous).integrable_of_compactSpace),
      integral_ofReal_riemannianVolume (I := I) (fun x ↦ (S.eigenfun j x).im * u x)
        (((contMDiff_im_eigenfun S j).continuous.mul hu.continuous).integrable_of_compactSpace)]
    simp only [Complex.ofReal_mul]
    ring
  have hcoeff_g : ∀ j : ℕ, ⟪B j, gLp⟫_ℂ = (S.eigenval j : ℂ) * ⟪B j, uLp⟫_ℂ := by
    intro j
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪B j x, gLp x⟫_ℂ) =ᵐ[μ] fun x ↦
        (((S.eigenfun j x).re * (-laplaceBeltrami I u x) : ℝ) : ℂ) -
          Complex.I * (((S.eigenfun j x).im * (-laplaceBeltrami I u x) : ℝ) : ℂ) := by
      filter_upwards [S.hilbertBasis.2 j, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      apply Complex.ext <;> simp [gC] <;> ring
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul]
    have h1 : Integrable (fun x ↦ (((S.eigenfun j x).re * (-laplaceBeltrami I u x) : ℝ) : ℂ)) dV :=
      (Complex.continuous_ofReal.comp ((contMDiff_re_eigenfun S j).continuous.mul
        (continuous_laplaceBeltrami hu).neg)).integrable_of_compactSpace
    have h2 : Integrable (fun x ↦
        Complex.I * (((S.eigenfun j x).im * (-laplaceBeltrami I u x) : ℝ) : ℂ)) dV :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((contMDiff_im_eigenfun S j).continuous.mul
          (continuous_laplaceBeltrami hu).neg))).integrable_of_compactSpace
    rw [integral_sub h1 h2, integral_const_mul,
      integral_ofReal_riemannianVolume (I := I)
        (fun x ↦ (S.eigenfun j x).re * -laplaceBeltrami I u x)
        (((contMDiff_re_eigenfun S j).continuous.mul
          (continuous_laplaceBeltrami hu).neg).integrable_of_compactSpace),
      integral_ofReal_riemannianVolume (I := I)
        (fun x ↦ (S.eigenfun j x).im * -laplaceBeltrami I u x)
        (((contMDiff_im_eigenfun S j).continuous.mul
          (continuous_laplaceBeltrami hu).neg).integrable_of_compactSpace)]
    have hgre : ∫ x, (S.eigenfun j x).re * -laplaceBeltrami I u x ∂dV =
        S.eigenval j * ∫ x, (S.eigenfun j x).re * u x ∂dV := by
      have h := integral_mul_laplaceBeltrami_right_eq_left (I := I) (contMDiff_re_eigenfun S j)
        (HasCompactSupport.of_compactSpace _) hu
      have hl : (fun x ↦ (S.eigenfun j x).re * -laplaceBeltrami I u x) =
          fun x ↦ -((S.eigenfun j x).re * laplaceBeltrami I u x) := by ext x; ring
      have hr : (fun x ↦ laplaceBeltrami I (fun y ↦ (S.eigenfun j y).re) x * u x) =
          fun x ↦ -S.eigenval j * ((S.eigenfun j x).re * u x) := by
        ext x; rw [laplaceBeltrami_re_eigenfun S j x]; ring
      rw [hl, integral_neg, h, hr, integral_const_mul]
      ring
    have hgim : ∫ x, (S.eigenfun j x).im * -laplaceBeltrami I u x ∂dV =
        S.eigenval j * ∫ x, (S.eigenfun j x).im * u x ∂dV := by
      have h := integral_mul_laplaceBeltrami_right_eq_left (I := I) (contMDiff_im_eigenfun S j)
        (HasCompactSupport.of_compactSpace _) hu
      have hl : (fun x ↦ (S.eigenfun j x).im * -laplaceBeltrami I u x) =
          fun x ↦ -((S.eigenfun j x).im * laplaceBeltrami I u x) := by ext x; ring
      have hr : (fun x ↦ laplaceBeltrami I (fun y ↦ (S.eigenfun j y).im) x * u x) =
          fun x ↦ -S.eigenval j * ((S.eigenfun j x).im * u x) := by
        ext x; rw [laplaceBeltrami_im_eigenfun S j x]; ring
      rw [hl, integral_neg, h, hr, integral_const_mul]
      ring
    rw [hgre, hgim, hcoeff_u j]
    push_cast
    ring
  have hinner_ug : ⟪uLp, gLp⟫_ℂ = ((V⁻¹ * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪uLp x, gLp x⟫_ℂ) =ᵐ[μ]
        fun x ↦ ((-(u x * laplaceBeltrami I u x) : ℝ) : ℂ) := by
      filter_upwards [hu_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      simp [uC, gC, mul_comm]
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul,
      integral_ofReal_riemannianVolume (I := I) (fun x ↦ -(u x * laplaceBeltrami I u x))
        ((hu.continuous.mul (continuous_laplaceBeltrami hu)).neg.integrable_of_compactSpace)]
    have hgreen := integral_mul_laplaceBeltrami (I := I) (hu.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) hu
    have hgrad : ∫ x, -(u x * laplaceBeltrami I u x) ∂dV = ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV := by
      rw [integral_neg, hgreen, neg_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact real_inner_self_eq_norm_sq _
    rw [hgrad, ← Complex.ofReal_mul]
  have hinner_uu : ⟪uLp, uLp⟫_ℂ = ((V⁻¹ * ∫ x, u x ^ 2 ∂dV : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪uLp x, uLp x⟫_ℂ) =ᵐ[μ] fun x ↦ ((u x ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hu_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
      simp [uC, sq]
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul,
      integral_ofReal_riemannianVolume (I := I) (fun x ↦ u x ^ 2)
        ((hu.continuous.pow 2).integrable_of_compactSpace),
      ← Complex.ofReal_mul]
  have hsum_ug : HasSum (fun j : ℕ ↦ S.eigenval j * ‖⟪B j, uLp⟫_ℂ‖ ^ 2)
      (V⁻¹ * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV) := by
    have h := (B.hasSum_inner_mul_inner uLp gLp).map Complex.reCLM.toAddMonoidHom
      Complex.reCLM.continuous
    rw [hinner_ug] at h
    have hfun : (Complex.reCLM.toAddMonoidHom ∘ fun j : ℕ ↦ ⟪uLp, B j⟫_ℂ * ⟪B j, gLp⟫_ℂ) =
        fun j : ℕ ↦ S.eigenval j * ‖⟪B j, uLp⟫_ℂ‖ ^ 2 := by
      ext j
      change Complex.re (⟪uLp, B j⟫_ℂ * ⟪B j, gLp⟫_ℂ) = _
      rw [hcoeff_g j, ← inner_conj_symm uLp (B j)]
      have hc : conj ⟪B j, uLp⟫_ℂ * ((S.eigenval j : ℂ) * ⟪B j, uLp⟫_ℂ) =
          ((S.eigenval j * ‖⟪B j, uLp⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, RCLike.conj_mul]
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hfun] at h
    simpa using h
  have hsum_uu : HasSum (fun j : ℕ ↦ ‖⟪B j, uLp⟫_ℂ‖ ^ 2) (V⁻¹ * ∫ x, u x ^ 2 ∂dV) := by
    have h := (B.hasSum_inner_mul_inner uLp uLp).map Complex.reCLM.toAddMonoidHom
      Complex.reCLM.continuous
    rw [hinner_uu] at h
    have hfun : (Complex.reCLM.toAddMonoidHom ∘ fun j : ℕ ↦ ⟪uLp, B j⟫_ℂ * ⟪B j, uLp⟫_ℂ) =
        fun j : ℕ ↦ ‖⟪B j, uLp⟫_ℂ‖ ^ 2 := by
      ext j
      change Complex.re (⟪uLp, B j⟫_ℂ * ⟪B j, uLp⟫_ℂ) = _
      have hc : conj ⟪B j, uLp⟫_ℂ * ⟪B j, uLp⟫_ℂ = ((‖⟪B j, uLp⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]
        push_cast; rfl
      rw [← inner_conj_symm uLp (B j), hc, Complex.ofReal_re]
    rw [hfun] at h
    simpa using h
  have hle_scaled : S.eigenval k * (V⁻¹ * ∫ x, u x ^ 2 ∂dV) ≤
      V⁻¹ * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV := by
    refine hasSum_le (fun j ↦ ?_) (hsum_uu.mul_left (S.eigenval k)) hsum_ug
    by_cases hjk : j < k
    · have h0 : ⟪B j, uLp⟫_ℂ = 0 := by
        rw [hcoeff_u j, (horth j hjk).1, (horth j hjk).2]
        simp
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (S.eigenval_mono (not_lt.mp hjk)) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hle_scaled hV_pos.le
  have hL : V * (S.eigenval k * (V⁻¹ * ∫ x, u x ^ 2 ∂dV)) =
      S.eigenval k * ∫ x, u x ^ 2 ∂dV := by field_simp [hV_pos.ne']
  have hR : V * (V⁻¹ * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV) =
      ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV := by field_simp [hV_pos.ne']
  linarith

/-- **Lower Rayleigh inequality** for a finite linear combination of the first `k + 1`
eigenfunctions: $\int (\|\nabla \mathrm{Re}\,f\|^2 + \|\nabla \mathrm{Im}\,f\|^2)\,dV \le
\lambda_k \int ((\mathrm{Re}\,f)^2 + (\mathrm{Im}\,f)^2)\,dV$, together with the exact $L^2$ norm
identity. -/
theorem integral_norm_sq_mgradient_le_eigenval_mul_integral_sq
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (S : LaplaceBeltramiSpectralResolution I M) (k : ℕ) (c : Fin (k + 1) → ℂ) :
    let f : M → ℂ := fun x ↦ ∑ j : Fin (k + 1), c j * S.eigenfun j.1 x
    let fre : M → ℝ := fun x ↦ (f x).re
    let fim : M → ℝ := fun x ↦ (f x).im
    ContMDiff I 𝓘(ℝ) 2 fre ∧ ContMDiff I 𝓘(ℝ) 2 fim ∧
    ∫ x, (fre x ^ 2 + fim x ^ 2) ∂riemannianVolume I M =
      riemannianTotalVolume I M * ∑ j : Fin (k + 1), ‖c j‖ ^ 2 ∧
    ∫ x, (‖mgradient I fre x‖ ^ 2 + ‖mgradient I fim x‖ ^ 2) ∂riemannianVolume I M ≤
      S.eigenval k * ∫ x, (fre x ^ 2 + fim x ^ 2) ∂riemannianVolume I M := by
  set dV := riemannianVolume I M
  set V := riemannianTotalVolume I M
  set μ := normalizedRiemannianVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos (I := I) (M := M)
  let f : M → ℂ := fun x ↦ ∑ j : Fin (k + 1), c j * S.eigenfun j.1 x
  let fre : M → ℝ := fun x ↦ (f x).re
  let fim : M → ℝ := fun x ↦ (f x).im
  let g : M → ℂ := fun x ↦ ∑ j : Fin (k + 1), ((S.eigenval j.1 : ℂ) * c j) * S.eigenfun j.1 x
  have hf_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 f := by
    have hsum : ∀ s : Finset (Fin (k + 1)),
        ContMDiff I 𝓘(ℝ, ℂ) 2 (fun x ↦ ∑ j ∈ s, c j * S.eigenfun j.1 x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun _ : M ↦ (0 : ℂ)))
      | @insert a s ha ih =>
        have ha_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun x ↦ c a * S.eigenfun a.1 x) :=
          ((ContinuousLinearMap.lsmul ℝ ℂ (c a)).contDiff.contMDiff.of_le le_top).comp
            (S.mem_eigenspace a.1).1
        have hpt : (fun x ↦ ∑ j ∈ insert a s, c j * S.eigenfun j.1 x) =
            (fun x ↦ c a * S.eigenfun a.1 x) + (fun x ↦ ∑ j ∈ s, c j * S.eigenfun j.1 x) := by
          ext x; simp [Finset.sum_insert ha]
        rw [hpt]
        exact ha_diff.add ih
    exact hsum Finset.univ
  have hfre_diff : ContMDiff I 𝓘(ℝ) 2 fre :=
    (Complex.reCLM.contDiff.contMDiff.of_le le_top).comp hf_diff
  have hfim_diff : ContMDiff I 𝓘(ℝ) 2 fim :=
    (Complex.imCLM.contDiff.contMDiff.of_le le_top).comp hf_diff
  have hlap_f : ∀ x : M, complexLaplaceBeltrami I f x = -g x := by
    have hsum : ∀ s : Finset (Fin (k + 1)), ∀ x : M,
        complexLaplaceBeltrami I (fun y ↦ ∑ j ∈ s, c j * S.eigenfun j.1 y) x =
          -∑ j ∈ s, ((S.eigenval j.1 : ℂ) * c j) * S.eigenfun j.1 x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x
        have h0 : (fun y : M ↦ ∑ j ∈ (∅ : Finset (Fin (k + 1))), c j * S.eigenfun j.1 y) = 0 := by
          ext y; simp
        rw [h0, complexLaplaceBeltrami_zero, Finset.sum_empty, neg_zero]
      | @insert a s ha ih =>
        intro x
        have hterm : (fun y ↦ c a * S.eigenfun a.1 y) ∈
            laplaceBeltramiEigenspace I M (S.eigenval a.1) :=
          (laplaceBeltramiEigenspace I M (S.eigenval a.1)).smul_mem (c a) (S.mem_eigenspace a.1)
        have htail_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun y ↦ ∑ j ∈ s, c j * S.eigenfun j.1 y) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun _ : M ↦ (0 : ℂ)))
          | @insert b t hb iht =>
            have hb_diff : ContMDiff I 𝓘(ℝ, ℂ) 2 (fun y ↦ c b * S.eigenfun b.1 y) :=
              ((ContinuousLinearMap.lsmul ℝ ℂ (c b)).contDiff.contMDiff.of_le le_top).comp
                (S.mem_eigenspace b.1).1
            have hpt : (fun y ↦ ∑ j ∈ insert b t, c j * S.eigenfun j.1 y) =
                (fun y ↦ c b * S.eigenfun b.1 y) + (fun y ↦ ∑ j ∈ t, c j * S.eigenfun j.1 y) := by
              ext y; simp [Finset.sum_insert hb]
            rw [hpt]; exact hb_diff.add iht
        have hpt_add : (fun y ↦ ∑ j ∈ insert a s, c j * S.eigenfun j.1 y) =
            (fun y ↦ c a * S.eigenfun a.1 y) + (fun y ↦ ∑ j ∈ s, c j * S.eigenfun j.1 y) := by
          ext y; simp [Finset.sum_insert ha]
        have h1 : complexLaplaceBeltrami I (fun y ↦ ∑ j ∈ insert a s, c j * S.eigenfun j.1 y) x =
            complexLaplaceBeltrami I (fun y ↦ c a * S.eigenfun a.1 y) x +
              complexLaplaceBeltrami I (fun y ↦ ∑ j ∈ s, c j * S.eigenfun j.1 y) x := by
          rw [hpt_add, complexLaplaceBeltrami_add I hterm.1 htail_diff x]
        rw [h1, hterm.2 x, ih x, Finset.sum_insert ha]
        ring
    exact hsum Finset.univ
  let B := S.hilbertBasis.1
  have horth_fin : Orthonormal ℂ (fun j : Fin (k + 1) ↦ B j.1) :=
    B.orthonormal.comp (fun j : Fin (k + 1) ↦ j.1) (fun _ _ h ↦ Fin.ext h)
  have hf_mem : MemLp f 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf_diff.continuous.continuousOn
    exact MemLp.of_bound hf_diff.continuous.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ hC x (mem_univ x))
  have hg_cont : Continuous g := by
    have := fun j : Fin (k + 1) ↦ S.continuous_eigenfun j.1
    fun_prop
  have hg_mem : MemLp g 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    exact MemLp.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
  have htoLp_sum : ∀ (a : Fin (k + 1) → ℂ)
      (hmem : MemLp (fun x ↦ ∑ j : Fin (k + 1), a j * S.eigenfun j.1 x) 2 μ),
      hmem.toLp _ = ∑ j : Fin (k + 1), a j • B j.1 := by
    intro a hmem
    apply Lp.ext
    have hsum_ae : ((∑ j : Fin (k + 1), a j • B j.1 : Lp ℂ 2 μ) : M → ℂ) =ᵐ[μ]
        fun x ↦ ∑ j : Fin (k + 1), a j * S.eigenfun j.1 x := by
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx; exact hx
      | @insert j₀ s hj₀ ih =>
        rw [Finset.sum_insert hj₀]
        filter_upwards [Lp.coeFn_add (a j₀ • B j₀.1) (∑ j ∈ s, a j • B j.1),
          Lp.coeFn_smul (a j₀) (B j₀.1), S.hilbertBasis.2 j₀.1, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul, h4, Finset.sum_insert hj₀]
    exact hmem.coeFn_toLp.trans hsum_ae.symm
  have hL2_eq : ∫ x, (fre x ^ 2 + fim x ^ 2) ∂dV = V * ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
    have hinner := horth_fin.inner_sum c c Finset.univ
    rw [← htoLp_sum c hf_mem, L2.inner_def] at hinner
    have hae : (fun x ↦ ⟪hf_mem.toLp f x, hf_mem.toLp f x⟫_ℂ) =ᵐ[μ]
        fun x ↦ ((fre x ^ 2 + fim x ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, fre, fim]
        ring
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, fre, fim]
        ring
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul,
      integral_ofReal_riemannianVolume (I := I) (fun x ↦ fre x ^ 2 + fim x ^ 2)
        (((hfre_diff.continuous.pow 2).add
          (hfim_diff.continuous.pow 2)).integrable_of_compactSpace)]
      at hinner
    have hre := congrArg Complex.re hinner
    have hsum_re : (∑ j : Fin (k + 1), conj (c j) * c j).re = ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : conj (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]; push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [← Complex.ofReal_mul, Complex.ofReal_re, hsum_re] at hre
    have hmul := congrArg (fun t ↦ V * t) hre
    simpa [V, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne'] using hmul
  have hgrad_eq : ∫ x, (‖mgradient I fre x‖ ^ 2 + ‖mgradient I fim x‖ ^ 2) ∂dV =
      V * ∑ j : Fin (k + 1), S.eigenval j.1 * ‖c j‖ ^ 2 := by
    have hgre := integral_mul_laplaceBeltrami (I := I) (hfre_diff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) hfre_diff
    have hgim := integral_mul_laplaceBeltrami (I := I) (hfim_diff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) hfim_diff
    have hnorm_re : ∫ x, ‖mgradient I fre x‖ ^ 2 ∂dV =
        ∫ x, -(fre x * laplaceBeltrami I fre x) ∂dV := by
      rw [integral_neg, hgre, neg_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    have hnorm_im : ∫ x, ‖mgradient I fim x‖ ^ 2 ∂dV =
        ∫ x, -(fim x * laplaceBeltrami I fim x) ∂dV := by
      rw [integral_neg, hgim, neg_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    have hint_g1 : Integrable (fun x ↦ ‖mgradient I fre x‖ ^ 2) dV :=
      ((continuous_inner_mgradient (hfre_diff.of_le (by simp))
        (hfre_diff.of_le (by simp))).congr fun x ↦
          real_inner_self_eq_norm_sq _).integrable_of_compactSpace
    have hint_g2 : Integrable (fun x ↦ ‖mgradient I fim x‖ ^ 2) dV :=
      ((continuous_inner_mgradient (hfim_diff.of_le (by simp))
        (hfim_diff.of_le (by simp))).congr fun x ↦
          real_inner_self_eq_norm_sq _).integrable_of_compactSpace
    have hint_l1 : Integrable (fun x ↦ -(fre x * laplaceBeltrami I fre x)) dV :=
      ((hfre_diff.continuous.mul
        (continuous_laplaceBeltrami hfre_diff)).neg).integrable_of_compactSpace
    have hint_l2 : Integrable (fun x ↦ -(fim x * laplaceBeltrami I fim x)) dV :=
      ((hfim_diff.continuous.mul
        (continuous_laplaceBeltrami hfim_diff)).neg).integrable_of_compactSpace
    rw [integral_add hint_g1 hint_g2, hnorm_re, hnorm_im, ← integral_add hint_l1 hint_l2]
    have hpt : (fun x ↦ -(fre x * laplaceBeltrami I fre x) + -(fim x * laplaceBeltrami I fim x)) =
        fun x ↦ (conj (f x) * g x).re := by
      ext x
      have hre := congrArg Complex.re (hlap_f x)
      have him := congrArg Complex.im (hlap_f x)
      rw [complexLaplaceBeltrami_re] at hre
      rw [complexLaplaceBeltrami_im] at him
      simp only [Complex.neg_re, Complex.neg_im] at hre him
      simp only [fre, fim, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
      ring
    rw [hpt]
    have hinner := horth_fin.inner_sum c (fun j ↦ (S.eigenval j.1 : ℂ) * c j) Finset.univ
    rw [← htoLp_sum c hf_mem, ← htoLp_sum (fun j ↦ (S.eigenval j.1 : ℂ) * c j) hg_mem,
      L2.inner_def] at hinner
    have hae : (fun x ↦ ⟪hf_mem.toLp f x, hg_mem.toLp g x⟫_ℂ) =ᵐ[μ]
        fun x ↦ conj (f x) * g x := by
      filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae, integral_normalized_eq_inv_mul (I := I), Complex.real_smul] at hinner
    have hre_int : Integrable (fun x ↦ conj (f x) * g x) dV :=
      ((Complex.continuous_conj.comp hf_diff.continuous).mul hg_cont).integrable_of_compactSpace
    have hre_comm := Complex.reCLM.integral_comp_comm hre_int
    simp only [Complex.reCLM_apply] at hre_comm
    have hre := congrArg Complex.re hinner
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← hre_comm] at hre
    have hsum_re : (∑ j : Fin (k + 1), conj (c j) * ((S.eigenval j.1 : ℂ) * c j)).re =
        ∑ j : Fin (k + 1), S.eigenval j.1 * ‖c j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : conj (c j) * ((S.eigenval j.1 : ℂ) * c j) =
          ((S.eigenval j.1 * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, RCLike.conj_mul]; push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hsum_re] at hre
    have hmul := congrArg (fun t ↦ V * t) hre
    simpa [V, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne'] using hmul
  refine ⟨hfre_diff, hfim_diff, hL2_eq, ?_⟩
  rw [hgrad_eq, hL2_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (S.eigenval_mono (Nat.lt_succ_iff.mp j.2)) (sq_nonneg _)

/-- On a connected compact Riemannian manifold, the first positive-index eigenvalue `S.eigenval 1`
is strictly positive. -/
theorem eigenval_one_pos [ConnectedSpace M] (S : LaplaceBeltramiSpectralResolution I M) :
    0 < S.eigenval 1 := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  set dV := riemannianVolume I M
  set μ := normalizedRiemannianVolume I M
  have h01 : 0 ≤ S.eigenval 1 := S.eigenval_zero ▸ S.eigenval_mono (Nat.zero_le 1)
  rcases eq_or_lt_of_le h01 with hzero | hpos
  · exfalso
    have hconst_of_eig0 : ∀ k : ℕ, S.eigenval k = 0 →
        ∃ z : ℂ, ∀ x : M, S.eigenfun k x = z := by
      intro k hk
      obtain ⟨C_P, hP⟩ :=
        exists_integral_sq_sub_average_le_mul_integral_norm_sq_mgradient (I := I) (M := M)
      have hreal_const : ∀ (g : M → ℝ), ContMDiff I 𝓘(ℝ) 2 g →
          (∀ x : M, laplaceBeltrami I g x = 0) → ∃ a : ℝ, ∀ x : M, g x = a := by
        intro g hg hlap
        have hgrad0 : ∫ x, ‖mgradient I g x‖ ^ 2 ∂dV = 0 := by
          have h := integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
            (I := I) (lam := 0) hg (HasCompactSupport.of_compactSpace _)
            (fun x ↦ by simpa using hlap x)
          simpa using h
        have hpoinc := hP g (hg.of_le (by simp))
        rw [hgrad0, mul_zero] at hpoinc
        have hint0 : ∫ x, (g x - ⨍ y, g y ∂dV) ^ 2 ∂dV = 0 :=
          le_antisymm hpoinc (integral_nonneg fun _ ↦ sq_nonneg _)
        have hcont : Continuous fun x ↦ (g x - ⨍ y, g y ∂dV) ^ 2 :=
          (hg.continuous.sub continuous_const).pow 2
        have hae0 : (fun x ↦ (g x - ⨍ y, g y ∂dV) ^ 2) =ᵐ[dV] fun _ ↦ (0 : ℝ) :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
            hcont.integrable_of_compactSpace).mp hint0
        have heqOn := Measure.eqOn_open_of_ae_eq
          (by rwa [Measure.restrict_univ]) isOpen_univ
          hcont.continuousOn continuousOn_const
        refine ⟨⨍ y, g y ∂dV, fun x ↦ ?_⟩
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heqOn (mem_univ x)))
      obtain ⟨a, ha⟩ := hreal_const (fun x ↦ (S.eigenfun k x).re) (contMDiff_re_eigenfun S k)
        (fun x ↦ by rw [laplaceBeltrami_re_eigenfun S k x, hk]; simp)
      obtain ⟨b, hb⟩ := hreal_const (fun x ↦ (S.eigenfun k x).im) (contMDiff_im_eigenfun S k)
        (fun x ↦ by rw [laplaceBeltrami_im_eigenfun S k x, hk]; simp)
      refine ⟨(a : ℂ) + Complex.I * (b : ℂ), fun x ↦ ?_⟩
      apply Complex.ext <;> simp [ha x, hb x]
    obtain ⟨z₀, hz₀⟩ := hconst_of_eig0 0 S.eigenval_zero
    obtain ⟨z₁, hz₁⟩ := hconst_of_eig0 1 hzero.symm
    have hinner_const : ∀ (j k : ℕ) (a b : ℂ),
        (∀ x : M, S.eigenfun j x = a) → (∀ x : M, S.eigenfun k x = b) →
        ⟪S.hilbertBasis.1 j, S.hilbertBasis.1 k⟫_ℂ = conj a * b := by
      intro j k a b ha hb
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪S.hilbertBasis.1 j x, S.hilbertBasis.1 k x⟫_ℂ) =ᵐ[μ]
          fun _ ↦ conj a * b := by
        filter_upwards [S.hilbertBasis.2 j, S.hilbertBasis.2 k] with x hx1 hx2
        rw [hx1, hx2, ha x, hb x, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hae, integral_const]
      simp [μ]
    have h00 : conj z₀ * z₀ = 1 := by
      have h := orthonormal_iff_ite.mp S.hilbertBasis.1.orthonormal 0 0
      rw [hinner_const 0 0 z₀ z₀ hz₀ hz₀] at h
      simpa using h
    have h11 : conj z₁ * z₁ = 1 := by
      have h := orthonormal_iff_ite.mp S.hilbertBasis.1.orthonormal 1 1
      rw [hinner_const 1 1 z₁ z₁ hz₁ hz₁] at h
      simpa using h
    have h01' : conj z₀ * z₁ = 0 := by
      have h := orthonormal_iff_ite.mp S.hilbertBasis.1.orthonormal 0 1
      rw [hinner_const 0 1 z₀ z₁ hz₀ hz₁] at h
      simpa using h
    have hz0_ne : conj z₀ ≠ 0 := by
      intro h; rw [h, zero_mul] at h00; exact zero_ne_one h00
    have hz1_eq0 : z₁ = 0 := (mul_eq_zero.mp h01').resolve_left hz0_ne
    rw [hz1_eq0, mul_zero] at h11
    exact zero_ne_one h11
  · exact hpos

/-! ### 2. Upper Weyl bound via disjointly supported bumps in a coordinate cube -/

omit [I.Boundaryless] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transplant a scaled Euclidean bump centered at `x₀` of radius `h / 3` inside `ball (L (φ p)) R`
to a smooth function on `M` with quantitative $L^2$ lower bound and gradient energy upper bound. -/
private lemma exists_bump_in_chart_ball
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {r₁ R C_grad h : ℝ} (hr₁t : ball (extChartAt I p p) r₁ ⊆ (extChartAt I p).target)
    (hr₁_ball : ∀ y ∈ ball (extChartAt I p p) r₁,
      chartVolumeDensity (I := I) p ((extChartAt I p).symm y) ∈
        Ioo (chartVolumeDensity (I := I) p p / 2) (2 * chartVolumeDensity (I := I) p p))
    (hR_sub : ball (upperBasisAlign E (extChartAt I p p)) R ⊆
      (upperBasisAlign E).symm ⁻¹' ball (extChartAt I p p) r₁)
    (hgrad_cmp : ∀ y ∈ ball (upperBasisAlign E (extChartAt I p p)) R, ∀ u : M → ℝ,
      DifferentiableAt ℝ (u ∘ (extChartAt I p).symm ∘ (upperBasisAlign E).symm) y →
      ‖mgradient I u ((extChartAt I p).symm ((upperBasisAlign E).symm y))‖ ≤
        C_grad * ‖fderiv ℝ (u ∘ (extChartAt I p).symm ∘ (upperBasisAlign E).symm) y‖)
    (b₀ : ContDiffBump (0 : UpperModelEuclid E)) (hb₀_rOut : b₀.rOut = 1 / 3)
    (hh_pos : 0 < h) (x₀ : UpperModelEuclid E)
    (hcb_sub : closedBall x₀ (h / 3) ⊆ ball (upperBasisAlign E (extChartAt I p p)) R) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧
      tsupport u ⊆ (extChartAt I p).symm '' ((upperBasisAlign E).symm '' closedBall x₀ (h / 3)) ∧
      (chartVolumeDensity (I := I) p p / 2) *
          (h ^ Module.finrank ℝ E * ∫ y : UpperModelEuclid E, (b₀ y) ^ 2 ∂volume) ≤
        ∫ x, (u x) ^ 2 ∂riemannianVolume I M ∧
      ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M ≤
        (2 * chartVolumeDensity (I := I) p p) * C_grad ^ 2 *
          ((h⁻¹) ^ 2 * h ^ Module.finrank ℝ E *
            ∫ y : UpperModelEuclid E, ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) y‖ ^ 2 ∂volume) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  set d := Module.finrank ℝ E
  set dV := riemannianVolume I M
  set L := upperBasisAlign E
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  set I₀ : ℝ := ∫ y : UpperModelEuclid E, (b₀ y) ^ 2 ∂volume
  set D₀ : ℝ := ∫ y : UpperModelEuclid E, ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) y‖ ^ 2 ∂volume
  have hρp_pos : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  let e_aff : UpperModelEuclid E ≃ₜ UpperModelEuclid E :=
    (Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh_pos.ne'))
  let w : UpperModelEuclid E → ℝ := fun y ↦ b₀ (e_aff y)
  have hw_tsupp : tsupport w ⊆ closedBall x₀ (h / 3) := by
    intro y hy
    have h1 : tsupport w = e_aff ⁻¹' tsupport (b₀ : UpperModelEuclid E → ℝ) :=
      tsupport_comp_eq_preimage (b₀ : UpperModelEuclid E → ℝ) e_aff
    rw [h1, mem_preimage, b₀.tsupport_eq, mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm]
    have hnorm : ‖e_aff y‖ = h⁻¹ * ‖y - x₀‖ := by
      change ‖h⁻¹ • (y - x₀)‖ = h⁻¹ * ‖y - x₀‖
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh_pos).le]
    rw [hnorm] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hh_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul, hb₀_rOut] at hmul
    linarith
  have hw_cont : ContDiff ℝ ∞ w := by
    have heq : w = fun y ↦ b₀ (h⁻¹ • (y - x₀)) := by ext y; rfl
    have haff : ContDiff ℝ ∞ (fun y : UpperModelEuclid E ↦ h⁻¹ • (y - x₀)) := by fun_prop
    rw [heq]
    exact b₀.contDiff.comp haff
  have hcont : ContDiff ℝ ∞ (fun z : E ↦ w (L z)) := hw_cont.comp L.contDiff
  have hcs : HasCompactSupport (fun z : E ↦ w (L z)) :=
    (b₀.hasCompactSupport.comp_homeomorph e_aff).comp_homeomorph L.toHomeomorph
  have htsupp_E : tsupport (fun z : E ↦ w (L z)) ⊆ L.symm '' closedBall x₀ (h / 3) := by
    change tsupport (w ∘ L.toHomeomorph) ⊆ L.symm '' closedBall x₀ (h / 3)
    rw [tsupport_comp_eq_preimage w L.toHomeomorph]
    intro z hz
    exact ⟨L z, hw_tsupp hz, L.symm_apply_apply z⟩
  have htsupp_t : tsupport (fun z : E ↦ w (L z)) ⊆ φ.target := by
    intro z hz
    rcases htsupp_E hz with ⟨y, hy, rfl⟩
    exact hr₁t (hR_sub (hcb_sub hy))
  obtain ⟨u, hu_smooth, -, hu_tsupp0, hu_eq0⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) hcont hcs htsupp_t
  have hu_tsupp : tsupport u ⊆ φ.symm '' (L.symm '' closedBall x₀ (h / 3)) :=
    hu_tsupp0.trans (image_mono htsupp_E)
  have hu_eq : ∀ y ∈ ball (L (φ p)) R, u (φ.symm (L.symm y)) = w y := fun y hy ↦ by
    have hyt : L.symm y ∈ φ.target := hr₁t (hR_sub hy)
    simpa only [L.apply_symm_apply] using hu_eq0 (L.symm y) hyt
  have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
      (volume : Measure (UpperModelEuclid E)) :=
    ⟨L.continuous.measurable, map_upperBasisAlign_addHaar⟩
  have hLB_open : IsOpen (L.symm '' ball (L (φ p)) R) :=
    L.symm.toHomeomorph.isOpenMap _ isOpen_ball
  have hLB_sub_t : L.symm '' ball (L (φ p)) R ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact hr₁t (hR_sub hy)
  set U_R : Set M := φ.source ∩ φ ⁻¹' (L.symm '' ball (L (φ p)) R)
  have hUR_open : IsOpen U_R := isOpen_extChartAt_preimage' p hLB_open
  have hUR_sub_src : U_R ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have hUR_img : φ '' U_R = L.symm '' ball (L (φ p)) R := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hLB_sub_t]
  have hpre_ball : L ⁻¹' ball (L (φ p)) R = L.symm '' ball (L (φ p)) R := by
    ext z; constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
  have hmp_ball : MeasurePreserving L
      ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' ball (L (φ p)) R))
      ((volume : Measure (UpperModelEuclid E)).restrict (ball (L (φ p)) R)) :=
    hmp_L.restrict_preimage isOpen_ball.measurableSet
  have hu_tsupp_UR : tsupport u ⊆ U_R := by
    intro x hx
    obtain ⟨z, ⟨y, hy, rfl⟩, rfl⟩ := hu_tsupp hx
    have hyR : y ∈ ball (L (φ p)) R := hcb_sub hy
    have hzt : L.symm y ∈ φ.target := hr₁t (hR_sub hyR)
    refine ⟨φ.map_target hzt, ?_⟩
    rw [mem_preimage, φ.right_inv hzt]
    exact ⟨y, hyR, rfl⟩
  have hint_w_sq : ∫ y in ball (L (φ p)) R, (w y) ^ 2 ∂volume = h ^ d * I₀ := by
    have hcompl : ∀ y ∉ ball (L (φ p)) R, (w y) ^ 2 = 0 := by
      intro y hy
      have hnot : y ∉ tsupport w := fun hmem ↦ hy (hcb_sub (hw_tsupp hmem))
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have htrans : ∫ y : UpperModelEuclid E, (b₀ (h⁻¹ • (y - x₀))) ^ 2 ∂volume =
        ∫ y : UpperModelEuclid E, (b₀ (h⁻¹ • y)) ^ 2 ∂volume := by
      have hmp_sub :
          MeasurePreserving (· + (-x₀)) (volume : Measure (UpperModelEuclid E)) volume :=
        measurePreserving_add_right volume (-x₀)
      have h1 := hmp_sub.integral_comp (Homeomorph.addRight (-x₀)).measurableEmbedding
        (fun y : UpperModelEuclid E ↦ (b₀ (h⁻¹ • y)) ^ 2)
      simpa [sub_eq_add_neg] using h1
    change ∫ y : UpperModelEuclid E, (b₀ (h⁻¹ • (y - x₀))) ^ 2 ∂volume = h ^ d * I₀
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (UpperModelEuclid E)))
      (fun z : UpperModelEuclid E ↦ (b₀ z) ^ 2) h⁻¹ (hR := (inv_pos.mpr hh_pos).le)
    rw [htrans, hsmul, finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  have hint_dw_sq : ∫ y in ball (L (φ p)) R, ‖fderiv ℝ w y‖ ^ 2 ∂volume =
      (h⁻¹) ^ 2 * h ^ d * D₀ := by
    have hfd : ∀ y : UpperModelEuclid E,
        ‖fderiv ℝ w y‖ ^ 2 = (h⁻¹) ^ 2 * ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ)
          (h⁻¹ • (y - x₀))‖ ^ 2 := by
      intro y
      have hg : HasFDerivAt (fun z : UpperModelEuclid E ↦ h⁻¹ • (z - x₀))
          (h⁻¹ • ContinuousLinearMap.id ℝ (UpperModelEuclid E)) y :=
        ((hasFDerivAt_id y).sub_const x₀).const_smul h⁻¹
      have hcomp := (((b₀.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp
        y hg).fderiv
      have hEq : fderiv ℝ w y =
          h⁻¹ • fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) (h⁻¹ • (y - x₀)) := by
        change fderiv ℝ ((b₀ : UpperModelEuclid E → ℝ) ∘ fun z ↦ h⁻¹ • (z - x₀)) y = _
        rw [hcomp]
        ext v; simp
      rw [hEq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh_pos).le, mul_pow]
    have hcompl : ∀ y ∉ ball (L (φ p)) R, ‖fderiv ℝ w y‖ ^ 2 = 0 := by
      intro y hy
      have hnot : y ∉ tsupport w := fun hmem ↦ hy (hcb_sub (hw_tsupp hmem))
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.fderiv_eq]; simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    simp_rw [hfd]
    rw [integral_const_mul]
    have htrans : ∫ y : UpperModelEuclid E,
          ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) (h⁻¹ • (y - x₀))‖ ^ 2 ∂volume =
        ∫ y : UpperModelEuclid E,
          ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) (h⁻¹ • y)‖ ^ 2 ∂volume := by
      have hmp_sub :
          MeasurePreserving (· + (-x₀)) (volume : Measure (UpperModelEuclid E)) volume :=
        measurePreserving_add_right volume (-x₀)
      have h1 := hmp_sub.integral_comp (Homeomorph.addRight (-x₀)).measurableEmbedding
        (fun y : UpperModelEuclid E ↦ ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) (h⁻¹ • y)‖ ^ 2)
      simpa [sub_eq_add_neg] using h1
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (UpperModelEuclid E)))
      (fun z : UpperModelEuclid E ↦ ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) z‖ ^ 2) h⁻¹
      (hR := (inv_pos.mpr hh_pos).le)
    rw [htrans, hsmul, finrank_euclideanSpace_fin, inv_pow h d, inv_inv, smul_eq_mul, mul_assoc]
  have hsymm_cont : ContinuousOn (fun y ↦ φ.symm (L.symm y)) (ball (L (φ p)) R) :=
    (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn
      (fun y hy ↦ hr₁t (hR_sub hy))
  have hmaps_base : MapsTo (fun y ↦ φ.symm (L.symm y)) (ball (L (φ p)) R)
      (trivializationAt E (TangentSpace I) p).baseSet := fun y hy ↦ by
    have hsrc : φ.symm (L.symm y) ∈ φ.source := φ.map_target (hr₁t (hR_sub hy))
    simpa [φ, extChartAt_source] using hsrc
  have hρc : ContinuousOn (fun y ↦ ρ (φ.symm (L.symm y))) (ball (L (φ p)) R) :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) p).continuousOn).comp hsymm_cont hmaps_base
  have hu_l2_lb : (ρ p / 2) * (h ^ d * I₀) ≤ ∫ x, (u x) ^ 2 ∂dV := by
    have hcompl : ∀ x ∉ U_R, (u x) ^ 2 = 0 := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hu_tsupp_UR hmem))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_riemannianVolume_of_subset hUR_sub_src hUR_open.measurableSet, hUR_img,
      ← hpre_ball]
    have hchg := hmp_ball.integral_comp L.toHomeomorph.measurableEmbedding
      (fun y : UpperModelEuclid E ↦ ρ (φ.symm (L.symm y)) * (u (φ.symm (L.symm y))) ^ 2)
    have hchg' : ∫ z in L ⁻¹' ball (L (φ p)) R, ρ (φ.symm z) • (u (φ.symm z)) ^ 2
          ∂(Module.finBasis ℝ E).addHaar =
        ∫ y in ball (L (φ p)) R, ρ (φ.symm (L.symm y)) * (w y) ^ 2 ∂volume := by
      have h1 : ∫ z in L ⁻¹' ball (L (φ p)) R, ρ (φ.symm z) • (u (φ.symm z)) ^ 2
            ∂(Module.finBasis ℝ E).addHaar =
          ∫ y in ball (L (φ p)) R, ρ (φ.symm (L.symm y)) * (u (φ.symm (L.symm y))) ^ 2
            ∂volume := by
        simpa [L.symm_apply_apply, smul_eq_mul] using hchg
      rw [h1]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
      rw [hu_eq y hy]
    rw [hchg', ← hint_w_sq, ← integral_const_mul]
    have hint_w2 : IntegrableOn (fun y ↦ (w y) ^ 2) (ball (L (φ p)) R) volume :=
      (((b₀.continuous.comp e_aff.continuous).pow 2).integrable_of_hasCompactSupport
        ((b₀.hasCompactSupport.comp_homeomorph e_aff).comp_left (g := fun t : ℝ ↦ t ^ 2)
          (zero_pow two_ne_zero))).integrableOn
    have hintR : IntegrableOn (fun y ↦ ρ (φ.symm (L.symm y)) * (w y) ^ 2)
        (ball (L (φ p)) R) volume := by
      have hcont : ContinuousOn (fun y ↦ ρ (φ.symm (L.symm y)) * (w y) ^ 2)
          (ball (L (φ p)) R) :=
        hρc.mul ((b₀.continuous.comp e_aff.continuous).pow 2).continuousOn
      refine Integrable.mono' (hint_w2.const_mul (2 * ρ p))
        (hcont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hρy := hr₁_ball (L.symm y) (hR_sub hy)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hρy.1]) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hρy.2.le (sq_nonneg _)
    refine setIntegral_mono_on (hint_w2.const_mul _) hintR isOpen_ball.measurableSet fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right (hr₁_ball (L.symm y) (hR_sub hy)).1.le (sq_nonneg _)
  have hu_grad_ub : ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV ≤
      (2 * ρ p) * C_grad ^ 2 * ((h⁻¹) ^ 2 * h ^ d * D₀) := by
    have hcompl : ∀ x ∉ U_R, ‖mgradient I u x‖ ^ 2 = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport u := fun hmem ↦ hx (hu_tsupp_UR hmem)
      have hg0 : mgradient I u x = 0 :=
        mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
          mvfderiv_zero)
      simp [hg0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_riemannianVolume_of_subset hUR_sub_src hUR_open.measurableSet, hUR_img,
      ← hpre_ball]
    have hchg := hmp_ball.integral_comp L.toHomeomorph.measurableEmbedding
      (fun y : UpperModelEuclid E ↦ ρ (φ.symm (L.symm y)) *
        ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2)
    have hchg' : ∫ z in L ⁻¹' ball (L (φ p)) R,
          ρ (φ.symm z) • ‖mgradient I u (φ.symm z)‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar =
        ∫ y in ball (L (φ p)) R,
          ρ (φ.symm (L.symm y)) * ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2 ∂volume := by
      rw [← hchg]
      refine setIntegral_congr_fun (isOpen_ball.preimage L.continuous).measurableSet fun z _ ↦ ?_
      have hz : L.symm (L z) = z := L.symm_apply_apply z
      rw [hz, smul_eq_mul]
    rw [hchg', ← hint_dw_sq, ← integral_const_mul]
    have hint_dw : IntegrableOn (fun y ↦ ‖fderiv ℝ w y‖ ^ 2) (ball (L (φ p)) R) volume := by
      have hcont : Continuous fun y ↦ ‖fderiv ℝ w y‖ ^ 2 :=
        ((hw_cont.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2
      have hcs_dw : HasCompactSupport fun y ↦ ‖fderiv ℝ w y‖ ^ 2 := by
        refine HasCompactSupport.of_support_subset_isCompact
          (b₀.hasCompactSupport.comp_homeomorph e_aff) fun y hy ↦ ?_
        by_contra hnot
        have hev : w =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        exact hy (by change ‖fderiv ℝ w y‖ ^ 2 = 0; rw [hev.fderiv_eq]; simp)
      exact (hcont.integrable_of_hasCompactSupport hcs_dw).integrableOn
    have hpt_bound : ∀ y ∈ ball (L (φ p)) R,
        ρ (φ.symm (L.symm y)) * ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2 ≤
          2 * ρ p * C_grad ^ 2 * ‖fderiv ℝ w y‖ ^ 2 := fun y hy ↦ by
      have hρy := hr₁_ball (L.symm y) (hR_sub hy)
      have hev : (u ∘ φ.symm ∘ L.symm) =ᶠ[𝓝 y] w :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hu_eq z hz
      have hdw : DifferentiableAt ℝ w y := hw_cont.differentiable (by simp) y
      have hcmp := hgrad_cmp y hy u (hdw.congr_of_eventuallyEq hev)
      rw [hev.fderiv_eq] at hcmp
      calc ρ (φ.symm (L.symm y)) * ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2
          ≤ (2 * ρ p) * (C_grad * ‖fderiv ℝ w y‖) ^ 2 :=
            mul_le_mul hρy.2.le (pow_le_pow_left₀ (norm_nonneg _) hcmp 2) (sq_nonneg _)
              (by positivity)
        _ = 2 * ρ p * C_grad ^ 2 * ‖fderiv ℝ w y‖ ^ 2 := by ring
    have hintL : IntegrableOn
        (fun y ↦ ρ (φ.symm (L.symm y)) * ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2)
        (ball (L (φ p)) R) volume := by
      have hgc : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 :=
        (continuous_inner_mgradient (hu_smooth.of_le (by simp))
          (hu_smooth.of_le (by simp))).congr fun x ↦ real_inner_self_eq_norm_sq _
      have hcont : ContinuousOn
          (fun y ↦ ρ (φ.symm (L.symm y)) * ‖mgradient I u (φ.symm (L.symm y))‖ ^ 2)
          (ball (L (φ p)) R) :=
        hρc.mul (hgc.comp_continuousOn hsymm_cont)
      refine Integrable.mono' (g := fun y ↦ 2 * ρ p * C_grad ^ 2 * ‖fderiv ℝ w y‖ ^ 2)
        (hint_dw.const_mul _) (hcont.aestronglyMeasurable isOpen_ball.measurableSet) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hρy := hr₁_ball (L.symm y) (hR_sub hy)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hρy.1]) (sq_nonneg _))]
      exact hpt_bound y hy
    exact setIntegral_mono_on hintL (hint_dw.const_mul _) isOpen_ball.measurableSet hpt_bound
  exact ⟨u, hu_smooth, hu_tsupp, hu_l2_lb, hu_grad_ub⟩

/-- **Upper Weyl eigenvalue bound** on any nonempty compact smooth boundaryless Riemannian manifold
of positive dimension `d = Module.finrank ℝ E`: there exists `c₂ > 0` such that
$\lambda_k \le c_2 k^{2/d}$ for all $k \ge 1$. -/
theorem weyl_eigenvalue_upper_bound (hd : 0 < Module.finrank ℝ E)
    (S : LaplaceBeltramiSpectralResolution I M) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ k : ℕ, 1 ≤ k → S.eigenval k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  set d := Module.finrank ℝ E
  set dV := riemannianVolume I M
  set L := upperBasisAlign E
  let p : M := Classical.arbitrary M
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  have hρp_pos : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  obtain ⟨_, _, r₁, hr₁, hr₁t, hr₁_ball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  have hgrad_ev :=
    eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) (M := M) p
      (r := 2) one_lt_two
  have hsymm_tendsto : Tendsto (fun y : UpperModelEuclid E ↦ φ.symm (L.symm y))
      (𝓝 (L (φ p))) (𝓝 p) := by
    have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
      have h := continuousAt_extChartAt_symm (I := I) p
      rwa [ContinuousAt, extChartAt_to_inv] at h
    have h2 : Tendsto L.symm (𝓝 (L (φ p))) (𝓝 (φ p)) := by
      have h := L.symm.continuous.continuousAt (x := L (φ p))
      rwa [ContinuousAt, L.symm_apply_apply] at h
    exact h1.comp h2
  have hball_nhds : L.symm ⁻¹' ball (φ p) r₁ ∈ 𝓝 (L (φ p)) := by
    refine (isOpen_ball.preimage L.symm.continuous).mem_nhds ?_
    rw [mem_preimage, L.symm_apply_apply]
    exact mem_ball_self hr₁
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hball_nhds (hsymm_tendsto.eventually hgrad_ev))
  set C_grad : ℝ :=
    2 * ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ *
      ‖L.toContinuousLinearMap‖ + 1
  have hC_grad_pos : 0 < C_grad := by positivity
  have hgrad_cmp : ∀ y ∈ ball (L (φ p)) R, ∀ u : M → ℝ,
      DifferentiableAt ℝ (u ∘ φ.symm ∘ L.symm) y →
      ‖mgradient I u (φ.symm (L.symm y))‖ ≤ C_grad * ‖fderiv ℝ (u ∘ φ.symm ∘ L.symm) y‖ := by
    intro y hy u hdu
    have hy1 : L.symm y ∈ ball (φ p) r₁ := (hR_ball hy).1
    have hyt : L.symm y ∈ φ.target := hr₁t hy1
    have hdu' : DifferentiableAt ℝ (u ∘ φ.symm ∘ L.symm) (L (L.symm y)) := by
      rwa [L.apply_symm_apply]
    have hdu_E : DifferentiableAt ℝ (u ∘ φ.symm) (L.symm y) := by
      have hcomp := hdu'.comp (L.symm y) L.differentiableAt
      have heq : (u ∘ φ.symm ∘ L.symm) ∘ L = u ∘ φ.symm := by
        ext z; simp [L.symm_apply_apply]
      simpa [heq] using hcomp
    have hbound := (hR_ball hy).2 u (by rwa [φ.right_inv hyt])
    rw [φ.right_inv hyt] at hbound
    have hfderiv_comp : fderiv ℝ (u ∘ φ.symm) (L.symm y) =
        (fderiv ℝ (u ∘ φ.symm ∘ L.symm) y).comp L.toContinuousLinearMap := by
      have hcomp := (hdu'.hasFDerivAt.comp (L.symm y) (L.hasFDerivAt (x := L.symm y))).fderiv
      have heq : (u ∘ φ.symm ∘ L.symm) ∘ L = u ∘ φ.symm := by
        ext z; simp [L.symm_apply_apply]
      rw [heq, L.apply_symm_apply] at hcomp
      exact hcomp
    calc ‖mgradient I u (φ.symm (L.symm y))‖
        ≤ 2 * ‖fderiv ℝ (u ∘ φ.symm) (L.symm y) ∘L
            (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ := hbound
      _ ≤ 2 * (‖fderiv ℝ (u ∘ φ.symm) (L.symm y)‖ *
            ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ((‖fderiv ℝ (u ∘ φ.symm ∘ L.symm) y‖ * ‖L.toContinuousLinearMap‖) *
            ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖) := by
          rw [hfderiv_comp]
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_grad * ‖fderiv ℝ (u ∘ φ.symm ∘ L.symm) y‖ := by
          have hnn : 0 ≤ ‖fderiv ℝ (u ∘ φ.symm ∘ L.symm) y‖ := norm_nonneg _
          dsimp only [C_grad]
          nlinarith
  let b₀ : ContDiffBump (0 : UpperModelEuclid E) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  set I₀ : ℝ := ∫ y : UpperModelEuclid E, (b₀ y) ^ 2 ∂volume
  set D₀ : ℝ := ∫ y : UpperModelEuclid E, ‖fderiv ℝ (b₀ : UpperModelEuclid E → ℝ) y‖ ^ 2 ∂volume
  have hb₀_sq_int : Integrable (fun y : UpperModelEuclid E ↦ (b₀ y) ^ 2) volume :=
    (b₀.continuous.pow 2).integrable_of_hasCompactSupport
      (b₀.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hI₀_pos : 0 < I₀ := by
    have hball_pos : (0 : ℝ) < (volume (ball (0 : UpperModelEuclid E) (1 / 6))).toReal :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : UpperModelEuclid E) (by norm_num)).ne'
        measure_ball_lt_top.ne
    have hle : (volume (ball (0 : UpperModelEuclid E) (1 / 6))).toReal ≤ I₀ := by
      have h1 : ∫ _y in ball (0 : UpperModelEuclid E) (1 / 6), (1 : ℝ) ∂volume =
          (volume (ball (0 : UpperModelEuclid E) (1 / 6))).toReal := by
        simp [Measure.real]
      rw [← h1]
      calc ∫ _y in ball (0 : UpperModelEuclid E) (1 / 6), (1 : ℝ) ∂volume
          ≤ ∫ y in ball (0 : UpperModelEuclid E) (1 / 6), (b₀ y) ^ 2 ∂volume := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hb₀_sq_int.integrableOn isOpen_ball.measurableSet fun y hy ↦ ?_
            have h1y : b₀ y = 1 := b₀.one_of_mem_closedBall (ball_subset_closedBall hy)
            rw [h1y]; norm_num
        _ ≤ I₀ := setIntegral_le_integral hb₀_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    linarith
  have hD₀_nonneg : 0 ≤ D₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set s : ℝ := R / (2 * Real.sqrt d)
  have hs_pos : 0 < s := by positivity
  set C_up : ℝ := (4 * C_grad ^ 2 * D₀) / (I₀ * s ^ 2) + 1
  have hC_up_pos : 0 < C_up := by positivity
  refine ⟨25 * C_up, by positivity, fun k hk ↦ ?_⟩
  set N : ℕ := Nat.ceil ((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set h : ℝ := s / (N : ℝ)
  have hh_pos : 0 < h := div_pos hs_pos hN_real_pos
  let c : (Fin d → Fin N) → UpperModelEuclid E := fun α ↦
    L (φ p) + WithLp.toLp 2 (fun i : Fin d ↦ (((α i : ℕ) : ℝ) + 1 / 2) * h)
  have hcb_sub_ball : ∀ α, closedBall (c α) (h / 3) ⊆ ball (L (φ p)) R := by
    intro α y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    have hcdist : ‖c α - L (φ p)‖ ≤ R / 2 := by
      have hsub : c α - L (φ p) =
          WithLp.toLp 2 (fun i : Fin d ↦ (((α i : ℕ) : ℝ) + 1 / 2) * h) :=
        add_sub_cancel_left _ _
      rw [hsub]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ (((α i : ℕ) : ℝ) + 1 / 2) * h)‖ ^ 2 ≤
          (R / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(((α i : ℕ) : ℝ) + 1 / 2) * h‖ ^ 2
            ≤ ∑ _i : Fin d, s ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi_le : (((α i : ℕ) : ℝ) + 1 / 2) ≤ (N : ℝ) := by
                have hlt : (α i : ℕ) + 1 ≤ N := (α i).2
                have hlt' : ((α i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
                linarith
              have hnn : 0 ≤ (((α i : ℕ) : ℝ) + 1 / 2) * h := by positivity
              have hle_s : (((α i : ℕ) : ℝ) + 1 / 2) * h ≤ s := by
                calc (((α i : ℕ) : ℝ) + 1 / 2) * h ≤ (N : ℝ) * (s / (N : ℝ)) :=
                      mul_le_mul_of_nonneg_right hi_le hh_pos.le
                  _ = s := mul_div_cancel₀ s hN_real_pos.ne'
              rw [Real.norm_of_nonneg hnn]
              exact pow_le_pow_left₀ hnn hle_s 2
          _ = (d : ℝ) * s ^ 2 := by simp
          _ = (R / 2) ^ 2 := by
              dsimp only [s]
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos_real.le]
              field_simp [hd_pos_real.ne']
      exact le_of_sq_le_sq hsq (by positivity)
    have hh_le : h / 3 ≤ R / 6 := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        simpa using Real.sqrt_le_sqrt h1
      have hs_le : s ≤ R / 2 := by
        dsimp only [s]
        have h2 : (2 : ℝ) ≤ 2 * Real.sqrt d := by linarith
        exact div_le_div_of_nonneg_left hR_pos.le two_pos h2
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
      have hh_le_s : h ≤ s := div_le_self hs_pos.le hN_ge1
      linarith
    calc ‖y - L (φ p)‖ = ‖(y - c α) + (c α - L (φ p))‖ := by abel_nf
      _ ≤ ‖y - c α‖ + ‖c α - L (φ p)‖ := norm_add_le _ _
      _ ≤ h / 3 + R / 2 := add_le_add hy hcdist
      _ < R := by linarith
  have hcb_disj :
      Pairwise fun α β ↦ Disjoint (closedBall (c α) (h / 3)) (closedBall (c β) (h / 3)) := by
    intro α β hne
    rw [Set.disjoint_left]
    intro y hyα hyβ
    have hex : ∃ i : Fin d, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hdiff_ge : h ≤ |c α i - c β i| := by
      have h1 : c α i - c β i = (((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)) * h := by
        simp only [c, PiLp.add_apply]; ring
      rw [h1, abs_mul, abs_of_pos hh_pos]
      have hnat_ne : (α i : ℕ) ≠ (β i : ℕ) := fun heq ↦ hi (Fin.ext heq)
      have habs_ge1 : (1 : ℝ) ≤ |((α i : ℕ) : ℝ) - ((β i : ℕ) : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hnat_ne with hlt | hgt
        · have hle : ((α i : ℕ) : ℝ) + 1 ≤ ((β i : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hle : ((β i : ℕ) : ℝ) + 1 ≤ ((α i : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    have hdist_ge : h ≤ dist (c α) (c β) := by
      rw [dist_eq_norm]
      calc h ≤ |c α i - c β i| := hdiff_ge
        _ = ‖(c α - c β) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖c α - c β‖ := PiLp.norm_apply_le _ i
    have htri := dist_triangle_left (c α) (c β) y
    rw [mem_closedBall] at hyα hyβ
    linarith
  choose u hu_smooth hu_tsupp hu_l2_lb hu_grad_ub using fun α : Fin d → Fin N ↦
    exists_bump_in_chart_ball (I := I) (M := M) p hr₁t (fun y hy ↦ (hr₁_ball y hy).2)
      (fun y hy ↦ (hR_ball hy).1) hgrad_cmp b₀ rfl hh_pos (c α) (hcb_sub_ball α)
  have hu_disj : Pairwise fun α β ↦ Disjoint (tsupport (u α)) (tsupport (u β)) := by
    intro α β hne
    rw [Set.disjoint_left]
    intro x hxα hxβ
    obtain ⟨zα, ⟨yα, hyα, rfl⟩, rfl⟩ := hu_tsupp α hxα
    obtain ⟨zβ, ⟨yβ, hyβ, rfl⟩, hxeq⟩ := hu_tsupp β hxβ
    have hzα_t : L.symm yα ∈ φ.target := hr₁t (hR_ball (hcb_sub_ball α hyα)).1
    have hzβ_t : L.symm yβ ∈ φ.target := hr₁t (hR_ball (hcb_sub_ball β hyβ)).1
    have hzeq : L.symm yβ = L.symm yα := by
      have h1 := congrArg φ hxeq
      rwa [φ.right_inv hzβ_t, φ.right_inv hzα_t] at h1
    have hyeq : yβ = yα := L.symm.injective hzeq
    exact Set.disjoint_left.mp (hcb_disj hne) hyα (hyeq ▸ hyβ)
  let Ψ : ((Fin d → Fin N) → ℝ) →ₗ[ℝ] (Fin k → ℝ × ℝ) :=
    { toFun := fun t j ↦
        (∑ α, t α * ∫ x, (S.eigenfun j.1 x).re * u α x ∂dV,
         ∑ α, t α * ∫ x, (S.eigenfun j.1 x).im * u α x ∂dV)
      map_add' := fun t₁ t₂ ↦ by
        ext j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r t ↦ by
        ext j <;> simp [mul_assoc, Finset.mul_sum] }
  have hdim_lt : Module.finrank ℝ (Fin k → ℝ × ℝ) < Module.finrank ℝ ((Fin d → Fin N) → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_pi]
    simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Finset.prod_const]
    have hN_gt : (2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ)) < (N : ℝ) := by
      have h1 : (Nat.ceil ((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) : ℝ) < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith
      exact (Nat.le_ceil _).trans_lt h1
    have hpow : (2 * (k : ℝ) + 1) < (N : ℝ) ^ d := by
      have h1 := Real.rpow_lt_rpow (by positivity) hN_gt hd_pos_real
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos_real.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
      exact h1
    have hnat : 2 * k + 1 < N ^ d := by exact_mod_cast hpow
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Ψ) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrange_le : Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ (Fin k → ℝ × ℝ) :=
      Submodule.finrank_le _
    omega
  have _ : Nontrivial (LinearMap.ker Ψ) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨t, ht_ker⟩, ht_ne⟩ := exists_ne (0 : LinearMap.ker Ψ)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ ht_ne (Subtype.ext h0)
  let U : M → ℝ := fun x ↦ ∑ α : Fin d → Fin N, t α * u α x
  have hU_diff : ContMDiff I 𝓘(ℝ) 2 U := by
    have hsum : ∀ s : Finset (Fin d → Fin N),
        ContMDiff I 𝓘(ℝ) 2 (fun x ↦ ∑ α ∈ s, t α * u α x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ) 2 (fun _ : M ↦ (0 : ℝ)))
      | @insert a s ha ih =>
        have ha_diff : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ t a * u a x) :=
          contMDiff_const.mul ((hu_smooth a).of_le (by simp))
        have hpt : (fun x ↦ ∑ α ∈ insert a s, t α * u α x) =
            (fun x ↦ t a * u a x) + (fun x ↦ ∑ α ∈ s, t α * u α x) := by
          ext x; simp [Finset.sum_insert ha]
        rw [hpt]; exact ha_diff.add ih
    exact hsum Finset.univ
  have hU_orth : ∀ j : ℕ, j < k →
      ∫ x, (S.eigenfun j x).re * U x ∂dV = 0 ∧ ∫ x, (S.eigenfun j x).im * U x ∂dV = 0 := by
    intro j hj
    have hψj := congrFun ht_ker ⟨j, hj⟩
    have hre : ∫ x, (S.eigenfun j x).re * U x ∂dV =
        ∑ α, t α * ∫ x, (S.eigenfun j x).re * u α x ∂dV := by
      have hpt : (fun x ↦ (S.eigenfun j x).re * U x) =
          fun x ↦ ∑ α : Fin d → Fin N, t α * ((S.eigenfun j x).re * u α x) := by
        ext x; simp only [U, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint : ∀ α ∈ (Finset.univ : Finset (Fin d → Fin N)),
          Integrable (fun x ↦ t α * ((S.eigenfun j x).re * u α x)) dV := fun α _ ↦
        (continuous_const.mul ((contMDiff_re_eigenfun S j).continuous.mul
          (hu_smooth α).continuous)).integrable_of_compactSpace
      rw [hpt, integral_finsetSum _ hint]
      refine Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
    have him : ∫ x, (S.eigenfun j x).im * U x ∂dV =
        ∑ α, t α * ∫ x, (S.eigenfun j x).im * u α x ∂dV := by
      have hpt : (fun x ↦ (S.eigenfun j x).im * U x) =
          fun x ↦ ∑ α : Fin d → Fin N, t α * ((S.eigenfun j x).im * u α x) := by
        ext x; simp only [U, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint : ∀ α ∈ (Finset.univ : Finset (Fin d → Fin N)),
          Integrable (fun x ↦ t α * ((S.eigenfun j x).im * u α x)) dV := fun α _ ↦
        (continuous_const.mul ((contMDiff_im_eigenfun S j).continuous.mul
          (hu_smooth α).continuous)).integrable_of_compactSpace
      rw [hpt, integral_finsetSum _ hint]
      refine Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
    exact ⟨hre.trans (congrArg Prod.fst hψj), him.trans (congrArg Prod.snd hψj)⟩
  have hU_sq_pt : ∀ x : M, U x ^ 2 = ∑ α, t α ^ 2 * u α x ^ 2 := by
    intro x
    by_cases hex : ∃ α, x ∈ tsupport (u α)
    · obtain ⟨α₀, hα₀⟩ := hex
      have hother : ∀ α, α ≠ α₀ → u α x = 0 := fun α hne ↦
        image_eq_zero_of_notMem_tsupport (fun hmem ↦ Set.disjoint_left.mp (hu_disj hne) hmem hα₀)
      have h1 : U x = t α₀ * u α₀ x := by
        dsimp only [U]
        rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hother α hne]) (by simp)]
      have h2 : ∑ α, t α ^ 2 * u α x ^ 2 = t α₀ ^ 2 * u α₀ x ^ 2 :=
        Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hother α hne]) (by simp)
      rw [h1, h2, mul_pow]
    · push Not at hex
      have hall : ∀ α, u α x = 0 := fun α ↦ image_eq_zero_of_notMem_tsupport (hex α)
      simp [U, hall]
  have hgradU_eq : ∀ x : M, mgradient I U x = ∑ α, t α • mgradient I (u α) x := by
    have hsum : ∀ s : Finset (Fin d → Fin N), ∀ x : M,
        mgradient I (fun y ↦ ∑ α ∈ s, t α * u α y) x = ∑ α ∈ s, t α • mgradient I (u α) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro x; simp
      | @insert a s ha ih =>
        intro x
        have ha_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ t a * u a y) :=
          (contMDiff_const.mul ((hu_smooth a).of_le (by simp))).mdifferentiable one_ne_zero
        have hs_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ ∑ α ∈ s, t α * u α y) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simpa using mdifferentiable_const
          | @insert b r hb ihr =>
            have hpt : (fun y ↦ ∑ α ∈ insert b r, t α * u α y) =
                (fun y ↦ t b * u b y) + (fun y ↦ ∑ α ∈ r, t α * u α y) := by
              ext y; simp [Finset.sum_insert hb]
            rw [hpt]
            exact ((contMDiff_const.mul ((hu_smooth b).of_le (by simp))).mdifferentiable
              one_ne_zero).add ihr
        have hpt : (fun y ↦ ∑ α ∈ insert a s, t α * u α y) =
            (fun y ↦ t a * u a y) + (fun y ↦ ∑ α ∈ s, t α * u α y) := by
          ext y; simp [Finset.sum_insert ha]
        rw [hpt, mgradient_add ha_md hs_md, Pi.add_apply, ih x, Finset.sum_insert ha]
        have hsm : (fun y ↦ t a * u a y) = t a • u a := by ext y; simp
        rw [hsm, mgradient_smul, Pi.smul_apply]
    exact hsum Finset.univ
  have hgradU_sq_pt : ∀ x : M, ‖mgradient I U x‖ ^ 2 =
      ∑ α, t α ^ 2 * ‖mgradient I (u α) x‖ ^ 2 := by
    intro x
    rw [hgradU_eq x]
    have hzero_grad : ∀ α, x ∉ tsupport (u α) → mgradient I (u α) x = 0 := fun α hnot ↦
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
        mvfderiv_zero)
    by_cases hex : ∃ α, x ∈ tsupport (u α)
    · obtain ⟨α₀, hα₀⟩ := hex
      have hother : ∀ α, α ≠ α₀ → mgradient I (u α) x = 0 := fun α hne ↦
        hzero_grad α (fun hmem ↦ Set.disjoint_left.mp (hu_disj hne) hmem hα₀)
      rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hother α hne]) (by simp),
        Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hother α hne]) (by simp),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · push Not at hex
      simp [fun α ↦ hzero_grad α (hex α)]
  have hU_l2_eq : ∫ x, U x ^ 2 ∂dV = ∑ α, t α ^ 2 * ∫ x, u α x ^ 2 ∂dV := by
    simp_rw [hU_sq_pt]
    have hint : ∀ α ∈ (Finset.univ : Finset (Fin d → Fin N)),
        Integrable (fun x ↦ t α ^ 2 * u α x ^ 2) dV := fun α _ ↦
      (continuous_const.mul ((hu_smooth α).continuous.pow 2)).integrable_of_compactSpace
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
  have hU_grad_eq : ∫ x, ‖mgradient I U x‖ ^ 2 ∂dV =
      ∑ α, t α ^ 2 * ∫ x, ‖mgradient I (u α) x‖ ^ 2 ∂dV := by
    simp_rw [hgradU_sq_pt]
    have hint : ∀ α ∈ (Finset.univ : Finset (Fin d → Fin N)),
        Integrable (fun x ↦ t α ^ 2 * ‖mgradient I (u α) x‖ ^ 2) dV := fun α _ ↦
      (continuous_const.mul ((continuous_inner_mgradient ((hu_smooth α).of_le (by simp))
        ((hu_smooth α).of_le (by simp))).congr fun x ↦
          real_inner_self_eq_norm_sq _)).integrable_of_compactSpace
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
  have hsum_t_pos : 0 < ∑ α, t α ^ 2 := by
    obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp ht_ne0
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hα₀)
      (Finset.single_le_sum (fun α _ ↦ sq_nonneg (t α)) (Finset.mem_univ α₀))
  have hU_l2_pos : 0 < ∫ x, U x ^ 2 ∂dV := by
    rw [hU_l2_eq]
    calc 0 < (ρ p / 2) * (h ^ d * I₀) * ∑ α, t α ^ 2 := by positivity
      _ = ∑ α, t α ^ 2 * ((ρ p / 2) * (h ^ d * I₀)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ α, t α ^ 2 * ∫ x, u α x ^ 2 ∂dV :=
            Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hu_l2_lb α) (sq_nonneg _)
  have hratio_le : ∫ x, ‖mgradient I U x‖ ^ 2 ∂dV ≤ C_up * (N : ℝ) ^ 2 * ∫ x, U x ^ 2 ∂dV := by
    rw [hU_grad_eq, hU_l2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [← mul_assoc, mul_comm (C_up * (N : ℝ) ^ 2) (t α ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : (2 * ρ p) * C_grad ^ 2 * ((h⁻¹) ^ 2 * h ^ d * D₀) ≤
        C_up * (N : ℝ) ^ 2 * ((ρ p / 2) * (h ^ d * I₀)) := by
      have hfactor : (h⁻¹) ^ 2 = (N : ℝ) ^ 2 / s ^ 2 := by
        dsimp only [h]; field_simp [hs_pos.ne', hN_real_pos.ne']
      rw [hfactor]
      have hC_ge : (4 * C_grad ^ 2 * D₀) / (I₀ * s ^ 2) ≤ C_up := by dsimp only [C_up]; linarith
      have hmul := mul_le_mul_of_nonneg_right hC_ge
        (show 0 ≤ (N : ℝ) ^ 2 * ((ρ p / 2) * (h ^ d * I₀)) by positivity)
      have heq : (4 * C_grad ^ 2 * D₀) / (I₀ * s ^ 2) * ((N : ℝ) ^ 2 * ((ρ p / 2) * (h ^ d * I₀))) =
          (2 * ρ p) * C_grad ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * h ^ d * D₀) := by
        field_simp [hI₀_pos.ne', hs_pos.ne']
        ring
      linarith
    exact (hu_grad_ub α).trans (h1.trans (mul_le_mul_of_nonneg_left (hu_l2_lb α) (by positivity)))
  have hray := eigenval_mul_integral_sq_le_integral_norm_sq_mgradient S hU_diff hU_orth
  have heig_le_N : S.eigenval k ≤ C_up * (N : ℝ) ^ 2 :=
    le_of_mul_le_mul_right (hray.trans hratio_le) hU_l2_pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN_le : (N : ℝ) ≤ 5 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hceil_lt : (N : ℝ) ≤ (2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ)) + 2 := by
      have h1 : (Nat.ceil ((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) : ℝ) <
          (2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hNcast : (N : ℝ) = (Nat.ceil ((2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) : ℝ) + 1 := by
        dsimp only [N]; push_cast; rfl
      linarith
    have h3k : (2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ)) ≤ 3 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      calc (2 * (k : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))
          ≤ (3 * (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ = (3 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 3 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hexp : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd)
              hd_pos_real.le
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
    have hkpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow hk_ge1 (by positivity)
    linarith
  have hN_sq : (N : ℝ) ^ 2 ≤ 25 * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    calc (N : ℝ) ^ 2 ≤ (5 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hN_real_pos.le hN_le 2
      _ = 25 * ((k : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (2 : ℝ) := by
          rw [mul_pow, Real.rpow_two]; norm_num
      _ = 25 * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 2; ring
  calc S.eigenval k ≤ C_up * (N : ℝ) ^ 2 := heig_le_N
    _ ≤ C_up * (25 * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hN_sq hC_up_pos.le
    _ = 25 * C_up * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring

end RayleighUpper

end PaperLib.Riemannian
