module

public import PaperLib.Analysis.PDE.MixedParabolic.MixedBoundary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Arbitrary Lagrangian--Eulerian Pullback and Moving-Domain Parabolic Uniqueness

This module develops the arbitrary Lagrangian--Eulerian (ALE) coordinate transformation rules for
time derivatives and spatial Laplacians, uniform ellipticity of the pullback diffusion tensor,
Nanson obliqueness preservation under diffeomorphisms, and uniqueness for homogeneous moving-domain
parabolic initial-boundary value problems with mixed Dirichlet and Nanson-aligned Neumann boundary
conditions.

## Main declarations

* `ParabolicPDE.alePullbackMatrix`, `ParabolicPDE.alePullbackMatrix_def`,
  `ParabolicPDE.alePullbackMatrix_apply`: Jacobian matrix of the ALE reference map.
* `ParabolicPDE.alePullback_time_deriv`, `ParabolicPDE.alePullback_laplacian`: ALE time-derivative
  chain rule and spatial Laplacian pullback.
* `ParabolicPDE.alePullback_uniformlyElliptic_opNorm`,
  `ParabolicPDE.alePullback_uniformlyElliptic`: uniform ellipticity of the pullback diffusion
  tensor `M * Mᵀ` in terms of the operator norm of a right inverse `F`.
* `ParabolicPDE.alePullback_nanson_obliqueness`: Nanson obliqueness preservation at boundary
  spheres.
* `ParabolicPDE.eqOn_zero_of_ale_parabolic_mixed_homogeneous`: uniqueness for homogeneous ALE
  parabolic initial-boundary value problems on moving domains with mixed Dirichlet and
  Nanson-aligned Neumann boundary conditions.
-/

@[expose] public section

noncomputable section

namespace ParabolicPDE

open Filter Function InnerProductSpace Matrix Metric Set RealInnerProductSpace TauCeti
open TauCeti.PDE
open scoped Laplacian Topology

section ALEPullback

/-- Jacobian matrix of an ALE spatial coordinate map `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`
at `x`, with entries `M i k := fderiv ℝ ψ x (EuclideanSpace.single k 1) i`. -/
def alePullbackMatrix {ι : Type*} [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ fderiv ℝ ψ x (EuclideanSpace.single k 1) i

/-- Unfolding equation for `alePullbackMatrix`. -/
theorem alePullbackMatrix_def {ι : Type*} [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    alePullbackMatrix ψ x =
      Matrix.of fun i k ↦ fderiv ℝ ψ x (EuclideanSpace.single k 1) i :=
  rfl

/-- Pointwise entry evaluation of `alePullbackMatrix`. -/
@[simp, grind =]
theorem alePullbackMatrix_apply {ι : Type*} [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (i k : ι) :
    alePullbackMatrix ψ x i k = fderiv ℝ ψ x (EuclideanSpace.single k 1) i :=
  rfl

/-- **ALE time derivative chain rule.**

For a jointly differentiable scalar field `pHat : ℝ → E → ℝ` and a time-dependent spatial map
`ψ : ℝ → E → E` differentiable in time at `(t, x)`,
`∂ₜ(s ↦ pHat s (ψ s x)) t = ∂ₜ(s ↦ pHat s (ψ t x)) t + D_xHat (pHat t) (ψ t x) (∂ₜψ t x)`. -/
theorem alePullback_time_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pHat : ℝ → E → ℝ) (ψ : ℝ → E → E) (t : ℝ) (x : E)
    (hpHat : DifferentiableAt ℝ (Function.uncurry pHat) (t, ψ t x))
    (hψ : DifferentiableAt ℝ (fun s ↦ ψ s x) t) :
    deriv (fun s ↦ pHat s (ψ s x)) t =
      deriv (fun s ↦ pHat s (ψ t x)) t +
        fderiv ℝ (pHat t) (ψ t x) (deriv (fun s ↦ ψ s x) t) := by
  set D := fderiv ℝ (Function.uncurry pHat) (t, ψ t x)
  have h1 : HasDerivAt (fun s ↦ pHat s (ψ s x)) (D (1, deriv (fun s ↦ ψ s x) t)) t := by
    have hcurve : HasDerivAt (fun s ↦ (s, ψ s x)) (1, deriv (fun s ↦ ψ s x) t) t :=
      (hasDerivAt_id t).prodMk hψ.hasDerivAt
    exact hpHat.hasFDerivAt.comp_hasDerivAt t hcurve
  have h2 : HasDerivAt (fun s ↦ pHat s (ψ t x)) (D (1, 0)) t := by
    have hcurve : HasDerivAt (fun s ↦ (s, ψ t x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (ψ t x))
    exact hpHat.hasFDerivAt.comp_hasDerivAt t hcurve
  have h3 : HasFDerivAt (pHat t) (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) (ψ t x) :=
    hpHat.hasFDerivAt.comp (ψ t x)
      ((hasFDerivAt_const (𝕜 := ℝ) (x := ψ t x) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) (ψ t x)))
  rw [h1.deriv, h2.deriv, h3.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

/-- **ALE spatial Laplacian pullback.**

If `pHat` is `C²` at `ψ x` and `ψ` is `C²` at `x`, then the Eulerian Laplacian of `pHat ∘ ψ` at `x`
equals `∑ i, ∑ j, (M * Mᵀ) i j * D²pHat(ψ x)(eᵢ, eⱼ) + DpHat(ψ x)(Δ ψ x)`, where
`M := alePullbackMatrix ψ x`. -/
theorem alePullback_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pHat : EuclideanSpace ℝ ι → ℝ) (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι)
    (hpHat : ContDiffAt ℝ 2 pHat (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (pHat ∘ ψ) x =
      ∑ i, ∑ j, (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ) i j *
        fderiv ℝ (fderiv ℝ pHat) (ψ x) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ pHat (ψ x) (Δ ψ x) := by
  set b := EuclideanSpace.basisFun ι ℝ
  set M := alePullbackMatrix ψ x
  have hcomp_cd : ContDiffAt ℝ 2 (pHat ∘ ψ) x := hpHat.comp x hψ
  have hcomp_diff : DifferentiableAt ℝ (fderiv ℝ (pHat ∘ ψ)) x :=
    (hcomp_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hcomp_diff,
    laplacian_eq_sum_fderiv_fderiv_apply b hψ_diff]
  have hterm : ∀ k : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ (pHat ∘ ψ) y (b k)) x (b k) =
        fderiv ℝ (fderiv ℝ (pHat ∘ ψ)) x (b k) (b k) := fun k ↦ by
    rw [fderiv_clm_apply hcomp_diff (differentiableAt_const _)]
    simp
  have hψterm : ∀ k : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b k)) x (b k) =
        fderiv ℝ (fderiv ℝ ψ) x (b k) (b k) := fun k ↦ by
    rw [fderiv_clm_apply hψ_diff (differentiableAt_const _)]
    simp
  simp_rw [hterm, hψterm, fderiv_fderiv_comp_apply hpHat hψ, Finset.sum_add_distrib, map_sum]
  congr 1
  have hcol : ∀ k : ι, fderiv ℝ ψ x (b k) = ∑ i, M i k • b i := fun k ↦ by
    conv_lhs => rw [← b.sum_repr (fderiv ℝ ψ x (b k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [M, b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  set H := fderiv ℝ (fderiv ℝ pHat) (ψ x)
  calc
    ∑ k, H (fderiv ℝ ψ x (b k)) (fderiv ℝ ψ x (b k))
      = ∑ k, ∑ i, ∑ j, (M i k * M j k) * H (b i) (b j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcol k]
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hpHat.isSymmSndFDerivAt (by simp)).eq (b j) (b i)]
          ring
    _ = ∑ i, ∑ k, ∑ j, (M i k * M j k) * H (b i) (b j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (M i k * M j k) * H (b i) (b j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, (M * Mᵀ) i j *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, b,
            EuclideanSpace.basisFun_apply]

/-- **Uniform ellipticity of the ALE pullback diffusion tensor (operator-norm form).**

If `F` is a right inverse to `fderiv ℝ ψ x`, then `M * Mᵀ` (with `M := alePullbackMatrix ψ x`)
satisfies `‖ξ‖ ^ 2 ≤ ‖F‖ ^ 2 * (M * Mᵀ).toQuadraticForm' ξ` for every `ξ : EuclideanSpace ℝ ι`. -/
theorem alePullback_uniformlyElliptic_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (F : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hF_inv : ∀ ξ : EuclideanSpace ℝ ι, fderiv ℝ ψ x (F ξ) = ξ)
    (ξ : EuclideanSpace ℝ ι) :
    ‖ξ‖ ^ 2 ≤
      ‖F‖ ^ 2 * (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ := by
  set M := alePullbackMatrix ψ x
  set η : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun k ↦ ⟪ξ, fderiv ℝ ψ x (EuclideanSpace.single k 1)⟫
  have hη_coord : ∀ k, η k = ∑ i, M i k * ξ i := fun k ↦ by
    simp only [η, M, alePullbackMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
  have hquad : (M * Mᵀ).toQuadraticForm' ξ = ‖η‖ ^ 2 := by
    rw [toQuadraticForm'_apply, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    have hswap :
        (∑ i, ∑ j, ∑ k, ξ i * (M i k * M j k * ξ j)) =
          ∑ k, ∑ i, ∑ j, ξ i * (M i k * M j k * ξ j) := by
      calc
        ∑ i, ∑ j, ∑ k, ξ i * (M i k * M j k * ξ j)
          = ∑ i, ∑ k, ∑ j, ξ i * (M i k * M j k * ξ j) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ξ i * (M i k * M j k * ξ j) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hη_coord k, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinner_le : ∀ v : EuclideanSpace ℝ ι, ⟪ξ, fderiv ℝ ψ x v⟫ ≤ ‖v‖ * ‖η‖ := fun v ↦ by
    have hv_rep : ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v := by
      simpa using (EuclideanSpace.basisFun ι ℝ).sum_repr v
    have hinner_eq : ⟪ξ, fderiv ℝ ψ x v⟫ = ⟪v, η⟫ := by
      conv_lhs => rw [← hv_rep]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, η]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hinner_eq]
    exact real_inner_le_norm v η
  have hξ_le : ‖ξ‖ ≤ ‖F‖ * ‖η‖ := by
    have h1 : ‖ξ‖ ^ 2 ≤ ‖F‖ * ‖ξ‖ * ‖η‖ := by
      calc
        ‖ξ‖ ^ 2 = ⟪ξ, ξ⟫ := (real_inner_self_eq_norm_sq ξ).symm
        _ = ⟪ξ, fderiv ℝ ψ x (F ξ)⟫ := by rw [hF_inv ξ]
        _ ≤ ‖F ξ‖ * ‖η‖ := hinner_le (F ξ)
        _ ≤ (‖F‖ * ‖ξ‖) * ‖η‖ :=
            mul_le_mul_of_nonneg_right (F.le_opNorm ξ) (norm_nonneg η)
        _ = ‖F‖ * ‖ξ‖ * ‖η‖ := by ring
    rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (norm_nonneg F) (norm_nonneg η)
    · nlinarith
  have hsq : ‖ξ‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖η‖ ^ 2 := by
    have hmul := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le 2
    simpa [mul_pow] using hmul
  rwa [hquad]

/-- **Uniform ellipticity of the ALE pullback diffusion tensor.**

If `F` is a right inverse to `fderiv ℝ ψ x` with operator norm `‖F‖ ≤ C_F` (`0 < C_F`), then
`M * Mᵀ` (with `M := alePullbackMatrix ψ x`) is uniformly elliptic with lower constant `C_F⁻¹ ^ 2`:
`C_F⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤ (M * Mᵀ).toQuadraticForm' ξ` for every `ξ : EuclideanSpace ℝ ι`. -/
theorem alePullback_uniformlyElliptic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (F : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (C_F : ℝ)
    (hC_F : 0 < C_F) (hF_norm : ‖F‖ ≤ C_F)
    (hF_inv : ∀ ξ : EuclideanSpace ℝ ι, fderiv ℝ ψ x (F ξ) = ξ)
    (ξ : EuclideanSpace ℝ ι) :
    C_F⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤
      (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ := by
  have hop := alePullback_uniformlyElliptic_opNorm ψ x F hF_inv ξ
  have hquad_nonneg :
      0 ≤ (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ := by
    by_cases hF0 : ‖F‖ = 0
    · have hξ0 : ‖ξ‖ ^ 2 ≤ 0 := by simpa [hF0] using hop
      have hξ_eq : ξ = 0 := by
        rw [← norm_eq_zero]
        nlinarith [norm_nonneg ξ]
      simp [hξ_eq]
    · have hF_pos : 0 < ‖F‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg F) (Ne.symm hF0))
      exact nonneg_of_mul_nonneg_right ((sq_nonneg ‖ξ‖).trans hop) hF_pos
  have hCF_sq : ‖F‖ ^ 2 ≤ C_F ^ 2 := pow_le_pow_left₀ (norm_nonneg F) hF_norm 2
  have hle : ‖ξ‖ ^ 2 ≤
      C_F ^ 2 * (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ :=
    hop.trans (mul_le_mul_of_nonneg_right hCF_sq hquad_nonneg)
  calc
    C_F⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤
        C_F⁻¹ ^ 2 *
          (C_F ^ 2 * (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (alePullbackMatrix ψ x * (alePullbackMatrix ψ x)ᵀ).toQuadraticForm' ξ := by
      field_simp

/-- **Nanson obliqueness preservation under ALE pullback.**

Let `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` be differentiable at `x₀` with injective
differential `L := fderiv ℝ ψ x₀`, and let `ψ x₀` lie on the sphere `Metric.sphere yHat RHat`
(`0 < RHat`). For the Nanson normal `n := L.adjoint (ψ x₀ - yHat)`, unit normal
`ν := ‖n‖⁻¹ • n`, and pullback direction `βHat := L ν`, we have:
1. `fderiv ℝ (pHat ∘ ψ) x₀ ν = fderiv ℝ pHat (ψ x₀) βHat` for any `pHat` differentiable at `ψ x₀`;
2. `⟪ψ x₀ - yHat, βHat⟫ = ‖n‖ > 0`. -/
theorem alePullback_nanson_obliqueness {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (pHat : EuclideanSpace ℝ ι → ℝ)
    {x₀ yHat : EuclideanSpace ℝ ι} {RHat : ℝ}
    (hRHat : 0 < RHat) (hx₀ : ψ x₀ ∈ Metric.sphere yHat RHat)
    (hψ : DifferentiableAt ℝ ψ x₀) (hpHat : DifferentiableAt ℝ pHat (ψ x₀))
    (hL : Function.Injective (fderiv ℝ ψ x₀)) :
    let L := fderiv ℝ ψ x₀
    let n := L.adjoint (ψ x₀ - yHat)
    let ν := ‖n‖⁻¹ • n
    let βHat := L ν
    fderiv ℝ (pHat ∘ ψ) x₀ ν = fderiv ℝ pHat (ψ x₀) βHat ∧
      ⟪ψ x₀ - yHat, βHat⟫ = ‖n‖ ∧ 0 < ⟪ψ x₀ - yHat, βHat⟫ := by
  intro L n ν βHat
  have hcomp : fderiv ℝ (pHat ∘ ψ) x₀ ν = fderiv ℝ pHat (ψ x₀) βHat := by
    rw [fderiv_comp x₀ hpHat hψ, ContinuousLinearMap.comp_apply]
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hL_surj : Function.Surjective (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
      LinearMap.injective_iff_surjective.mp hL
    obtain ⟨w, hw⟩ := hL_surj (ψ x₀ - yHat)
    have hw' : L w = ψ x₀ - yHat := hw
    have hnorm0 : ⟪ψ x₀ - yHat, ψ x₀ - yHat⟫ = 0 := by
      calc
        ⟪ψ x₀ - yHat, ψ x₀ - yHat⟫ = ⟪ψ x₀ - yHat, L w⟫ := by rw [hw']
        _ = ⟪L.adjoint (ψ x₀ - yHat), w⟫ :=
            (ContinuousLinearMap.adjoint_inner_left L w (ψ x₀ - yHat)).symm
        _ = ⟪n, w⟫ := rfl
        _ = 0 := by rw [hn0, inner_zero_left]
    have hdiff0 : ψ x₀ - yHat = 0 := inner_self_eq_zero.mp hnorm0
    have hdist : dist (ψ x₀) yHat = RHat := mem_sphere.mp hx₀
    rw [dist_eq_norm, hdiff0, norm_zero] at hdist
    exact hRHat.ne hdist
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  have hinner : ⟪ψ x₀ - yHat, βHat⟫ = ‖n‖ := by
    calc
      ⟪ψ x₀ - yHat, βHat⟫ = ⟪ψ x₀ - yHat, L (‖n‖⁻¹ • n)⟫ := rfl
      _ = ‖n‖⁻¹ * ⟪ψ x₀ - yHat, L n⟫ := by
          rw [map_smul, inner_smul_right]
      _ = ‖n‖⁻¹ * ⟪L.adjoint (ψ x₀ - yHat), n⟫ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
      _ = ‖n‖⁻¹ * ⟪n, n⟫ := rfl
      _ = ‖n‖⁻¹ * ‖n‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖n‖ := by field_simp
  exact ⟨hcomp, hinner, hinner.symm ▸ hn_pos⟩

/-- **Within-domain Nanson obliqueness preservation under ALE pullback.**

If `ψ` and `ψInv` are locally inverse at `x₀` and `ψ x₀ ∈ Metric.sphere yHat RHat` (`0 < RHat`),
`MapsTo ψInv KHat K`, and `p` admits a within-`K` Fréchet derivative `L_p` at `x₀`, then
`p ∘ ψInv` admits the within-`KHat` Fréchet derivative `L_p.comp L_inv` at `ψ x₀` whose value on
`βHat := L ν` equals `L_p ν` for the Nanson unit normal `ν`, with `0 < ⟪ψ x₀ - yHat, βHat⟫`. -/
private theorem alePullback_nanson_obliqueness_within {ι : Type*} [Fintype ι]
    (ψ ψInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι → ℝ)
    {K KHat : Set (EuclideanSpace ℝ ι)} {x₀ yHat : EuclideanSpace ℝ ι} {RHat : ℝ}
    {L L_inv : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {L_p : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hRHat : 0 < RHat) (hx₀ : ψ x₀ ∈ Metric.sphere yHat RHat)
    (hinv_eq : ψInv (ψ x₀) = x₀)
    (_hψ : HasFDerivAt ψ L x₀) (hψInv : HasFDerivAt ψInv L_inv (ψ x₀))
    (hLinv : L_inv.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
    (hmaps : MapsTo ψInv KHat K) (hp : HasFDerivWithinAt p L_p K x₀) :
    let n := L.adjoint (ψ x₀ - yHat)
    let ν := ‖n‖⁻¹ • n
    let βHat := L ν
    HasFDerivWithinAt (p ∘ ψInv) (L_p.comp L_inv) KHat (ψ x₀) ∧
      (L_p.comp L_inv) βHat = L_p ν ∧
      ⟪ψ x₀ - yHat, βHat⟫ = ‖n‖ ∧ 0 < ⟪ψ x₀ - yHat, βHat⟫ := by
  intro n ν βHat
  have hL_inj : Function.Injective L := fun u v huv ↦ by
    have h1 := congrArg L_inv huv
    simpa [ContinuousLinearMap.comp_apply] using
      (DFunLike.congr_fun hLinv u).symm.trans (h1.trans (DFunLike.congr_fun hLinv v))
  have hp' : HasFDerivWithinAt p L_p K (ψInv (ψ x₀)) := by rwa [hinv_eq]
  have hwithin : HasFDerivWithinAt (p ∘ ψInv) (L_p.comp L_inv) KHat (ψ x₀) :=
    hp'.comp (ψ x₀) hψInv.hasFDerivWithinAt hmaps
  have hval : (L_p.comp L_inv) βHat = L_p ν := by
    rw [ContinuousLinearMap.comp_apply]
    have hinv_act : L_inv (L ν) = ν := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hLinv ν
    rw [hinv_act]
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hL_surj : Function.Surjective (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
      LinearMap.injective_iff_surjective.mp hL_inj
    obtain ⟨w, hw⟩ := hL_surj (ψ x₀ - yHat)
    have hw' : L w = ψ x₀ - yHat := hw
    have hnorm0 : ⟪ψ x₀ - yHat, ψ x₀ - yHat⟫ = 0 := by
      calc
        ⟪ψ x₀ - yHat, ψ x₀ - yHat⟫ = ⟪ψ x₀ - yHat, L w⟫ := by rw [hw']
        _ = ⟪L.adjoint (ψ x₀ - yHat), w⟫ :=
            (ContinuousLinearMap.adjoint_inner_left L w (ψ x₀ - yHat)).symm
        _ = ⟪n, w⟫ := rfl
        _ = 0 := by rw [hn0, inner_zero_left]
    have hdiff0 : ψ x₀ - yHat = 0 := inner_self_eq_zero.mp hnorm0
    have hdist : dist (ψ x₀) yHat = RHat := mem_sphere.mp hx₀
    rw [dist_eq_norm, hdiff0, norm_zero] at hdist
    exact hRHat.ne hdist
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  have hinner : ⟪ψ x₀ - yHat, βHat⟫ = ‖n‖ := by
    calc
      ⟪ψ x₀ - yHat, βHat⟫ = ⟪ψ x₀ - yHat, L (‖n‖⁻¹ • n)⟫ := rfl
      _ = ‖n‖⁻¹ * ⟪ψ x₀ - yHat, L n⟫ := by
          rw [map_smul, inner_smul_right]
      _ = ‖n‖⁻¹ * ⟪L.adjoint (ψ x₀ - yHat), n⟫ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
      _ = ‖n‖⁻¹ * ⟪n, n⟫ := rfl
      _ = ‖n‖⁻¹ * ‖n‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖n‖ := by field_simp
  exact ⟨hwithin, hval, hinner, hinner.symm ▸ hn_pos⟩

end ALEPullback

section ALEUniqueness

/-- **Uniqueness for homogeneous ALE parabolic equations with mixed boundary conditions on moving
domains.**

Let `K t` (`t ∈ [0, T]`) be a family of moving spatial domains mapped diffeomorphically onto a
fixed compact reference domain `KHat` by `ψ t` with inverse `ψInv t` (`ψ t '' K t = KHat`,
`ψ t '' interior (K t) = interior KHat`, `ψ t '' frontier (K t) = frontier KHat`), and let
`GammaD t ⊆ frontier (K t)` satisfy `ψ t '' GammaD t = ψ 0 '' GammaD 0`.

Suppose `Φ` is jointly continuous on the space-time domain, spatially `C²` and jointly
differentiable on the open space-time domain, solves the homogeneous ALE parabolic equation
`∂ₜΦ(t, x) + D_x Φ(t)(u_m(t, x)) - ν(t, x) Δ_x Φ(t) - D_x Φ(t)(w(t, x)) - c(t, x) Φ(t, x) = 0`
on `(0, T) × interior (K t)` under uniform diffusivity `0 < ν_min ≤ ν ≤ ν_max`, bounded Jacobian
and mesh velocity/Laplacian, bounded drift `u_m, w`, and reaction bound `c ≤ γ`, vanishes on
`{0} × K 0` and on `[0, T] × GammaD t`, and has zero directional derivative along Nanson-aligned
normals on `frontier (K t) \ GammaD t`. Then `Φ t x = 0` for all `t ∈ [0, T]` and `x ∈ K t`. -/
theorem eqOn_zero_of_ale_parabolic_mixed_homogeneous
    {ι : Type*} [Fintype ι]
    (K GammaD : ℝ → Set (EuclideanSpace ℝ ι)) (KHat : Set (EuclideanSpace ℝ ι))
    (ψ ψInv : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u_m w : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ν c Φ : ℝ → EuclideanSpace ℝ ι → ℝ)
    {T ν_min ν_max C_L C_F C_Δ C_t C_u C_w γ : ℝ}
    (hKHat : IsCompact KHat)
    (hψ_left : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, ψInv t (ψ t x) = x)
    (hψ_right : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ xHat, ψ t (ψInv t xHat) = xHat)
    (hψ_K : ∀ ⦃t⦄, t ∈ Icc 0 T → ψ t '' K t = KHat)
    (hψ_int : ∀ ⦃t⦄, t ∈ Icc 0 T → ψ t '' interior (K t) = interior KHat)
    (hψ_fr : ∀ ⦃t⦄, t ∈ Icc 0 T → ψ t '' frontier (K t) = frontier KHat)
    (hGammaD_sub : ∀ ⦃t⦄, t ∈ Icc 0 T → GammaD t ⊆ frontier (K t))
    (hGammaD_inv : ∀ ⦃t⦄, t ∈ Icc 0 T → ψ t '' GammaD t = ψ 0 '' GammaD 0)
    (hψ_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (ψ t))
    (hψInv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (ψInv t))
    (hψ_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (Function.uncurry ψ) (t, x))
    (hψInv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ xHat,
      DifferentiableAt ℝ (Function.uncurry ψInv) (t, xHat))
    (hψInv_cont : ContinuousOn (Function.uncurry ψInv) (Icc 0 T ×ˢ KHat))
    (hΦ_cont : ContinuousOn (Function.uncurry Φ)
      {p : ℝ × EuclideanSpace ℝ ι | p.1 ∈ Icc 0 T ∧ p.2 ∈ K p.1})
    (hΦ_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) → ContDiffAt ℝ 2 (Φ t) x)
    (hΦ_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) →
      DifferentiableAt ℝ (Function.uncurry Φ) (t, x))
    (hν_pos : 0 < ν_min)
    (hν_bound : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) →
      ν_min ≤ ν t x ∧ ν t x ≤ ν_max)
    (hψ_jac : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) →
      ‖fderiv ℝ (ψ t) x‖ ≤ C_L ∧ ‖Laplacian.laplacian (ψ t) x‖ ≤ C_Δ ∧
        ‖deriv (fun s ↦ ψ s x) t‖ ≤ C_t)
    (hψInv_jac : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
      ‖fderiv ℝ (ψInv t) xHat‖ ≤ C_F)
    (hvel_bound : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) →
      ‖u_m t x‖ ≤ C_u ∧ ‖w t x‖ ≤ C_w)
    (hc_bound : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) → c t x ≤ γ)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (K t) →
      deriv (fun s ↦ Φ s x) t + fderiv ℝ (Φ t) x (u_m t x) -
        ν t x * Laplacian.laplacian (Φ t) x - fderiv ℝ (Φ t) x (w t x) - c t x * Φ t x = 0)
    (hinit : ∀ ⦃x⦄, x ∈ K 0 → Φ 0 x = 0)
    (hdir : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ GammaD t → Φ t x = 0)
    (hneum : ∀ ⦃xHat₀⦄, xHat₀ ∈ frontier KHat \ (ψ 0 '' GammaD 0) →
      ∃ yHat RHat, 0 < RHat ∧ Metric.ball yHat RHat ⊆ interior KHat ∧
        xHat₀ ∈ Metric.sphere yHat RHat ∧
        ∀ ⦃t⦄, t ∈ Ioo 0 T →
          let x₀ := ψInv t xHat₀
          let n := ‖(fderiv ℝ (ψ t) x₀).adjoint (xHat₀ - yHat)‖⁻¹ •
            (fderiv ℝ (ψ t) x₀).adjoint (xHat₀ - yHat)
          ∃ L : EuclideanSpace ℝ ι →L[ℝ] ℝ, HasFDerivWithinAt (Φ t) L (K t) x₀ ∧ L n = 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K t → Φ t x = 0 := by
  classical
  rcases lt_or_ge 0 T with hT | hT
  · set GammaDHat := ψ 0 '' GammaD 0
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have hGammaDHat_sub : GammaDHat ⊆ frontier KHat := by
      rw [← hψ_fr h0_mem]
      exact image_mono (hGammaD_sub h0_mem)
    have hmaps_K : ∀ ⦃t⦄, t ∈ Icc 0 T → MapsTo (ψInv t) KHat (K t) := by
      intro t ht xHat hxHat
      rw [← hψ_K ht] at hxHat
      obtain ⟨x, hx, rfl⟩ := hxHat
      rwa [hψ_left ht x]
    have hmaps_int : ∀ ⦃t⦄, t ∈ Icc 0 T → MapsTo (ψInv t) (interior KHat) (interior (K t)) := by
      intro t ht xHat hxHat
      rw [← hψ_int ht] at hxHat
      obtain ⟨x, hx, rfl⟩ := hxHat
      rwa [hψ_left ht x]
    have hmaps_D : ∀ ⦃t⦄, t ∈ Icc 0 T → MapsTo (ψInv t) GammaDHat (GammaD t) := by
      intro t ht xHat hxHat
      have hxHat' : xHat ∈ ψ t '' GammaD t := (hGammaD_inv ht).symm ▸ hxHat
      obtain ⟨x, hx, rfl⟩ := hxHat'
      rwa [hψ_left ht x]
    set ΦHat : ℝ → EuclideanSpace ℝ ι → ℝ := fun t xHat ↦ Φ t (ψInv t xHat)
    set aHat : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun t xHat ↦
      let x := ψInv t xHat
      let M := alePullbackMatrix (ψ t) x
      ν t x • (M * Mᵀ)
    set bHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t xHat ↦
      let x := ψInv t xHat
      fderiv ℝ (ψ t) x (w t x - u_m t x) - deriv (fun s ↦ ψ s x) t +
        ν t x • Laplacian.laplacian (ψ t) x
    set cHat : ℝ → EuclideanSpace ℝ ι → ℝ := fun t xHat ↦ c t (ψInv t xHat)
    have hΦHat_cont : ContinuousOn (Function.uncurry ΦHat) (Icc 0 T ×ˢ KHat) := by
      have hg_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p.1, ψInv p.1 p.2))
          (Icc 0 T ×ˢ KHat) :=
        continuousOn_fst.prodMk hψInv_cont
      have hg_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p.1, ψInv p.1 p.2))
          (Icc 0 T ×ˢ KHat) {p : ℝ × EuclideanSpace ℝ ι | p.1 ∈ Icc 0 T ∧ p.2 ∈ K p.1} := by
        rintro ⟨t, xHat⟩ ⟨ht, hxHat⟩
        exact ⟨ht, hmaps_K ht hxHat⟩
      exact hΦ_cont.comp hg_cont hg_maps
    have hΦHat_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
        ContDiffAt ℝ 2 (ΦHat t) xHat := by
      intro t ht xHat hxHat
      have hx_int : ψInv t xHat ∈ interior (K t) := hmaps_int (Ioo_subset_Icc_self ht) hxHat
      exact (hΦ_cd ht hx_int).comp xHat (hψInv_cd ht).contDiffAt
    have hΦHat_joint : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
        DifferentiableAt ℝ (Function.uncurry ΦHat) (t, xHat) := by
      intro t ht xHat hxHat
      have hx_int : ψInv t xHat ∈ interior (K t) := hmaps_int (Ioo_subset_Icc_self ht) hxHat
      have hg_diff : DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p.1, ψInv p.1 p.2)) (t, xHat) :=
        differentiableAt_fst.prodMk (hψInv_diff ht xHat)
      exact (hΦ_diff ht hx_int).comp (t, xHat) hg_diff
    have hΦHat_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
        DifferentiableAt ℝ (fun s ↦ ΦHat s xHat) t := by
      intro t ht xHat hxHat
      have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦ (s, xHat)) t :=
        differentiableAt_id.prodMk (differentiableAt_const xHat)
      exact (hΦHat_joint ht hxHat).comp t hcurve
    have haHat_nonneg : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
        ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (aHat t xHat).toQuadraticForm' ξ := by
      intro t ht xHat hxHat ξ
      have hx_int : ψInv t xHat ∈ interior (K t) := hmaps_int (Ioo_subset_Icc_self ht) hxHat
      have hν_nonneg : 0 ≤ ν t (ψInv t xHat) := hν_pos.le.trans (hν_bound ht hx_int).1
      set M := alePullbackMatrix (ψ t) (ψInv t xHat)
      have hMM : 0 ≤ (M * Mᵀ).toQuadraticForm' ξ := by
        rw [toQuadraticForm'_apply]
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        have hsum_sq :
            (∑ k, (∑ i, M i k * ξ i) ^ 2) =
              ∑ i, ∑ j, ∑ k, ξ i * (M i k * M j k * ξ j) := by
          have h1 : ∀ k, (∑ i, M i k * ξ i) ^ 2 = ∑ i, ∑ j, ξ i * (M i k * M j k * ξ j) :=
            fun k ↦ by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [← hsum_sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      change 0 ≤ (ν t (ψInv t xHat) • (M * Mᵀ)).toQuadraticForm' ξ
      rw [toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul]
      exact mul_nonneg hν_nonneg hMM
    have hP_eq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃xHat⦄, xHat ∈ interior KHat →
        parabolicNonDivOp aHat bHat cHat ΦHat t xHat =
          parabolicNonDivOp aHat bHat cHat 0 t xHat := by
      intro t ht xHat hxHat
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      set x := ψInv t xHat
      have hx_int : x ∈ interior (K t) := hmaps_int ht_cc hxHat
      have hψx : ψ t x = xHat := hψ_right ht_cc xHat
      have hdt_ev : (fun s ↦ ΦHat s (ψ s x)) =ᶠ[𝓝 t] (fun s ↦ Φ s x) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
          simp only [ΦHat, hψ_left (Ioo_subset_Icc_self hs) x]
      have hψ_diff_t : DifferentiableAt ℝ (fun s ↦ ψ s x) t := by
        have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
          differentiableAt_id.prodMk (differentiableAt_const x)
        exact (hψ_diff ht x).comp t hcurve
      have htime : deriv (fun s ↦ Φ s x) t =
          deriv (fun s ↦ ΦHat s xHat) t +
            fderiv ℝ (ΦHat t) xHat (deriv (fun s ↦ ψ s x) t) := by
        rw [← hdt_ev.deriv_eq]
        have htd := alePullback_time_deriv ΦHat ψ t x (hψx ▸ hΦHat_joint ht hxHat) hψ_diff_t
        rwa [hψx] at htd
      have hΦ_eq : Φ t = ΦHat t ∘ ψ t := funext fun z ↦ by
        simp only [Function.comp_apply, ΦHat, hψ_left ht_cc z]
      have hlap : Δ (Φ t) x =
          ∑ i, ∑ j, (alePullbackMatrix (ψ t) x * (alePullbackMatrix (ψ t) x)ᵀ) i j *
            fderiv ℝ (fderiv ℝ (ΦHat t)) xHat (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            fderiv ℝ (ΦHat t) xHat (Δ (ψ t) x) := by
        rw [hΦ_eq]
        have hl := alePullback_laplacian (ΦHat t) (ψ t) x
          (hψx ▸ hΦHat_cd ht hxHat) (hψ_cd ht).contDiffAt
        rwa [hψx] at hl
      have hΦHat_diff_x : DifferentiableAt ℝ (ΦHat t) xHat :=
        (hΦHat_cd ht hxHat).differentiableAt (by norm_num)
      have hψ_diff_x : DifferentiableAt ℝ (ψ t) x :=
        (hψ_cd ht).contDiffAt.differentiableAt (by norm_num)
      have hgrad_um : fderiv ℝ (Φ t) x (u_m t x) =
          fderiv ℝ (ΦHat t) xHat (fderiv ℝ (ψ t) x (u_m t x)) := by
        rw [hΦ_eq, fderiv_comp x (hψx ▸ hΦHat_diff_x) hψ_diff_x, hψx,
          ContinuousLinearMap.comp_apply]
      have hgrad_w : fderiv ℝ (Φ t) x (w t x) =
          fderiv ℝ (ΦHat t) xHat (fderiv ℝ (ψ t) x (w t x)) := by
        rw [hΦ_eq, fderiv_comp x (hψx ▸ hΦHat_diff_x) hψ_diff_x, hψx,
          ContinuousLinearMap.comp_apply]
      have hzero_op : parabolicNonDivOp aHat bHat cHat 0 t xHat = 0 := by
        simp [parabolicNonDivOp_apply]
      rw [hzero_op]
      have hpde_tx := hpde ht hx_int
      rw [htime, hlap, hgrad_um, hgrad_w] at hpde_tx
      rw [parabolicNonDivOp_apply]
      change deriv (fun s ↦ ΦHat s xHat) t -
        ∑ i, ∑ j, (ν t x • (alePullbackMatrix (ψ t) x * (alePullbackMatrix (ψ t) x)ᵀ)) i j *
          fderiv ℝ (fderiv ℝ (ΦHat t)) xHat (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) -
        fderiv ℝ (ΦHat t) xHat (fderiv ℝ (ψ t) x (w t x - u_m t x) - deriv (fun s ↦ ψ s x) t +
          ν t x • Δ (ψ t) x) -
        c t x * ΦHat t xHat = 0
      have hsum_smul : ∑ i, ∑ j,
          (ν t x • (alePullbackMatrix (ψ t) x * (alePullbackMatrix (ψ t) x)ᵀ)) i j *
            fderiv ℝ (fderiv ℝ (ΦHat t)) xHat (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
          ν t x * ∑ i, ∑ j, (alePullbackMatrix (ψ t) x * (alePullbackMatrix (ψ t) x)ᵀ) i j *
            fderiv ℝ (fderiv ℝ (ΦHat t)) xHat (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring
      have hfderiv_lin : fderiv ℝ (ΦHat t) xHat
          (fderiv ℝ (ψ t) x (w t x - u_m t x) - deriv (fun s ↦ ψ s x) t +
            ν t x • Δ (ψ t) x) =
          fderiv ℝ (ΦHat t) xHat (fderiv ℝ (ψ t) x (w t x)) -
            fderiv ℝ (ΦHat t) xHat (fderiv ℝ (ψ t) x (u_m t x)) -
            fderiv ℝ (ΦHat t) xHat (deriv (fun s ↦ ψ s x) t) +
            ν t x * fderiv ℝ (ΦHat t) xHat (Δ (ψ t) x) := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
      have hΦ_val : Φ t x = ΦHat t xHat := by
        simp only [ΦHat, x]
      rw [hsum_smul, hfderiv_lin]
      rw [hΦ_val] at hpde_tx
      linarith
    set C_F' := max C_F 1
    have hC_F' : 0 < C_F' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set C_L' := max C_L 0
    have hC_L' : 0 ≤ C_L' := le_max_right _ _
    set ν_max' := max ν_max ν_min
    have hν_max' : 0 ≤ ν_max' := hν_pos.le.trans (le_max_right _ _)
    set C_u' := max C_u 0
    have hC_u' : 0 ≤ C_u' := le_max_right _ _
    set C_w' := max C_w 0
    have hC_w' : 0 ≤ C_w' := le_max_right _ _
    set C_t' := max C_t 0
    have hC_t' : 0 ≤ C_t' := le_max_right _ _
    set C_Δ' := max C_Δ 0
    have hC_Δ' : 0 ≤ C_Δ' := le_max_right _ _
    set lam := ν_min * C_F'⁻¹ ^ 2
    have hlam : 0 < lam := by positivity
    set Λ := ν_max' * (Fintype.card ι * C_L' ^ 2)
    set β₀ := C_L' * (C_w' + C_u') + C_t' + ν_max' * C_Δ'
    have huniq := eqOn_of_parabolic_mixed_robin_eq (a := aHat) (b := bHat) (c := cHat)
      (α_R := 0) (u₁ := ΦHat) (u₂ := 0) (γ := γ)
      hKHat hGammaDHat_sub haHat_nonneg
      (fun t ht xHat hxHat ↦ hc_bound ht (hmaps_int (Ioo_subset_Icc_self ht) hxHat))
      hΦHat_cont continuousOn_const
      hΦHat_cd (fun _ _ _ _ ↦ contDiffAt_const)
      hΦHat_diff (fun _ _ _ _ ↦ differentiableAt_const _)
      hP_eq
      (fun _ _ _ _ ↦ le_rfl)
      (fun xHat₀ hxHat₀ ↦ by
        obtain ⟨yHat, RHat, hRHat, hball_sub, hxHat₀_sph, hneum_t⟩ := hneum hxHat₀
        refine ⟨yHat, RHat, lam, Λ, β₀, hRHat, hball_sub, hxHat₀_sph, hlam, ?_, ?_, ?_, ?_⟩
        · rintro ⟨s, zHat⟩ ⟨hs, hzHat⟩ ξ
          have hzHat_int : zHat ∈ interior KHat := hball_sub hzHat
          have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
          set z := ψInv s zHat
          have hz_int : z ∈ interior (K s) := hmaps_int hs_cc hzHat_int
          have hψz : ψ s z = zHat := hψ_right hs_cc zHat
          set F := fderiv ℝ (ψInv s) zHat
          have hF_norm : ‖F‖ ≤ C_F' := (hψInv_jac hs hzHat_int).trans (le_max_left _ _)
          have hF_inv : ∀ η : EuclideanSpace ℝ ι, fderiv ℝ (ψ s) z (F η) = η := fun η ↦ by
            have hid : ψ s ∘ ψInv s = id := funext fun y ↦ hψ_right hs_cc y
            have hcomp :=
              fderiv_comp zHat ((hψ_cd hs).differentiable (by norm_num)).differentiableAt
                ((hψInv_cd hs).differentiable (by norm_num)).differentiableAt
            rw [hid, fderiv_id] at hcomp
            have happ := DFunLike.congr_fun hcomp.symm η
            simpa [F, z, hψz] using happ
          have hell := alePullback_uniformlyElliptic (ψ s) z F C_F' hC_F' hF_norm hF_inv ξ
          have hν_ge : ν_min ≤ ν s z := (hν_bound hs hz_int).1
          set M := alePullbackMatrix (ψ s) z
          change lam * ‖ξ‖ ^ 2 ≤ (ν s z • (M * Mᵀ)).toQuadraticForm' ξ
          rw [toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul]
          have h1 : lam * ‖ξ‖ ^ 2 ≤ ν_min * (M * Mᵀ).toQuadraticForm' ξ := by
            simp only [lam]
            nlinarith [hν_pos]
          have h2 : ν_min * (M * Mᵀ).toQuadraticForm' ξ ≤
              ν s z * (M * Mᵀ).toQuadraticForm' ξ :=
            mul_le_mul_of_nonneg_right hν_ge
              ((by positivity : 0 ≤ C_F'⁻¹ ^ 2 * ‖ξ‖ ^ 2).trans hell)
          exact h1.trans h2
        · rintro ⟨s, zHat⟩ ⟨hs, hzHat⟩
          have hzHat_int : zHat ∈ interior KHat := hball_sub hzHat
          have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
          set z := ψInv s zHat
          have hz_int : z ∈ interior (K s) := hmaps_int hs_cc hzHat_int
          set M := alePullbackMatrix (ψ s) z
          change (ν s z • (M * Mᵀ)).trace ≤ Λ
          rw [Matrix.trace_smul, smul_eq_mul]
          have htr_MM : (M * Mᵀ).trace ≤ Fintype.card ι * C_L' ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
            have hrow : ∀ i : ι, ∑ k : ι, M i k * M i k = ∑ k : ι, M i k ^ 2 := fun i ↦
              Finset.sum_congr rfl fun k _ ↦ (sq (M i k)).symm
            simp_rw [hrow]
            rw [Finset.sum_comm]
            have hcol : ∀ k : ι, ∑ i : ι, M i k ^ 2 ≤ C_L' ^ 2 := fun k ↦ by
              have hnorm_col : ‖fderiv ℝ (ψ s) z (EuclideanSpace.single k 1)‖ ^ 2 =
                  ∑ i : ι, M i k ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [M, alePullbackMatrix_apply]
              rw [← hnorm_col]
              have hle1 : ‖fderiv ℝ (ψ s) z (EuclideanSpace.single k 1)‖ ≤ C_L' := by
                calc
                  ‖fderiv ℝ (ψ s) z (EuclideanSpace.single k 1)‖
                    ≤ ‖fderiv ℝ (ψ s) z‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
                        (fderiv ℝ (ψ s) z).le_opNorm _
                  _ ≤ C_L' * 1 := by
                        gcongr
                        · exact (hψ_jac hs hz_int).1.trans (le_max_left _ _)
                        · simp [PiLp.norm_single]
                  _ = C_L' := mul_one _
              exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
            calc
              ∑ k : ι, ∑ i : ι, M i k ^ 2 ≤ ∑ _k : ι, C_L' ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ hcol k
              _ = Fintype.card ι * C_L' ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
          have hν_le : ν s z ≤ ν_max' := (hν_bound hs hz_int).2.trans (le_max_left _ _)
          have htr_nonneg : 0 ≤ (M * Mᵀ).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
          exact mul_le_mul hν_le htr_MM htr_nonneg hν_max'
        · rintro ⟨s, zHat⟩ ⟨hs, hzHat⟩
          have hzHat_int : zHat ∈ interior KHat := hball_sub hzHat
          have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
          set z := ψInv s zHat
          have hz_int : z ∈ interior (K s) := hmaps_int hs_cc hzHat_int
          change ‖fderiv ℝ (ψ s) z (w s z - u_m s z) - deriv (fun r ↦ ψ r z) s +
            ν s z • Laplacian.laplacian (ψ s) z‖ ≤ β₀
          have h1 : ‖fderiv ℝ (ψ s) z (w s z - u_m s z)‖ ≤ C_L' * (C_w' + C_u') := by
            calc
              ‖fderiv ℝ (ψ s) z (w s z - u_m s z)‖
                ≤ ‖fderiv ℝ (ψ s) z‖ * ‖w s z - u_m s z‖ := (fderiv ℝ (ψ s) z).le_opNorm _
              _ ≤ ‖fderiv ℝ (ψ s) z‖ * (‖w s z‖ + ‖u_m s z‖) :=
                  mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
              _ ≤ C_L' * (C_w' + C_u') := by
                  gcongr
                  · exact (hψ_jac hs hz_int).1.trans (le_max_left _ _)
                  · exact (hvel_bound hs hz_int).2.trans (le_max_left _ _)
                  · exact (hvel_bound hs hz_int).1.trans (le_max_left _ _)
          have h2 : ‖deriv (fun r ↦ ψ r z) s‖ ≤ C_t' :=
            (hψ_jac hs hz_int).2.2.trans (le_max_left _ _)
          have h3 : ‖ν s z • Laplacian.laplacian (ψ s) z‖ ≤ ν_max' * C_Δ' := by
            rw [norm_smul, Real.norm_of_nonneg (hν_pos.le.trans (hν_bound hs hz_int).1)]
            exact mul_le_mul ((hν_bound hs hz_int).2.trans (le_max_left _ _))
              ((hψ_jac hs hz_int).2.1.trans (le_max_left _ _)) (norm_nonneg _) hν_max'
          calc
            ‖fderiv ℝ (ψ s) z (w s z - u_m s z) - deriv (fun r ↦ ψ r z) s +
                ν s z • Laplacian.laplacian (ψ s) z‖
              ≤ ‖fderiv ℝ (ψ s) z (w s z - u_m s z) - deriv (fun r ↦ ψ r z) s‖ +
                  ‖ν s z • Laplacian.laplacian (ψ s) z‖ := norm_add_le _ _
            _ ≤ (‖fderiv ℝ (ψ s) z (w s z - u_m s z)‖ + ‖deriv (fun r ↦ ψ r z) s‖) +
                  ‖ν s z • Laplacian.laplacian (ψ s) z‖ := add_le_add (norm_sub_le _ _) le_rfl
            _ ≤ (C_L' * (C_w' + C_u') + C_t') + ν_max' * C_Δ' :=
                add_le_add (add_le_add h1 h2) h3
            _ = β₀ := rfl
        · intro s hs
          have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
          obtain ⟨L_Φ, hL_Φ, hL_Φ_n⟩ := hneum_t hs
          set x₀ := ψInv s xHat₀
          have hψx₀ : ψ s x₀ = xHat₀ := hψ_right hs_cc xHat₀
          have hinv_eq : ψInv s (ψ s x₀) = x₀ := hψ_left hs_cc x₀
          set L := fderiv ℝ (ψ s) x₀
          set L_inv := fderiv ℝ (ψInv s) xHat₀
          have hLinv : L_inv.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
            have hid : ψInv s ∘ ψ s = id := funext fun y ↦ hψ_left hs_cc y
            have hcomp := fderiv_comp x₀
              ((hψInv_cd hs).differentiable (by norm_num)).differentiableAt
              ((hψ_cd hs).differentiable (by norm_num)).differentiableAt
            rw [hid, fderiv_id] at hcomp
            simpa [L, L_inv, hψx₀] using hcomp.symm
          have hψ_at : HasFDerivAt (ψ s) L x₀ :=
            ((hψ_cd hs).differentiable (by norm_num)).differentiableAt.hasFDerivAt
          have hψInv_at : HasFDerivAt (ψInv s) L_inv (ψ s x₀) := by
            rw [hψx₀]
            exact ((hψInv_cd hs).differentiable (by norm_num)).differentiableAt.hasFDerivAt
          have hwithin_ob := alePullback_nanson_obliqueness_within (ψ s) (ψInv s) (Φ s)
            hRHat (hψx₀ ▸ hxHat₀_sph) hinv_eq hψ_at hψInv_at hLinv (hmaps_K hs_cc) hL_Φ
          rw [hψx₀] at hwithin_ob
          obtain ⟨hwithin, hval, _, hβ_pos⟩ := hwithin_ob
          set n := L.adjoint (xHat₀ - yHat)
          set ν_n := ‖n‖⁻¹ • n
          set βHat := L ν_n
          refine ⟨βHat, L_Φ.comp L_inv, 0, hβ_pos, hwithin, hasFDerivWithinAt_const _ _ _, ?_⟩
          have hzero_val : (L_Φ.comp L_inv) βHat = 0 := by
            rw [hval]
            exact hL_Φ_n
          simp [hzero_val])
      (fun xHat hxHat ↦ by
        simp only [ΦHat, Pi.zero_apply]
        exact hinit (hmaps_K h0_mem hxHat))
      (fun t ht xHat hxHat ↦ by
        simp only [ΦHat, Pi.zero_apply]
        exact hdir ht (hmaps_D ht hxHat))
    intro t ht x hx
    have hxHat : ψ t x ∈ KHat := by
      rw [← hψ_K ht]
      exact mem_image_of_mem (ψ t) hx
    have h0 := huniq (Set.mk_mem_prod ht hxHat)
    simpa [ΦHat, hψ_left ht x] using h0
  · intro t ht x hx
    have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    subst ht0
    exact hinit hx

end ALEUniqueness


end ParabolicPDE

end
