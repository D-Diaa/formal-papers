/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Whole-Space Poisson Fourier-Gradient Identities and Leray–Helmholtz Darcy Theory

On `Euc d := EuclideanSpace ℝ (Fin d)` equipped with Lebesgue measure (`volume`), this module
develops whole-space Fourier–Sobolev tools for the Poisson equation `-Δ Ψ = g` and the `L²`
Leray–Helmholtz projection `lerayProjL2 d`:

1. **Poisson equation identities**: `𝓕 (∂_j Ψ)(ξ) = (i ξ_j / (2π ‖ξ‖²)) 𝓕 g(ξ)` a.e.,
   `g ∈ \dot{H}^{-1}` with `‖g‖_{\dot{H}^{-1}}² = ∑_j ‖∂_j Ψ‖_{L²}² = ∫ ‖fderiv ℝ Ψ‖²`, the 3D
   `L¹`–`L²` bound `‖fderiv ℝ Ψ‖_{L²} ≤ C ‖g‖_{L¹}^{2/3} ‖g‖_{L²}^{1/3}`, and higher-order
   `\dot{H}^s` / `\dot{H}^k` energy identities `∑_j ‖∂_j Ψ‖_{\dot{H}^s}² = ‖g‖_{\dot{H}^{s-1}}²`.
2. **Leray–Helmholtz Darcy theory**: `lerayProjL2 d` annihilates `C²` gradients and fixes `C¹`
   divergence-free fields in `L²`, giving Darcy identification `u = ℙ F`, `L²` orthogonality
   `∫ ⟪u, ∇p⟫ = 0`, componentwise `\dot{H}^s` non-expansiveness, and derivative commutation with
   Mihlin–Hörmander `Lᵖ` (`1 < p < ∞`) bounds.
3. **Non-vacuity witnesses**: 3D Gaussian Poisson pair and `d ≥ 2` non-degenerate Darcy triple.

## Main declarations

* `TauCeti.PDE.eucToCVecCLM`, `TauCeti.PDE.eucToCVecCLM_def`, `TauCeti.PDE.eucToCVecCLM_apply`,
  `TauCeti.PDE.norm_eucToCVecCLM`, `TauCeti.PDE.inner_eucToCVecCLM`,
  `TauCeti.PDE.eLpNorm_compLp_eucToCVecCLM`, `TauCeti.PDE.inner_compLp_eucToCVecCLM`,
  `TauCeti.PDE.memLp_fderiv_single_of_memLp_fderiv`, `TauCeti.PDE.memLp_gradient_of_memLp_fderiv`:
  real-to-complex isometric embedding `Euc d →L[ℝ] CVec d` and `L²` derivative helpers.
* `TauCeti.PDE.fourier_partial_poisson_ae`, `TauCeti.PDE.memHomSobolev_neg_one_of_poisson`,
  `TauCeti.PDE.homSobolevNorm_neg_one_sq_of_poisson`,
  `TauCeti.PDE.homSobolevNorm_neg_one_sq_eq_integral_fderiv_of_poisson`,
  `TauCeti.PDE.homSobolevNorm_neg_one_sq_eq_eLpNorm_fderiv_sq_of_poisson`,
  `TauCeti.PDE.exists_eLpNorm_fderiv_le_L1_L2_of_poisson`,
  `TauCeti.PDE.memHomSobolev_partial_of_poisson_real`,
  `TauCeti.PDE.sum_homSobolevNorm_partial_sq_of_poisson_real`,
  `TauCeti.PDE.memHomSobolev_partial_of_poisson`,
  `TauCeti.PDE.sum_homSobolevNorm_partial_sq_of_poisson`: whole-space Poisson identities.
* `TauCeti.PDE.lerayProjL2_apply_grad_eq_zero`, `TauCeti.PDE.lerayProjL2_eq_self_of_div_zero`,
  `TauCeti.PDE.integral_inner_grad_eq_zero_of_div_zero`, `TauCeti.PDE.lerayProjL2_eq_of_darcy`,
  `TauCeti.PDE.integral_norm_sq_eq_integral_inner_of_darcy`,
  `TauCeti.PDE.lerayProjL2_homSobolev_mem`, `TauCeti.PDE.lerayProjL2_homSobolev_le`,
  `TauCeti.PDE.lerayProjL2_lineDeriv_comm`, `TauCeti.PDE.lerayProjL2_partial_comm`,
  `TauCeti.PDE.exists_eLpNorm_partial_le_of_lerayProjL2`: Leray–Helmholtz Darcy theory.
* `TauCeti.PDE.exists_poisson_gaussian_witness_vec3`,
  `TauCeti.PDE.exists_darcy_leray_witness`: non-vacuity witnesses.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Real
open TemperedDistribution TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian LineDeriv NNReal SchwartzMap

namespace TauCeti.PDE

/-! ### 1. Real-to-Complex Euclidean Embedding and Basic Helpers -/

section Helpers

/-- Canonical real-linear isometric embedding `Euc d →L[ℝ] CVec d` sending each real coordinate
`v j` to `(v j : ℂ)`. -/
def eucToCVecCLM (d : ℕ) : Euc d →L[ℝ] CVec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin d ↦ (v j : ℂ))
      map_add' := fun v w ↦ by ext j; simp
      map_smul' := fun r v ↦ by ext j; simp [Complex.real_smul] }

/-- Definitional unfolding of `TauCeti.PDE.eucToCVecCLM`. -/
theorem eucToCVecCLM_def (d : ℕ) :
    eucToCVecCLM d =
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin d ↦ (v j : ℂ))
          map_add' := fun v w ↦ by ext j; simp
          map_smul' := fun r v ↦ by ext j; simp [Complex.real_smul] } := by
  unfold eucToCVecCLM
  rfl

/-- Coordinate evaluation of `eucToCVecCLM`. -/
@[simp, grind =]
theorem eucToCVecCLM_apply (d : ℕ) (v : Euc d) (j : Fin d) :
    eucToCVecCLM d v j = (v j : ℂ) := by
  rw [eucToCVecCLM_def]
  rfl

/-- `eucToCVecCLM d` preserves the Euclidean norm. -/
@[simp]
theorem norm_eucToCVecCLM (d : ℕ) (v : Euc d) : ‖eucToCVecCLM d v‖ = ‖v‖ := by
  have hsq : ‖eucToCVecCLM d v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucToCVecCLM_apply, Complex.norm_real]
  nlinarith [norm_nonneg (eucToCVecCLM d v), norm_nonneg v]

/-- `eucToCVecCLM d` preserves the Euclidean inner product (embedded into `ℂ`). -/
@[simp]
theorem inner_eucToCVecCLM (d : ℕ) (v w : Euc d) :
    ⟪eucToCVecCLM d v, eucToCVecCLM d w⟫_ℂ = (⟪v, w⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, eucToCVecCLM_apply, eucToCVecCLM_apply,
    Complex.conj_ofReal, Complex.ofReal_mul, starRingEnd_apply, star_trivial]

/-- Composing an `L²(Euc d; Euc d)` function with `eucToCVecCLM d` preserves every `eLpNorm`. -/
theorem eLpNorm_compLp_eucToCVecCLM {d : ℕ} (u : Lp (Euc d) 2 (volume : Measure (Euc d)))
    (p : ℝ≥0∞) :
    eLpNorm ((eucToCVecCLM d).compLp u) p (volume : Measure (Euc d)) =
      eLpNorm u p (volume : Measure (Euc d)) := by
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (((eucToCVecCLM d).coeFn_compLp u).mono fun x hx ↦ ?_)
  rw [hx, norm_eucToCVecCLM]

/-- The complex `L²` inner product of `(eucToCVecCLM d).compLp u` and `(eucToCVecCLM d).compLp v`
equals the complexified real `L²` integral `∫ x, ⟪u x, v x⟫_ℝ`. -/
theorem inner_compLp_eucToCVecCLM {d : ℕ} (u v : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    ⟪(eucToCVecCLM d).compLp u, (eucToCVecCLM d).compLp v⟫_ℂ =
      ((∫ x : Euc d, ⟪u x, v x⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(eucToCVecCLM d).coeFn_compLp u, (eucToCVecCLM d).coeFn_compLp v] with x hu hv
  rw [hu, hv, inner_eucToCVecCLM]

/-- Coordinate partial derivatives of a scalar function with `fderiv ℝ Ψ ∈ L²` lie in `L²`. -/
theorem memLp_fderiv_single_of_memLp_fderiv {d : ℕ} {Ψ : Euc d → ℝ}
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d))) (j : Fin d) :
    MemLp (fun x : Euc d ↦ fderiv ℝ Ψ x (EuclideanSpace.single j (1 : ℝ))) 2
      (volume : Measure (Euc d)) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' hgradΨ

/-- The gradient `∇ p` of a scalar function with `fderiv ℝ p ∈ L²` lies in `L²(Euc d; Euc d)`. -/
theorem memLp_gradient_of_memLp_fderiv {d : ℕ} {p : Euc d → ℝ}
    (hgradp : MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d))) :
    MemLp (∇ p) 2 (volume : Measure (Euc d)) := by
  have hfun : (∇ p) = fun x : Euc d ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ p x) :=
    rfl
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.toLinearIsometry.toContinuousLinearMap.comp_memLp'
    hgradp

private lemma ae_ne_zero_euc {d : ℕ} (hd : 0 < d) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), ξ ≠ 0 := by
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  exact compl_mem_ae_iff.2 (measure_singleton (0 : Euc d))

private lemma dual_symm_coord {d : ℕ} (L : Euc d →L[ℝ] ℝ) (j : Fin d) :
    ((InnerProductSpace.toDual ℝ (Euc d)).symm L) j = L (EuclideanSpace.single j (1 : ℝ)) := by
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Euc d),
    EuclideanSpace.inner_single_right]
  simp

private lemma norm_fderiv_sq_eq_sum_single {d : ℕ} (L : Euc d →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ j : Fin d, (L (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
  have hnorm : ‖L‖ = ‖(InnerProductSpace.toDual ℝ (Euc d)).symm L‖ :=
    ((InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map L).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dual_symm_coord, Real.norm_eq_abs, sq_abs]

private lemma ae_eq_of_integral_schwartz_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f g : Euc d → F}
    (hf : LocallyIntegrable f (volume : Measure (Euc d)))
    (hg : LocallyIntegrable g (volume : Measure (Euc d)))
    (h : ∀ φ : 𝓢(Euc d, ℂ), ∫ ξ : Euc d, φ ξ • f ξ = ∫ ξ : Euc d, φ ξ • g ξ) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun ψ hψ hψc ↦ ?_
  have hψ₁ : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hψ₂ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
  simpa only [HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
    Complex.ofRealCLM_apply, Complex.coe_smul] using h (hψ₁.toSchwartzMap hψ₂)

private lemma fourier_postcompCLM_apply_local {d : ℕ} {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) (φ : 𝓢(Euc d, F)) (ξ : Euc d) :
    𝓕 (SchwartzMap.postcompCLM L φ) ξ = L (𝓕 φ ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · exact φ.integrable.norm.mono' (((Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).smul φ.continuous).aestronglyMeasurable)
      (.of_forall fun v ↦ by simp [Circle.norm_smul])

private lemma proj_compLp_fourier {d : ℕ} (j : Fin d)
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    (EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp (𝓕 u) =
      𝓕 ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp u) := by
  set L : CVec d →L[ℂ] ℂ := EuclideanSpace.proj j
  change L.compLpL 2 volume (Lp.fourierTransformₗᵢ (Euc d) (CVec d) u) =
    Lp.fourierTransformₗᵢ (Euc d) ℂ (L.compLpL 2 volume u)
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d)
      (p := 2) (μ := volume) ENNReal.ofNat_ne_top) u
    (isClosed_eq ((L.compLpL 2 volume).continuous.comp
        (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).continuous)
      ((Lp.fourierTransformₗᵢ (Euc d) ℂ).continuous.comp (L.compLpL 2 volume).continuous))
    fun φ ↦ ?_
  have hcomp (ψ : 𝓢(Euc d, CVec d)) :
      L.compLpL 2 (volume : Measure (Euc d)) (ψ.toLp 2 volume) =
        (SchwartzMap.postcompCLM L ψ).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume,
      (SchwartzMap.postcompCLM L ψ).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  change L.compLpL 2 volume (𝓕 (φ.toLp 2 volume)) = 𝓕 (L.compLpL 2 volume (φ.toLp 2 volume))
  rw [SchwartzMap.toLp_fourier_eq, hcomp, hcomp, SchwartzMap.toLp_fourier_eq]
  congr 1; ext ξ
  exact (fourier_postcompCLM_apply_local L φ ξ).symm

private lemma fourier_proj_compLp_ae {d : ℕ} (j : Fin d)
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      (𝓕 ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp u) : Lp ℂ 2 volume) ξ =
        (𝓕 u : Lp (CVec d) 2 volume) ξ j := by
  filter_upwards [(EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).coeFn_compLp (𝓕 u)] with ξ hξ
  rw [← proj_compLp_fourier j u, hξ]; rfl

private lemma lineDerivOp_toTemperedDistribution_ofReal_apply_real {d : ℕ}
    {f : Euc d → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf : MemLp f 2 (volume : Measure (Euc d)))
    (v : Euc d) (φ : 𝓢(Euc d, ℝ)) (hφc : HasCompactSupport φ) :
    ∂_{v} (Complex.ofRealCLM.compLp (hf.toLp f) : 𝓢'(Euc d, ℂ))
        (φ.postcompCLM Complex.ofRealCLM) =
      ((∫ x : Euc d, φ x * fderiv ℝ f x v : ℝ) : ℂ) := by
  have hloc_f : LocallyIntegrableOn f (⊤ : Opens (Euc d)) volume :=
    hf_cd.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc_df :
      LocallyIntegrableOn (fun x : Euc d ↦ fderiv ℝ f x v) (⊤ : Opens (Euc d)) volume :=
    ((hf_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).locallyIntegrable.locallyIntegrableOn _
  have hweak : TauCeti.HasWeakLineDerivOn (volume : Measure (Euc d)) ⊤ f
      (fun x : Euc d ↦ fderiv ℝ f x v) v :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc_f hloc_df fun x _ ↦
      (hf_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have hibp := (TauCeti.hasWeakLineDerivOn_iff hloc_f hloc_df).1 hweak
    φ (φ.smooth (⊤ : ℕ∞)) hφc (by simp)
  have hderiv : ∀ x : Euc d,
      ∂_{v} (φ.postcompCLM Complex.ofRealCLM) x = ((lineDeriv ℝ (φ : Euc d → ℝ) x v : ℝ) : ℂ) := by
    intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd : HasFDerivAt (fun y : Euc d ↦ (φ.postcompCLM Complex.ofRealCLM) y)
        (Complex.ofRealCLM.comp (fderiv ℝ (φ : Euc d → ℝ) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((φ.smooth 1).differentiable one_ne_zero x).hasFDerivAt
    have hld : lineDeriv ℝ (φ : Euc d → ℝ) x v = fderiv ℝ (φ : Euc d → ℝ) x v :=
      (((φ.smooth 1).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v).lineDeriv
    rw [hd.fderiv, comp_apply, hld, Complex.ofRealCLM_apply]
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply]
  have hint_eq : ∫ x : Euc d, (-∂_{v} (φ.postcompCLM Complex.ofRealCLM)) x •
      (Complex.ofRealCLM.compLp (hf.toLp f)) x =
      -((∫ x : Euc d, lineDeriv ℝ (φ : Euc d → ℝ) x v * f x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← integral_neg, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf.toLp f), hf.coeFn_toLp] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2, neg_apply, hderiv x, smul_eq_mul, neg_mul,
      Complex.ofReal_neg, Complex.ofReal_mul]
  rw [hint_eq]
  simp only [smul_eq_mul] at hibp
  rw [hibp, Complex.ofReal_neg, neg_neg]

private lemma sum_sq_eq_norm_sq_complex {d : ℕ} (ξ : Euc d) :
    ∑ k : Fin d, (ξ k : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [Complex.ofReal_pow]

private lemma fourier_div_ofReal_ae {d : ℕ} (f : Fin d → Euc d → ℝ)
    (hf_cd : ∀ k, ContDiff ℝ 1 (f k))
    (hf : ∀ k, MemLp (f k) 2 (volume : Measure (Euc d)))
    {g : Euc d → ℝ} (hg : MemLp g 2 (volume : Measure (Euc d)))
    (hdiv : ∀ x : Euc d, ∑ k : Fin d, fderiv ℝ (f k) x (EuclideanSpace.single k (1 : ℝ)) = g x) :
    (fun ξ : Euc d ↦ ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
      (𝓕 (Complex.ofRealCLM.compLp ((hf k).toLp (f k))) : Lp ℂ 2 volume) ξ) =ᵐ[volume]
    (𝓕 (Complex.ofRealCLM.compLp (hg.toLp g)) : Lp ℂ 2 volume) := by
  let e : Fin d → Euc d := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let U : Fin d → Lp ℂ 2 (volume : Measure (Euc d)) := fun k ↦
    Complex.ofRealCLM.compLp ((hf k).toLp (f k))
  set G : Lp ℂ 2 (volume : Measure (Euc d)) := Complex.ofRealCLM.compLp (hg.toLp g)
  have hdist : ∑ k : Fin d, ∂_{e k} (U k : 𝓢'(Euc d, ℂ)) = (G : 𝓢'(Euc d, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
    rw [sum_apply, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    have hterm (k : Fin d) : ∂_{e k} (U k : 𝓢'(Euc d, ℂ)) (φ.postcompCLM Complex.ofRealCLM) =
        ((∫ x : Euc d, φ x * fderiv ℝ (f k) x (e k) : ℝ) : ℂ) :=
      lineDerivOp_toTemperedDistribution_ofReal_apply_real (hf_cd k) (hf k) (e k) φ hφc
    simp_rw [hterm, ← Complex.ofReal_sum]
    have hint (k : Fin d) : Integrable (fun x : Euc d ↦ φ x * fderiv ℝ (f k) x (e k)) volume :=
      (φ.continuous.mul (((hf_cd k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint k]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [← Finset.mul_sum, hdiv x, hx]
  have hFdiv := congrArg 𝓕 hdist
  rw [FourierTransform.fourier_sum, Lp.fourier_toTemperedDistribution_eq] at hFdiv
  simp_rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
    at hFdiv
  have htemp (k : Fin d) : (fun ξ : Euc d ↦ (⟪ξ, e k⟫_ℝ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip (e k)).hasTemperateGrowth
  have hloc : LocallyIntegrable
      (fun ξ : Euc d ↦ ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (U k) : Lp ℂ 2 volume) ξ) volume :=
    locallyIntegrable_finsetSum Finset.univ fun k _ ↦
      ((Lp.memLp (𝓕 (U k))).locallyIntegrable one_le_two).continuous_mul (by fun_prop)
  refine ae_eq_of_integral_schwartz_eq hloc ((Lp.memLp (𝓕 G)).locallyIntegrable one_le_two)
    fun φ ↦ ?_
  have hterm_int (k : Fin d) : Integrable
      (fun ξ : Euc d ↦ φ ξ * ((2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (U k) : Lp ℂ 2 volume) ξ)) volume := by
    have htemp' : (fun ξ : Euc d ↦ 2 * Real.pi * Complex.I * (ξ k : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul
        (Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj k).hasTemperateGrowth)
    have hφ_mem :
        MemLp (fun ξ : Euc d ↦ φ ξ * (2 * Real.pi * Complex.I * (ξ k : ℂ))) 2 volume := by
      refine ((SchwartzMap.smulLeftCLM ℂ
        (fun ξ : Euc d ↦ 2 * Real.pi * Complex.I * (ξ k : ℂ)) φ).memLp 2 volume).ae_eq
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp', smul_eq_mul, mul_comm]
    exact (hφ_mem.integrable_mul (Lp.memLp (𝓕 (U k)))).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only [Pi.mul_apply]; ring)
  have heval := congrArg (fun T : 𝓢'(Euc d, ℂ) ↦ T φ) hFdiv
  rw [sum_apply, Lp.toTemperedDistribution_apply] at heval
  simp_rw [smul_eq_mul] at heval ⊢
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k, ← heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply (htemp k), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hinner : ⟪ξ, e k⟫_ℝ = ξ k := by simp [e, EuclideanSpace.inner_single_right]
  dsimp only; rw [hinner, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma fourier_lineDeriv_compLp_ae {d : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (L : V →L[ℝ] W) {f : Euc d → V} (hf_cd : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (volume : Measure (Euc d))) (v : Euc d)
    (hdf : MemLp (fun x : Euc d ↦ fderiv ℝ f x v) 2 (volume : Measure (Euc d))) :
    (𝓕 (L.compLp (hdf.toLp (fun x ↦ fderiv ℝ f x v))) : Lp W 2 (volume : Measure (Euc d)))
      =ᵐ[volume] fun ξ : Euc d ↦ (2 * Real.pi * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) •
        (𝓕 (L.compLp (hf.toLp f)) : Lp W 2 (volume : Measure (Euc d))) ξ := by
  have hweak_V : TauCeti.HasWeakLineDerivOn (volume : Measure (Euc d)) ⊤
      (fun x ↦ L (f x)) (fun x ↦ L (fderiv ℝ f x v)) v := by
    have hcd : ContDiff ℝ 1 (fun y : Euc d ↦ L (f y)) := L.contDiff.comp hf_cd
    have h1 : TauCeti.HasWeakLineDerivOn (volume : Measure (Euc d)) ⊤
        (fun x ↦ L (f x)) (fun x ↦ fderiv ℝ (fun y ↦ L (f y)) x v) v :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hcd.continuous.locallyIntegrable.locallyIntegrableOn _)
        (((hcd.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ (hcd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
    refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    have hd : HasFDerivAt (fun y : Euc d ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
      L.hasFDerivAt.comp x (hf_cd.differentiable one_ne_zero x).hasFDerivAt
    dsimp only; rw [hd.fderiv, comp_apply]
  have hu_ae : (L.compLp (hf.toLp f) : Euc d → W) =ᵐ[volume.restrict (⊤ : Opens (Euc d))]
      fun x ↦ L (f x) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [L.coeFn_compLp (hf.toLp f), hf.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hdu_ae : (L.compLp (hdf.toLp (fun x ↦ fderiv ℝ f x v)) : Euc d → W) =ᵐ[
      volume.restrict (⊤ : Opens (Euc d))] fun x ↦ L (fderiv ℝ f x v) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [L.coeFn_compLp (hdf.toLp _), hdf.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hdist : ∂_{v} (L.compLp (hf.toLp f) : 𝓢'(Euc d, W)) =
      (L.compLp (hdf.toLp (fun x ↦ fderiv ℝ f x v)) : 𝓢'(Euc d, W)) :=
    ((hweak_V.congr_ae hu_ae.symm).congr_ae_deriv hdu_ae.symm).lineDerivOp_toTemperedDistribution_eq
  have hFdist :
      ((𝓕 (L.compLp (hdf.toLp (fun x ↦ fderiv ℝ f x v))) : Lp W 2 volume) : 𝓢'(Euc d, W)) =
      (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM W (fun ξ : Euc d ↦ (⟪ξ, v⟫_ℝ : ℂ))
          ((𝓕 (L.compLp (hf.toLp f)) : Lp W 2 volume) : 𝓢'(Euc d, W)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq, ← hdist,
      TemperedDistribution.fourier_lineDerivOp_eq]
  have htemp : (fun ξ : Euc d ↦ (⟪ξ, v⟫_ℝ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip v).hasTemperateGrowth
  have hloc : LocallyIntegrable
      (fun ξ : Euc d ↦ (2 * Real.pi * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) •
        (𝓕 (L.compLp (hf.toLp f)) : Lp W 2 volume) ξ) volume :=
    ((Lp.memLp (𝓕 (L.compLp (hf.toLp f)))).locallyIntegrable one_le_two).continuous_smul
      (by fun_prop)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ ?_
  have heval := congrArg (fun T : 𝓢'(Euc d, W) ↦ T φ) hFdist
  rw [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply htemp] at heval
  rw [heval, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

end Helpers

/-! ### 2. Whole-Space Poisson Equation Fourier-Gradient and Sobolev Identities -/

section Poisson

private lemma poisson_source_eq_zero_of_dim_zero {Ψ g : Euc 0 → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hg : MemLp g 2 (volume : Measure (Euc 0))) (hEq : ∀ x, -Δ Ψ x = g x) :
    Complex.ofRealCLM.compLp (hg.toLp g) = 0 := by
  have hg0 : g = 0 := funext fun x ↦ by
    rw [← hEq x, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 0) ℝ)
      ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    simp
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Euc 0))] with x h1 h2 h3
  rw [h1, h2, h3, hg0]; simp

private lemma fourier_curl_free_grad_ae {d : ℕ} {Ψ : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d))) (j k : Fin d) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      (ξ j : ℂ) * (𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ k).toLp _)) : Lp ℂ 2 volume) ξ =
      (ξ k : ℂ) * (𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ := by
  let e : Fin d → Euc d := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  let df : Fin d → Euc d → ℝ := fun m x ↦ fderiv ℝ Ψ x (e m)
  have hdf_cd (m : Fin d) : ContDiff ℝ 1 (df m) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let D : Fin d → Lp ℂ 2 (volume : Measure (Euc d)) := fun m ↦
    Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ m).toLp (df m))
  have hdist : ∂_{e j} (D k : 𝓢'(Euc d, ℂ)) = ∂_{e k} (D j : 𝓢'(Euc d, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφc ↦ ?_
    rw [lineDerivOp_toTemperedDistribution_ofReal_apply_real (hdf_cd k) _ (e j) φ hφc,
      lineDerivOp_toTemperedDistribution_ofReal_apply_real (hdf_cd j) _ (e k) φ hφc]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
      (hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have h1 : fderiv ℝ (df k) x (e j) = fderiv ℝ (fderiv ℝ Ψ) x (e j) (e k) := by
      rw [fderiv_clm_apply hd1 (differentiableAt_const _)]; simp
    have h2 : fderiv ℝ (df j) x (e k) = fderiv ℝ (fderiv ℝ Ψ) x (e k) (e j) := by
      rw [fderiv_clm_apply hd1 (differentiableAt_const _)]; simp
    dsimp only; rw [h1, h2, ((hΨ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (e j) (e k)]
  have hFdist := congrArg 𝓕 hdist
  rw [TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at hFdist
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsmul : TemperedDistribution.smulLeftCLM ℂ (fun ξ : Euc d ↦ (⟪ξ, e j⟫_ℝ : ℂ))
        ((𝓕 (D k) : Lp ℂ 2 volume) : 𝓢'(Euc d, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : Euc d ↦ (⟪ξ, e k⟫_ℝ : ℂ))
        ((𝓕 (D j) : Lp ℂ 2 volume) : 𝓢'(Euc d, ℂ)) := by
    have := congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·) hFdist
    simpa [inv_smul_smul₀ h2piI] using this
  have htemp (m : Fin d) : (fun ξ : Euc d ↦ (⟪ξ, e m⟫_ℝ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip (e m)).hasTemperateGrowth
  have hloc (a b : Fin d) : LocallyIntegrable
      (fun ξ : Euc d ↦ (ξ a : ℂ) * (𝓕 (D b) : Lp ℂ 2 volume) ξ) volume :=
    ((Lp.memLp (𝓕 (D b))).locallyIntegrable one_le_two).continuous_mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj a).continuous)
  refine ae_eq_of_integral_schwartz_eq (hloc j k) (hloc k j) fun φ ↦ ?_
  have heval := congrArg (fun T : 𝓢'(Euc d, ℂ) ↦ T φ) hsmul
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply (htemp j),
    Lp.smulLeftCLM_toTemperedDistribution_apply (htemp k)] at heval
  have hinner (m : Fin d) (ξ : Euc d) : ⟪ξ, e m⟫_ℝ = ξ m := by
    simp [e, EuclideanSpace.inner_single_right]
  simpa only [hinner, smul_eq_mul] using heval

/-- **Fourier-gradient identity for the whole-space Poisson equation `-Δ Ψ = g`.**
For a `C²` function `Ψ : Euc d → ℝ` with `fderiv ℝ Ψ ∈ L²` and `g ∈ L²` satisfying `-Δ Ψ = g`,
each coordinate partial `∂_j Ψ` satisfies
`𝓕 (∂_j Ψ)(ξ) = (i ξ_j / (2π ‖ξ‖²)) 𝓕 g(ξ)` almost everywhere. -/
theorem fourier_partial_poisson_ae {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) (j : Fin d) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      (𝓕 (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) :
          Lp ℂ 2 volume) ξ =
        (Complex.I * (ξ j : ℂ) / (2 * Real.pi * (‖ξ‖ : ℂ) ^ 2)) *
          (𝓕 (Complex.ofRealCLM.compLp (hg.toLp g)) : Lp ℂ 2 volume) ξ := by
  have hd : 0 < d := Fin.pos j
  let e : Fin d → Euc d := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  let df : Fin d → Euc d → ℝ := fun m x ↦ fderiv ℝ Ψ x (e m)
  have hdf_cd (m : Fin d) : ContDiff ℝ 1 (df m) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let D : Fin d → Lp ℂ 2 (volume : Measure (Euc d)) := fun m ↦
    Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ m).toLp (df m))
  set G : Lp ℂ 2 (volume : Measure (Euc d)) := Complex.ofRealCLM.compLp (hg.toLp g)
  have hneg_g : MemLp (fun x ↦ -g x) 2 (volume : Measure (Euc d)) := hg.neg
  have hdiv_pt (x : Euc d) : ∑ k : Fin d, fderiv ℝ (df k) x (e k) = -g x := by
    have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
      (hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin d) ℝ) hd1
    have hbasis (k : Fin d) : EuclideanSpace.basisFun (Fin d) ℝ k = e k := by
      simp [e, EuclideanSpace.basisFun_apply]
    simp_rw [hbasis] at hlap
    rw [← hlap, ← hEq x, neg_neg]
  have hneg_G : Complex.ofRealCLM.compLp (hneg_g.toLp (fun x ↦ -g x)) = -G := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hneg_g.toLp _), hneg_g.coeFn_toLp,
      Lp.coeFn_neg G, Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.neg_apply, h4, h5]; simp
  have hFdiv_ae :
      (fun ξ : Euc d ↦ ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (D k) : Lp ℂ 2 volume) ξ) =ᵐ[volume]
      fun ξ : Euc d ↦ -((𝓕 G : Lp ℂ 2 volume) ξ) := by
    have h := fourier_div_ofReal_ae df hdf_cd (memLp_fderiv_single_of_memLp_fderiv hgradΨ)
      hneg_g hdiv_pt
    rw [hneg_G, FourierTransform.fourier_neg] at h
    filter_upwards [h, Lp.coeFn_neg (𝓕 G)] with ξ h1 h2
    rw [h1, h2, Pi.neg_apply]
  filter_upwards [ae_ne_zero_euc hd, hFdiv_ae,
    ae_all_iff.2 fun k ↦ fourier_curl_free_grad_ae hΨ hgradΨ j k] with ξ hξ hdiv hcurl
  have hnorm_ne : ((‖ξ‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hmul_div : (ξ j : ℂ) * ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (D k) : Lp ℂ 2 volume) ξ =
      (ξ j : ℂ) * -((𝓕 G : Lp ℂ 2 volume) ξ) := congrArg ((ξ j : ℂ) * ·) hdiv
  have hlhs_simp : (ξ j : ℂ) * ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (D k) : Lp ℂ 2 volume) ξ =
      (2 * Real.pi * Complex.I * (‖ξ‖ : ℂ) ^ 2) * (𝓕 (D j) : Lp ℂ 2 volume) ξ := by
    rw [Finset.mul_sum]
    have hstep (k : Fin d) : (ξ j : ℂ) * ((2 * Real.pi * Complex.I * (ξ k : ℂ)) *
          (𝓕 (D k) : Lp ℂ 2 volume) ξ) =
        (2 * Real.pi * Complex.I * (ξ k : ℂ) ^ 2) * (𝓕 (D j) : Lp ℂ 2 volume) ξ := by
      calc (ξ j : ℂ) * ((2 * Real.pi * Complex.I * (ξ k : ℂ)) * (𝓕 (D k) : Lp ℂ 2 volume) ξ)
          = (2 * Real.pi * Complex.I * (ξ k : ℂ)) * ((ξ j : ℂ) * (𝓕 (D k) : Lp ℂ 2 volume) ξ) := by
              ring
        _ = (2 * Real.pi * Complex.I * (ξ k : ℂ)) * ((ξ k : ℂ) * (𝓕 (D j) : Lp ℂ 2 volume) ξ) := by
              rw [hcurl k]
        _ = (2 * Real.pi * Complex.I * (ξ k : ℂ) ^ 2) * (𝓕 (D j) : Lp ℂ 2 volume) ξ := by ring
    simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, sum_sq_eq_norm_sq_complex]
  rw [hlhs_simp] at hmul_div
  have hden : (2 * Real.pi * (‖ξ‖ : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hnorm_ne
  have hcoeff_ne : (2 * Real.pi * Complex.I * (‖ξ‖ : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) hnorm_ne
  apply mul_left_cancel₀ hcoeff_ne
  rw [hmul_div]
  have hcancel : (2 * Real.pi * Complex.I * (‖ξ‖ : ℂ) ^ 2) *
      (Complex.I * (ξ j : ℂ) / (2 * Real.pi * (‖ξ‖ : ℂ) ^ 2)) = -(ξ j : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I * (‖ξ‖ : ℂ) ^ 2) *
        (Complex.I * (ξ j : ℂ) / (2 * Real.pi * (‖ξ‖ : ℂ) ^ 2)) =
        (Complex.I * Complex.I * (ξ j : ℂ)) *
          ((2 * Real.pi * (‖ξ‖ : ℂ) ^ 2) / (2 * Real.pi * (‖ξ‖ : ℂ) ^ 2)) := by ring
    rw [h1, div_self hden, Complex.I_mul_I]; ring
  rw [← mul_assoc, hcancel]; ring

private lemma sum_norm_fourier_partial_sq_poisson_ae {d : ℕ} {Ψ g : Euc d → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      ∑ j : Fin d, ‖(𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2 =
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp (hg.toLp g)) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    rw [poisson_source_eq_zero_of_dim_zero hΨ hg hEq, FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Euc 0))] with ξ _; simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  filter_upwards [ae_ne_zero_euc hd_pos,
    ae_all_iff.2 fun j ↦ fourier_partial_poisson_ae hΨ hgradΨ hg hEq j] with ξ hξ hF
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hsum_sq : ∑ j : Fin d, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hterm (j : Fin d) :
      ‖(𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2 =
        ((ξ j) ^ 2 / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 4)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp (hg.toLp g)) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    rw [hF j, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hnorm_pos.le,
      mul_pow, div_pow, sq_abs]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, hsum_sq]
  congr 1
  have hpow : (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) = ((2 * Real.pi * ‖ξ‖) ^ 2)⁻¹ := by
    rw [show (2 : ℝ) * (-1 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_two]
  rw [hpow]
  field_simp [hnorm_pos.ne', Real.pi_ne_zero]
  ring

/-- **Negative-order homogeneous Sobolev membership for the Poisson source.**
If `-Δ Ψ = g` with `Ψ ∈ C²`, `fderiv ℝ Ψ ∈ L²`, and `g ∈ L²`, then `g ∈ \dot{H}^{-1}(Euc d, ℂ)`. -/
theorem memHomSobolev_neg_one_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) :
    Lp.MemHomSobolev (-1) (Complex.ofRealCLM.compLp (hg.toLp g)) := by
  rw [Lp.memHomSobolev_iff]
  have hint_sum : Integrable (fun ξ : Euc d ↦
      ∑ j : Fin d, ‖(𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2)
      volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memLp _).norm.integrable_sq
  exact hint_sum.congr (sum_norm_fourier_partial_sq_poisson_ae hΨ hgradΨ hg hEq)

/-- **`\dot{H}^{-1}` energy identity for `-Δ Ψ = g` (sum of coordinate partials).** -/
theorem homSobolevNorm_neg_one_sq_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) :
    Lp.homSobolevNorm (-1) (Complex.ofRealCLM.compLp (hg.toLp g)) ^ 2 =
      ∑ j : Fin d, ‖Complex.ofRealCLM.compLp
        ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)‖ ^ 2 := by
  rw [Lp.homSobolevNorm_sq_eq_integral (memHomSobolev_neg_one_of_poisson hΨ hgradΨ hg hEq),
    ← integral_congr_ae (sum_norm_fourier_partial_sq_poisson_ae hΨ hgradΨ hg hEq),
    integral_finsetSum Finset.univ fun j _ ↦ (Lp.memLp _).norm.integrable_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq]

/-- **`\dot{H}^{-1}` energy identity for `-Δ Ψ = g` (integral of `‖fderiv ℝ Ψ‖²`).** -/
theorem homSobolevNorm_neg_one_sq_eq_integral_fderiv_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) :
    Lp.homSobolevNorm (-1) (Complex.ofRealCLM.compLp (hg.toLp g)) ^ 2 =
      ∫ x : Euc d, ‖fderiv ℝ Ψ x‖ ^ 2 := by
  rw [homSobolevNorm_neg_one_sq_of_poisson hΨ hgradΨ hg hEq]
  have hterm (j : Fin d) :
      ‖Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)‖ ^ 2 =
        ∫ x : Euc d, (fderiv ℝ Ψ x (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _),
      (memLp_fderiv_single_of_memLp_fderiv hgradΨ j).coeFn_toLp] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  have hint (j : Fin d) :
      Integrable (fun x : Euc d ↦ (fderiv ℝ Ψ x (EuclideanSpace.single j (1 : ℝ))) ^ 2) volume :=
    ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ (norm_fderiv_sq_eq_sum_single _).symm)

/-- **`\dot{H}^{-1}` energy identity for `-Δ Ψ = g` (`eLpNorm` form).** -/
theorem homSobolevNorm_neg_one_sq_eq_eLpNorm_fderiv_sq_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) :
    Lp.homSobolevNorm (-1) (Complex.ofRealCLM.compLp (hg.toLp g)) ^ 2 =
      (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc d))).toReal ^ 2 := by
  rw [homSobolevNorm_neg_one_sq_eq_integral_fderiv_of_poisson hΨ hgradΨ hg hEq,
    ← Lp.norm_toLp (fderiv ℝ Ψ) hgradΨ, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hgradΨ.coeFn_toLp] with x hx; rw [hx]

/-- **3D Poisson `L¹`–`L²` gradient estimate.** There exists a universal constant `C > 0` such that
every `C²` solution `Ψ : Euc 3 → ℝ` of `-Δ Ψ = g` with `fderiv ℝ Ψ ∈ L²` and `g ∈ L¹ ∩ L²`
satisfies `‖fderiv ℝ Ψ‖_{L²} ≤ C ‖g‖_{L¹}^{2/3} ‖g‖_{L²}^{1/3}`. -/
theorem exists_eLpNorm_fderiv_le_L1_L2_of_poisson :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ψ g : Euc 3 → ℝ}, ContDiff ℝ 2 Ψ →
        MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3)) →
        Integrable g (volume : Measure (Euc 3)) →
        MemLp g 2 (volume : Measure (Euc 3)) →
        (∀ x, -Δ Ψ x = g x) →
        (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal ≤
          C * (eLpNorm g 1 (volume : Measure (Euc 3))).toReal ^ (2 / 3 : ℝ) *
            (eLpNorm g 2 (volume : Measure (Euc 3))).toReal ^ (1 / 3 : ℝ) := by
  set C : ℝ := Real.sqrt (1 / Real.pi + 1 / (4 * Real.pi ^ 2))
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨C, hC_pos, fun {Ψ g} hΨ hgradΨ hg1 hg2 hEq ↦ ?_⟩
  set G : Lp ℂ 2 (volume : Measure (Euc 3)) := Complex.ofRealCLM.compLp (hg2.toLp g)
  set A : ℝ := (eLpNorm g 1 (volume : Measure (Euc 3))).toReal
  set B : ℝ := (eLpNorm g 2 (volume : Measure (Euc 3))).toReal
  have hA_eq : A = ∫ x : Euc 3, ‖g x‖ := by
    rw [show A = (eLpNorm g 1 volume).toReal from rfl,
      eLpNorm_one_eq_lintegral_eNorm hg1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hg1.aestronglyMeasurable]
  have hB_eq : B = ‖G‖ := by
    have hsq : ‖G‖ ^ 2 = ‖hg2.toLp g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg2.toLp g)] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    have h1 : ‖G‖ = ‖hg2.toLp g‖ := by nlinarith [norm_nonneg G, norm_nonneg (hg2.toLp g)]
    rw [h1, Lp.norm_toLp]
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hLHS_nn : 0 ≤ (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal :=
    ENNReal.toReal_nonneg
  have henergy : Lp.homSobolevNorm (-1) G ^ 2 =
      (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal ^ 2 :=
    homSobolevNorm_neg_one_sq_eq_eLpNorm_fderiv_sq_of_poisson hΨ hgradΨ hg2 hEq
  have hG_sob : Lp.MemHomSobolev (-1) G := memHomSobolev_neg_one_of_poisson hΨ hgradΨ hg2 hEq
  have hG_int : Integrable
      (fun ξ : Euc 3 ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2)
      volume := (Lp.memHomSobolev_iff).1 hG_sob
  by_cases hAB : A = 0 ∨ B = 0
  · have hg0 : g =ᵐ[volume] 0 := by
      rcases hAB with hA0 | hB0
      · exact (eLpNorm_eq_zero_iff one_ne_zero).1
          (((ENNReal.toReal_eq_zero_iff _).1 hA0).resolve_right
            (memLp_one_iff_integrable.2 hg1).eLpNorm_ne_top)
      · exact (eLpNorm_eq_zero_iff two_ne_zero).1
          (((ENNReal.toReal_eq_zero_iff _).1 hB0).resolve_right hg2.eLpNorm_ne_top)
    have hG0 : G = 0 := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg2.toLp g), hg2.coeFn_toLp, hg0,
        Lp.coeFn_zero ℂ 2 (volume : Measure (Euc 3))] with x h1 h2 h3 h4
      rw [h1, Complex.ofRealCLM_apply, h2, h3, h4]; simp
    have hLHS0 : (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal = 0 := by
      rw [hG0, Lp.homSobolevNorm_zero, zero_pow two_ne_zero] at henergy
      nlinarith [sq_eq_zero_iff.1 henergy.symm]
    rw [hLHS0]; positivity
  push Not at hAB
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hAB.1)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hAB.2)
  set R : ℝ := (B / A) ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have hsplit : (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal ^ 2 =
      (∫ ξ in ball (0 : Euc 3) R,
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2) +
      ∫ ξ in (ball (0 : Euc 3) R)ᶜ,
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    rw [← henergy, Lp.homSobolevNorm_sq_eq_integral hG_sob,
      integral_add_compl measurableSet_ball hG_int]
  have hgc_int : Integrable (fun x : Euc 3 ↦ (g x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hg1
  have hgc_mem : MemLp (fun x : Euc 3 ↦ (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg2
  have hG_eq : G = hgc_mem.toLp (fun x : Euc 3 ↦ (g x : ℂ)) := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg2.toLp g), hg2.coeFn_toLp,
      hgc_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, h3]
  have hFG_le_A : ∀ᵐ ξ ∂(volume : Measure (Euc 3)), ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ≤ A := by
    rw [hG_eq]
    filter_upwards [hgc_int.coeFn_fourier_toLp hgc_mem] with ξ hξ
    rw [hξ, hA_eq]
    refine (Real.norm_fourier_le_integral_norm _ ξ).trans_eq ?_
    exact integral_congr_ae (Eventually.of_forall fun x ↦ Complex.norm_real (g x))
  have hball_int : IntegrableOn (fun ξ : Euc 3 ↦ ‖ξ‖ ^ (-2 : ℝ)) (ball (0 : Euc 3) R) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := Euc 3) (mu := volume) (by simp; norm_num)
  have hball_val : ∫ ξ in ball (0 : Euc 3) R, ‖ξ‖ ^ (-2 : ℝ) = 4 * Real.pi * R := by
    rw [TauCeti.integral_norm_rpow_ball (E := Euc 3) (mu := volume) (by simp; norm_num) hR_pos.le]
    have hvol1 : volume.real (ball (0 : Euc 3) 1) = 4 * Real.pi / 3 := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
      ring
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, hvol1,
      show (3 : ℝ) + (-2 : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  have hlow : ∫ ξ in ball (0 : Euc 3) R,
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
      (1 / Real.pi) * R * A ^ 2 := by
    have hae : ∀ᵐ ξ ∂(volume.restrict (ball (0 : Euc 3) R)),
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
          (A ^ 2 / (4 * Real.pi ^ 2)) * ‖ξ‖ ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hFG_le_A] with ξ hξ
      have hpow : (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) =
          (4 * Real.pi ^ 2)⁻¹ * ‖ξ‖ ^ (-2 : ℝ) := by
        rw [show (2 : ℝ) * (-1 : ℝ) = (-2 : ℝ) by norm_num,
          Real.mul_rpow (by positivity) (norm_nonneg ξ)]
        congr 1; rw [Real.rpow_neg (by positivity), Real.rpow_two]; ring
      rw [hpow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ 2)
        (by positivity : 0 ≤ (4 * Real.pi ^ 2)⁻¹ * ‖ξ‖ ^ (-2 : ℝ))).trans_eq (by ring)
    have hle := setIntegral_mono_ae_restrict hG_int.integrableOn (hball_int.const_mul _) hae
    rw [integral_const_mul, hball_val] at hle
    refine hle.trans_eq ?_; field_simp [Real.pi_ne_zero]
  have hhigh : ∫ ξ in (ball (0 : Euc 3) R)ᶜ,
        (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
      (1 / (4 * Real.pi ^ 2)) * R ^ (-2 : ℝ) * B ^ 2 := by
    have hFG_sq_int : Integrable (fun ξ : Euc 3 ↦ ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 G)).norm.integrable_sq
    have hmono : ∫ ξ in (ball (0 : Euc 3) R)ᶜ,
          (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        ∫ ξ in (ball (0 : Euc 3) R)ᶜ,
          (2 * Real.pi * R) ^ (2 * (-1 : ℝ)) * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      refine setIntegral_mono_on hG_int.integrableOn (hFG_sq_int.const_mul _).integrableOn
        measurableSet_ball.compl fun ξ hξ ↦ ?_
      have hRle : R ≤ ‖ξ‖ := not_lt.1 (by simpa [mem_ball, dist_zero_right] using hξ)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    have hle_univ := setIntegral_le_integral
      (hFG_sq_int.const_mul ((2 * Real.pi * R) ^ (2 * (-1 : ℝ))))
      (Eventually.of_forall fun ξ ↦ by positivity) (s := (ball (0 : Euc 3) R)ᶜ)
    refine (hmono.trans hle_univ).trans_eq ?_
    rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq, ← hB_eq,
      show (2 : ℝ) * (-1 : ℝ) = (-2 : ℝ) by norm_num, Real.mul_rpow (by positivity) hR_pos.le,
      Real.rpow_neg (by positivity), Real.rpow_two]
    ring
  have hRA : R * A ^ 2 = A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
    rw [show R = (B / A) ^ (2 / 3 : ℝ) from rfl, Real.div_rpow hB_pos.le hA_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hA_pos.le, ← Real.rpow_two A,
      mul_assoc, ← Real.rpow_add hA_pos, mul_comm (B ^ _)]
    congr 2; norm_num
  have hRB : R ^ (-2 : ℝ) * B ^ 2 = A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
    rw [show R = (B / A) ^ (2 / 3 : ℝ) from rfl, ← Real.rpow_mul (div_pos hB_pos hA_pos).le,
      Real.div_rpow hB_pos.le hA_pos.le, div_eq_mul_inv, ← Real.rpow_neg hA_pos.le,
      ← Real.rpow_two B, mul_right_comm, ← Real.rpow_add hB_pos, mul_comm (B ^ _)]
    congr 1 <;> congr 1 <;> norm_num
  have hsq : (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal ^ 2 ≤
      (C * A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ)) ^ 2 := by
    have h1 : (1 / Real.pi) * R * A ^ 2 + (1 / (4 * Real.pi ^ 2)) * R ^ (-2 : ℝ) * B ^ 2 =
        (1 / Real.pi + 1 / (4 * Real.pi ^ 2)) * (A ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ)) := by
      rw [mul_assoc (1 / Real.pi), mul_assoc (1 / (4 * Real.pi ^ 2)), hRA, hRB]; ring
    refine (hsplit.le.trans ((add_le_add hlow hhigh).trans_eq h1)).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_two (A ^ _),
      ← Real.rpow_two (B ^ _), ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le]
    norm_num; ring
  have hrhs_nn : 0 ≤ C * A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by positivity
  nlinarith

/-- **Arbitrary-order homogeneous Sobolev gain for the Poisson equation `-Δ Ψ = g`.**
If `g ∈ \dot{H}^{s-1}(Euc d, ℂ)`, then every partial derivative `∂_j Ψ` belongs to
`\dot{H}^s(Euc d, ℂ)`. -/
theorem memHomSobolev_partial_of_poisson_real {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) {s : ℝ}
    (hg_sob : Lp.MemHomSobolev (s - 1) (Complex.ofRealCLM.compLp (hg.toLp g))) (j : Fin d) :
    Lp.MemHomSobolev s
      (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) := by
  have hd : 0 < d := Fin.pos j
  rw [Lp.memHomSobolev_iff] at hg_sob ⊢
  have hmeas : AEStronglyMeasurable
      (fun ξ : Euc d ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 (Complex.ofRealCLM.compLp
          ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2)
      volume :=
    ((continuous_const.mul continuous_norm).measurable.pow_const (2 * s)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  refine hg_sob.mono' hmeas ?_
  filter_upwards [ae_ne_zero_euc hd,
    sum_norm_fourier_partial_sq_poisson_ae hΨ hgradΨ hg hEq] with ξ hξ hsum
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hξ)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h2pi_pos.le _) (sq_nonneg _))]
  have hle : ‖(𝓕 (Complex.ofRealCLM.compLp
        ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
      (2 * Real.pi * ‖ξ‖) ^ (2 * (-1 : ℝ)) *
        ‖(𝓕 (Complex.ofRealCLM.compLp (hg.toLp g)) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun m : Fin d ↦ ‖(𝓕 (Complex.ofRealCLM.compLp
        ((memLp_fderiv_single_of_memLp_fderiv hgradΨ m).toLp _)) : Lp ℂ 2 volume) ξ‖ ^ 2)
      (fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg h2pi_pos.le _)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add h2pi_pos]; congr 2; ring

/-- **Arbitrary-order homogeneous Sobolev energy identity for `-Δ Ψ = g`**:
`∑_j ‖∂_j Ψ‖_{\dot{H}^s}² = ‖g‖_{\dot{H}^{s-1}}²`. -/
theorem sum_homSobolevNorm_partial_sq_of_poisson_real {d : ℕ} {Ψ g : Euc d → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x) {s : ℝ}
    (hg_sob : Lp.MemHomSobolev (s - 1) (Complex.ofRealCLM.compLp (hg.toLp g))) :
    ∑ j : Fin d, Lp.homSobolevNorm s
        (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) ^ 2 =
      Lp.homSobolevNorm (s - 1) (Complex.ofRealCLM.compLp (hg.toLp g)) ^ 2 := by
  by_cases hd : d = 0
  · subst hd; simp [poisson_source_eq_zero_of_dim_zero hΨ hg hEq]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hmem (j : Fin d) := memHomSobolev_partial_of_poisson_real hΨ hgradΨ hg hEq hg_sob j
  simp_rw [fun j ↦ Lp.homSobolevNorm_sq_eq_integral (hmem j)]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hmem j),
    Lp.homSobolevNorm_sq_eq_integral hg_sob]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_euc hd_pos,
    sum_norm_fourier_partial_sq_poisson_ae hΨ hgradΨ hg hEq] with ξ hξ hsum
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 hξ)
  rw [← Finset.mul_sum, hsum, ← mul_assoc, ← Real.rpow_add h2pi_pos]
  congr 2; ring

/-- **Integer-order homogeneous Sobolev gain for `-Δ Ψ = g` (`k ≥ 1`).** -/
theorem memHomSobolev_partial_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x)
    {k : ℕ} (hk : 1 ≤ k)
    (hg_sob : Lp.MemHomSobolev ((k - 1 : ℕ) : ℝ) (Complex.ofRealCLM.compLp (hg.toLp g)))
    (j : Fin d) :
    Lp.MemHomSobolev (k : ℝ)
      (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) := by
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  exact memHomSobolev_partial_of_poisson_real hΨ hgradΨ hg hEq (hsub ▸ hg_sob) j

/-- **Integer-order homogeneous Sobolev energy identity for `-Δ Ψ = g` (`k ≥ 1`)**:
`∑_j ‖∂_j Ψ‖_{\dot{H}^k}² = ‖g‖_{\dot{H}^{k-1}}²`. -/
theorem sum_homSobolevNorm_partial_sq_of_poisson {d : ℕ} {Ψ g : Euc d → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hgradΨ : MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc d)))
    (hg : MemLp g 2 (volume : Measure (Euc d))) (hEq : ∀ x, -Δ Ψ x = g x)
    {k : ℕ} (hk : 1 ≤ k)
    (hg_sob : Lp.MemHomSobolev ((k - 1 : ℕ) : ℝ) (Complex.ofRealCLM.compLp (hg.toLp g))) :
    ∑ j : Fin d, Lp.homSobolevNorm (k : ℝ)
        (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradΨ j).toLp _)) ^ 2 =
      Lp.homSobolevNorm ((k - 1 : ℕ) : ℝ) (Complex.ofRealCLM.compLp (hg.toLp g)) ^ 2 := by
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  simpa only [hsub] using
    sum_homSobolevNorm_partial_sq_of_poisson_real hΨ hgradΨ hg hEq (hsub ▸ hg_sob)

end Poisson

/-! ### 3. Leray–Helmholtz Darcy Identification, Orthogonality, and Commutation -/

section LerayDarcy

private lemma sum_lerayMatrixSymbol_mul_vec {d : ℕ} (ξ : Euc d) (v : CVec d) (j : Fin d) :
    ∑ k : Fin d, lerayMatrixSymbol d j k ξ * v k =
      v j - ((ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) * ∑ k : Fin d, (ξ k : ℂ) * v k := by
  simp_rw [lerayMatrixSymbol_eq_ofReal, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **`lerayProjL2` annihilates `C²` gradients in `L²`.** If `p : Euc d → ℝ` is `C²` with
`fderiv ℝ p ∈ L²`, then `lerayProjL2 d (eucToCVecCLM d (∇ p)) = 0`. -/
theorem lerayProjL2_apply_grad_eq_zero {d : ℕ} {p : Euc d → ℝ} (hp : ContDiff ℝ 2 p)
    (hgradp : MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d))) :
    lerayProjL2 d ((eucToCVecCLM d).compLp ((memLp_gradient_of_memLp_fderiv hgradp).toLp (∇ p))) =
      0 := by
  by_cases hd : d = 0
  · subst hd; apply Lp.ext; exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  set Gp : Lp (CVec d) 2 (volume : Measure (Euc d)) :=
    (eucToCVecCLM d).compLp ((memLp_gradient_of_memLp_fderiv hgradp).toLp (∇ p))
  have hproj (k : Fin d) :
      (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).compLp Gp =
        Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradp k).toLp _) := by
    apply Lp.ext
    filter_upwards [(EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).coeFn_compLp Gp,
      (eucToCVecCLM d).coeFn_compLp ((memLp_gradient_of_memLp_fderiv hgradp).toLp (∇ p)),
      (memLp_gradient_of_memLp_fderiv hgradp).coeFn_toLp,
      Complex.ofRealCLM.coeFn_compLp ((memLp_fderiv_single_of_memLp_fderiv hgradp k).toLp _),
      (memLp_fderiv_single_of_memLp_fderiv hgradp k).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    change (eucToCVecCLM d (∇ p x)) k = (fderiv ℝ p x (EuclideanSpace.single k (1 : ℝ)) : ℂ)
    rw [eucToCVecCLM_apply]
    congr 1
    exact dual_symm_coord (fderiv ℝ p x) k
  have hFcoord (k : Fin d) :
      ∀ᵐ ξ ∂(volume : Measure (Euc d)),
        (𝓕 Gp : Lp (CVec d) 2 volume) ξ k =
          (𝓕 (Complex.ofRealCLM.compLp ((memLp_fderiv_single_of_memLp_fderiv hgradp k).toLp _)) :
            Lp ℂ 2 volume) ξ := by
    filter_upwards [fourier_proj_compLp_ae k Gp] with ξ hξ; rw [← hξ, hproj k]
  apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ae_ne_zero_euc hd_pos, fourier_lerayProjL2_apply_ae d Gp,
    Lp.coeFn_zero (CVec d) 2 (volume : Measure (Euc d)),
    ae_all_iff.2 fun k ↦ hFcoord k,
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ fourier_curl_free_grad_ae hp hgradp j k]
    with ξ hξ hL h0 hFc hcurl
  rw [h0]; ext j
  change (𝓕 (lerayProjL2 d Gp) : Lp (CVec d) 2 volume) ξ j = 0
  rw [hL j, sum_lerayMatrixSymbol_mul_vec]
  have hnorm_ne : ((‖ξ‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ))
  have hrest : ((ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) *
        ∑ k : Fin d, (ξ k : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ k =
      (𝓕 Gp : Lp (CVec d) 2 volume) ξ j := by
    rw [Finset.mul_sum]
    have hterm (k : Fin d) :
        ((ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) * ((ξ k : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ k) =
          ((ξ k : ℂ) ^ 2 / (‖ξ‖ : ℂ) ^ 2) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ j := by
      have hk : (ξ j : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ k =
          (ξ k : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ j := by
        rw [hFc k, hFc j]; exact hcurl j k
      calc ((ξ j : ℂ) / (‖ξ‖ : ℂ) ^ 2) * ((ξ k : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ k)
          = ((ξ k : ℂ) / (‖ξ‖ : ℂ) ^ 2) * ((ξ j : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ k) := by
              ring
        _ = ((ξ k : ℂ) / (‖ξ‖ : ℂ) ^ 2) * ((ξ k : ℂ) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ j) := by
              rw [hk]
        _ = ((ξ k : ℂ) ^ 2 / (‖ξ‖ : ℂ) ^ 2) * (𝓕 Gp : Lp (CVec d) 2 volume) ξ j := by ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, sum_sq_eq_norm_sq_complex,
      div_self hnorm_ne, one_mul]
  rw [hrest, sub_self]

/-- **`lerayProjL2` fixes `C¹` divergence-free fields in `L²`.** -/
theorem lerayProjL2_eq_self_of_div_zero {d : ℕ} {u : Euc d → Euc d} (hu_cd : ContDiff ℝ 1 u)
    (hu : MemLp u 2 (volume : Measure (Euc d)))
    (hdiv : ∀ x : Euc d,
      ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0) :
    lerayProjL2 d ((eucToCVecCLM d).compLp (hu.toLp u)) = (eucToCVecCLM d).compLp (hu.toLp u) := by
  set U : Lp (CVec d) 2 (volume : Measure (Euc d)) := (eucToCVecCLM d).compLp (hu.toLp u)
  have hu_coord (k : Fin d) : MemLp (fun x : Euc d ↦ u x k) 2 (volume : Measure (Euc d)) :=
    (EuclideanSpace.proj k : Euc d →L[ℝ] ℝ).comp_memLp' hu
  have hu_coord_cd (k : Fin d) : ContDiff ℝ 1 (fun x : Euc d ↦ u x k) :=
    (EuclideanSpace.proj k : Euc d →L[ℝ] ℝ).contDiff.comp hu_cd
  let Uk : Fin d → Lp ℂ 2 (volume : Measure (Euc d)) := fun k ↦
    Complex.ofRealCLM.compLp ((hu_coord k).toLp (fun x ↦ u x k))
  have hproj (k : Fin d) : (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).compLp U = Uk k := by
    apply Lp.ext
    filter_upwards [(EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).coeFn_compLp U,
      (eucToCVecCLM d).coeFn_compLp (hu.toLp u), hu.coeFn_toLp,
      Complex.ofRealCLM.coeFn_compLp ((hu_coord k).toLp _), (hu_coord k).coeFn_toLp]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    change (eucToCVecCLM d (u x)) k = (u x k : ℂ)
    rw [eucToCVecCLM_apply]
  have hzero_lp : Complex.ofRealCLM.compLp ((MemLp.zero : MemLp (0 : Euc d → ℝ) 2 volume).toLp 0) =
      0 := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp _,
      (MemLp.zero : MemLp (0 : Euc d → ℝ) 2 volume).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d))] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  have hFdiv_ae :
      (fun ξ : Euc d ↦ ∑ k : Fin d, (2 * Real.pi * Complex.I * (ξ k : ℂ)) *
        (𝓕 (Uk k) : Lp ℂ 2 volume) ξ) =ᵐ[volume] (0 : Euc d → ℂ) := by
    have h := fourier_div_ofReal_ae (fun k x ↦ u x k) hu_coord_cd hu_coord
      (MemLp.zero : MemLp (0 : Euc d → ℝ) 2 volume) hdiv
    rw [hzero_lp, FourierTransform.fourier_zero] at h
    exact h.trans (Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d)))
  have hFcoord (k : Fin d) :
      ∀ᵐ ξ ∂(volume : Measure (Euc d)),
        (𝓕 U : Lp (CVec d) 2 volume) ξ k = (𝓕 (Uk k) : Lp ℂ 2 volume) ξ := by
    filter_upwards [fourier_proj_compLp_ae k U] with ξ hξ; rw [← hξ, hproj k]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
  apply Lp.ext
  filter_upwards [fourier_lerayProjL2_apply_ae d U, hFdiv_ae, ae_all_iff.2 fun k ↦ hFcoord k]
    with ξ hL hdiv_ξ hFc
  have hξ_dot : ∑ k : Fin d, (ξ k : ℂ) * (𝓕 U : Lp (CVec d) 2 volume) ξ k = 0 := by
    have hmul : (2 * Real.pi * Complex.I : ℂ) *
        ∑ k : Fin d, (ξ k : ℂ) * (𝓕 U : Lp (CVec d) 2 volume) ξ k = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hdiv_ξ
      rw [hFc k]; ring
    exact (mul_eq_zero.1 hmul).resolve_left h2piI
  ext j
  change (𝓕 (lerayProjL2 d U) : Lp (CVec d) 2 volume) ξ j = (𝓕 U : Lp (CVec d) 2 volume) ξ j
  rw [hL j, sum_lerayMatrixSymbol_mul_vec, hξ_dot, mul_zero, sub_zero]

/-- **`L²` orthogonality of divergence-free fields and gradients**: if `u ∈ C¹ ∩ L²` is
divergence-free and `p ∈ C²` has `fderiv ℝ p ∈ L²`, then `∫ x, ⟪u x, ∇ p x⟫_ℝ = 0`. -/
theorem integral_inner_grad_eq_zero_of_div_zero {d : ℕ} {u : Euc d → Euc d} {p : Euc d → ℝ}
    (hu_cd : ContDiff ℝ 1 u) (hu : MemLp u 2 (volume : Measure (Euc d)))
    (hdiv : ∀ x : Euc d,
      ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0)
    (hp : ContDiff ℝ 2 p) (hgradp : MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d))) :
    ∫ x : Euc d, ⟪u x, ∇ p x⟫_ℝ = 0 := by
  have hgrad := memLp_gradient_of_memLp_fderiv hgradp
  have hC : ((∫ x : Euc d, ⟪u x, ∇ p x⟫_ℝ : ℝ) : ℂ) = 0 := by
    have h1 : ((∫ x : Euc d, ⟪u x, ∇ p x⟫_ℝ : ℝ) : ℂ) =
        ⟪(eucToCVecCLM d).compLp (hu.toLp u), (eucToCVecCLM d).compLp (hgrad.toLp (∇ p))⟫_ℂ := by
      rw [inner_compLp_eucToCVecCLM]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, hgrad.coeFn_toLp] with x h1 h2; rw [h1, h2]
    rw [h1, ← lerayProjL2_eq_self_of_div_zero hu_cd hu hdiv,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_lerayProjL2,
      lerayProjL2_apply_grad_eq_zero hp hgradp, inner_zero_right]
  exact Complex.ofReal_eq_zero.1 hC

/-- **Leray–Helmholtz Darcy identification**: if `u + ∇ p = F` pointwise with `u ∈ C¹ ∩ L²`
divergence-free, `p ∈ C²` with `fderiv ℝ p ∈ L²`, and `F ∈ L²`, then
`eucToCVecCLM d u = lerayProjL2 d (eucToCVecCLM d F)`. -/
theorem lerayProjL2_eq_of_darcy {d : ℕ} {u F : Euc d → Euc d} {p : Euc d → ℝ}
    (hu_cd : ContDiff ℝ 1 u) (hu : MemLp u 2 (volume : Measure (Euc d)))
    (hdiv : ∀ x : Euc d,
      ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0)
    (hp : ContDiff ℝ 2 p) (hgradp : MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d)))
    (hF : MemLp F 2 (volume : Measure (Euc d))) (hDarcy : ∀ x : Euc d, u x + ∇ p x = F x) :
    (eucToCVecCLM d).compLp (hu.toLp u) = lerayProjL2 d ((eucToCVecCLM d).compLp (hF.toLp F)) := by
  have hgrad := memLp_gradient_of_memLp_fderiv hgradp
  have hsum : (eucToCVecCLM d).compLp (hF.toLp F) =
      (eucToCVecCLM d).compLp (hu.toLp u) + (eucToCVecCLM d).compLp (hgrad.toLp (∇ p)) := by
    apply Lp.ext
    filter_upwards [(eucToCVecCLM d).coeFn_compLp (hF.toLp F), hF.coeFn_toLp,
      Lp.coeFn_add ((eucToCVecCLM d).compLp (hu.toLp u))
        ((eucToCVecCLM d).compLp (hgrad.toLp (∇ p))),
      (eucToCVecCLM d).coeFn_compLp (hu.toLp u), hu.coeFn_toLp,
      (eucToCVecCLM d).coeFn_compLp (hgrad.toLp (∇ p)), hgrad.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, Pi.add_apply, h4, h5, h6, h7, ← map_add, hDarcy x]
  rw [hsum, map_add, lerayProjL2_eq_self_of_div_zero hu_cd hu hdiv,
    lerayProjL2_apply_grad_eq_zero hp hgradp, add_zero]

/-- **Darcy energy identity**: if `u + ∇ p = F` with `u ∈ C¹ ∩ L²` divergence-free and `p ∈ C²`
with `fderiv ℝ p ∈ L²`, then `∫ x, ‖u x‖² = ∫ x, ⟪u x, F x⟫_ℝ`. -/
theorem integral_norm_sq_eq_integral_inner_of_darcy {d : ℕ} {u F : Euc d → Euc d} {p : Euc d → ℝ}
    (hu_cd : ContDiff ℝ 1 u) (hu : MemLp u 2 (volume : Measure (Euc d)))
    (hdiv : ∀ x : Euc d,
      ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0)
    (hp : ContDiff ℝ 2 p) (hgradp : MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d)))
    (hDarcy : ∀ x : Euc d, u x + ∇ p x = F x) :
    ∫ x : Euc d, ‖u x‖ ^ 2 = ∫ x : Euc d, ⟪u x, F x⟫_ℝ := by
  have hgrad := memLp_gradient_of_memLp_fderiv hgradp
  have hint₁ : Integrable (fun x : Euc d ↦ ‖u x‖ ^ 2) volume := hu.norm.integrable_sq
  have hint₂ : Integrable (fun x : Euc d ↦ ⟪u x, ∇ p x⟫_ℝ) volume := by
    refine (L2.integrable_inner (hu.toLp u) (hgrad.toLp (∇ p))).congr ?_
    filter_upwards [hu.coeFn_toLp, hgrad.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hsplit : (fun x : Euc d ↦ ⟪u x, F x⟫_ℝ) =
      fun x : Euc d ↦ ‖u x‖ ^ 2 + ⟪u x, ∇ p x⟫_ℝ := by
    ext x; rw [← hDarcy x, inner_add_right, real_inner_self_eq_norm_sq]
  rw [hsplit, integral_add hint₁ hint₂,
    integral_inner_grad_eq_zero_of_div_zero hu_cd hu hdiv hp hgradp, add_zero]

private lemma sum_norm_lerayMatrixSymbol_mul_sq_le (d : ℕ) (ξ : Euc d) (v : CVec d) :
    ∑ j : Fin d, ‖∑ k : Fin d, lerayMatrixSymbol d j k ξ * v k‖ ^ 2 ≤
      ∑ j : Fin d, ‖v j‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_); simp [lerayMatrixSymbol_def]
  set r : ℝ := ‖ξ‖ ^ 2
  have hr_pos : 0 < r := pow_pos (norm_pos_iff.2 hξ) 2
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
  set a : ℂ := ∑ k : Fin d, (ξ k : ℂ) * v k
  have hsum_sq : ∑ j : Fin d, (ξ j : ℂ) ^ 2 = (r : ℂ) := by
    rw [show (r : ℂ) = (‖ξ‖ : ℂ) ^ 2 by rw [show r = ‖ξ‖ ^ 2 from rfl, Complex.ofReal_pow]]
    exact sum_sq_eq_norm_sq_complex ξ
  have hw (j : Fin d) :
      ∑ k : Fin d, lerayMatrixSymbol d j k ξ * v k = v j - ((ξ j : ℂ) / (r : ℂ)) * a := by
    rw [sum_lerayMatrixSymbol_mul_vec,
      show (r : ℂ) = (‖ξ‖ : ℂ) ^ 2 by rw [show r = ‖ξ‖ ^ 2 from rfl, Complex.ofReal_pow]]
  have hC : ∑ j : Fin d, (v j - ((ξ j : ℂ) / (r : ℂ)) * a) *
        star (v j - ((ξ j : ℂ) / (r : ℂ)) * a) =
      (∑ j : Fin d, v j * star (v j)) - (a * star a) / (r : ℂ) := by
    have hexp (j : Fin d) :
        (v j - ((ξ j : ℂ) / (r : ℂ)) * a) * star (v j - ((ξ j : ℂ) / (r : ℂ)) * a) =
          v j * star (v j) - (a / (r : ℂ)) * ((ξ j : ℂ) * star (v j)) -
            (star a / (r : ℂ)) * ((ξ j : ℂ) * v j) +
            ((a * star a) / (r : ℂ) ^ 2) * (ξ j : ℂ) ^ 2 := by
      simp only [star_sub, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_sq]
    have hstar_a : ∑ j : Fin d, (ξ j : ℂ) * star (v j) = star a := by
      dsimp only [a]; rw [star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hstar_a]
    change (∑ j : Fin d, v j * star (v j)) - a / (r : ℂ) * star a - star a / (r : ℂ) * a +
        a * star a / (r : ℂ) ^ 2 * (r : ℂ) = _
    field_simp [hr_ne]; ring
  have hre_norm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre := congrArg Complex.re hC
  rw [Complex.sub_re, Complex.re_sum, Complex.re_sum] at hre
  simp_rw [hre_norm] at hre
  have hlast : ((a * star a) / (r : ℂ)).re = ‖a‖ ^ 2 / r := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hlast] at hre
  simp_rw [hw]
  linarith [div_nonneg (sq_nonneg ‖a‖) hr_pos.le]

/-- **Componentwise `\dot{H}^s` preservation by `lerayProjL2`.** For any `s : ℝ`, if every
coordinate of `F : Lp (CVec d) 2 volume` belongs to `\dot{H}^s`, then so does every coordinate of
`lerayProjL2 d F`. -/
theorem lerayProjL2_homSobolev_mem {d : ℕ} {s : ℝ}
    {F : Lp (CVec d) 2 (volume : Measure (Euc d))}
    (hF : ∀ j : Fin d, Lp.MemHomSobolev s ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp F))
    (j₀ : Fin d) :
    Lp.MemHomSobolev s ((EuclideanSpace.proj j₀ : CVec d →L[ℂ] ℂ).compLp (lerayProjL2 d F)) := by
  rw [Lp.memHomSobolev_iff]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Euc d ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 ((EuclideanSpace.proj j₀ : CVec d →L[ℂ] ℂ).compLp (lerayProjL2 d F)) :
          Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
    ((continuous_const.mul continuous_norm).measurable.pow_const (2 * s)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hint_rhs : Integrable (fun ξ : Euc d ↦ ∑ j : Fin d,
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp F) : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hF j)
  refine hint_rhs.mono' hmeas ?_
  filter_upwards [fourier_lerayProjL2_apply_ae d F,
    ae_all_iff.2 fun j ↦ fourier_proj_compLp_ae j (lerayProjL2 d F),
    ae_all_iff.2 fun j ↦ fourier_proj_compLp_ae j F] with ξ hL hPξ hQξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)),
    ← Finset.mul_sum]
  have h1 : ‖(𝓕 ((EuclideanSpace.proj j₀ : CVec d →L[ℂ] ℂ).compLp (lerayProjL2 d F)) :
        Lp ℂ 2 volume) ξ‖ ^ 2 ≤
      ∑ j : Fin d, ‖(𝓕 (lerayProjL2 d F) : Lp (CVec d) 2 volume) ξ j‖ ^ 2 := by
    rw [hPξ j₀]
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ ‖(𝓕 (lerayProjL2 d F) : Lp (CVec d) 2 volume) ξ j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have h2 : ∑ j : Fin d, ‖(𝓕 (lerayProjL2 d F) : Lp (CVec d) 2 volume) ξ j‖ ^ 2 ≤
      ∑ j : Fin d,
        ‖(𝓕 ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp F) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    simp_rw [hL, hQξ]
    exact sum_norm_lerayMatrixSymbol_mul_sq_le d ξ ((𝓕 F : Lp (CVec d) 2 volume) ξ)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg (by positivity) _)

/-- **Componentwise `\dot{H}^s` non-expansiveness of `lerayProjL2`.** For any `s : ℝ` and
`F : Lp (CVec d) 2 volume` whose coordinates lie in `\dot{H}^s`,
`∑_j ‖(ℙ F)_j‖_{\dot{H}^s}² ≤ ∑_j ‖F_j‖_{\dot{H}^s}²`. -/
theorem lerayProjL2_homSobolev_le {d : ℕ} {s : ℝ}
    {F : Lp (CVec d) 2 (volume : Measure (Euc d))}
    (hF : ∀ j : Fin d, Lp.MemHomSobolev s ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp F)) :
    ∑ j : Fin d,
        Lp.homSobolevNorm s
          ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp (lerayProjL2 d F)) ^ 2 ≤
      ∑ j : Fin d,
        Lp.homSobolevNorm s ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).compLp F) ^ 2 := by
  have hmem (j : Fin d) := lerayProjL2_homSobolev_mem hF j
  simp_rw [fun j ↦ Lp.homSobolevNorm_sq_eq_integral (hmem j),
    fun j ↦ Lp.homSobolevNorm_sq_eq_integral (hF j)]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hmem j),
    ← integral_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hF j)]
  refine integral_mono_ae
    (integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hmem j))
    (integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memHomSobolev_iff).1 (hF j)) ?_
  filter_upwards [fourier_lerayProjL2_apply_ae d F,
    ae_all_iff.2 fun j ↦ fourier_proj_compLp_ae j (lerayProjL2 d F),
    ae_all_iff.2 fun j ↦ fourier_proj_compLp_ae j F] with ξ hL hPξ hQξ
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  simp_rw [hPξ, hQξ, hL]
  exact sum_norm_lerayMatrixSymbol_mul_sq_le d ξ ((𝓕 F : Lp (CVec d) 2 volume) ξ)

/-- **Directional derivative commutation with `lerayProjL2`.** If `u, F : Euc d → Euc d` are `C¹`
with `u, F, ∂_v u, ∂_v F ∈ L²` and `u = ℙ F` in `L²`, then `∂_v u = ℙ (∂_v F)` in `L²`. -/
theorem lerayProjL2_lineDeriv_comm {d : ℕ} {u F : Euc d → Euc d} (v : Euc d)
    (hu_cd : ContDiff ℝ 1 u) (hF_cd : ContDiff ℝ 1 F)
    (hu : MemLp u 2 (volume : Measure (Euc d))) (hF : MemLp F 2 (volume : Measure (Euc d)))
    (hdu : MemLp (fun x ↦ fderiv ℝ u x v) 2 (volume : Measure (Euc d)))
    (hdF : MemLp (fun x ↦ fderiv ℝ F x v) 2 (volume : Measure (Euc d)))
    (heq : (eucToCVecCLM d).compLp (hu.toLp u) =
      lerayProjL2 d ((eucToCVecCLM d).compLp (hF.toLp F))) :
    (eucToCVecCLM d).compLp (hdu.toLp (fun x ↦ fderiv ℝ u x v)) =
      lerayProjL2 d ((eucToCVecCLM d).compLp (hdF.toLp (fun x ↦ fderiv ℝ F x v))) := by
  apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
  apply Lp.ext
  filter_upwards [fourier_lineDeriv_compLp_ae (eucToCVecCLM d) hu_cd hu v hdu,
    fourier_lineDeriv_compLp_ae (eucToCVecCLM d) hF_cd hF v hdF,
    fourier_lerayProjL2_apply_ae d ((eucToCVecCLM d).compLp (hdF.toLp (fun x ↦ fderiv ℝ F x v))),
    fourier_lerayProjL2_apply_ae d ((eucToCVecCLM d).compLp (hF.toLp F))]
    with ξ hFdU hFdF hLdF hLF
  ext j
  change (𝓕 ((eucToCVecCLM d).compLp (hdu.toLp (fun x ↦ fderiv ℝ u x v))) :
      Lp (CVec d) 2 volume) ξ j =
    (𝓕 (lerayProjL2 d ((eucToCVecCLM d).compLp (hdF.toLp (fun x ↦ fderiv ℝ F x v)))) :
      Lp (CVec d) 2 volume) ξ j
  rw [hFdU, PiLp.smul_apply, smul_eq_mul, heq, hLF j, hLdF j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hFdF, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Coordinate partial derivative commutation with `lerayProjL2`.** -/
theorem lerayProjL2_partial_comm {d : ℕ} {u F : Euc d → Euc d} (m : Fin d)
    (hu_cd : ContDiff ℝ 1 u) (hF_cd : ContDiff ℝ 1 F)
    (hu : MemLp u 2 (volume : Measure (Euc d))) (hF : MemLp F 2 (volume : Measure (Euc d)))
    (hdu : MemLp (fun x ↦ fderiv ℝ u x (EuclideanSpace.single m (1 : ℝ))) 2
      (volume : Measure (Euc d)))
    (hdF : MemLp (fun x ↦ fderiv ℝ F x (EuclideanSpace.single m (1 : ℝ))) 2
      (volume : Measure (Euc d)))
    (heq : (eucToCVecCLM d).compLp (hu.toLp u) =
      lerayProjL2 d ((eucToCVecCLM d).compLp (hF.toLp F))) :
    (eucToCVecCLM d).compLp (hdu.toLp (fun x ↦ fderiv ℝ u x (EuclideanSpace.single m (1 : ℝ)))) =
      lerayProjL2 d ((eucToCVecCLM d).compLp
        (hdF.toLp (fun x ↦ fderiv ℝ F x (EuclideanSpace.single m (1 : ℝ))))) :=
  lerayProjL2_lineDeriv_comm (EuclideanSpace.single m (1 : ℝ)) hu_cd hF_cd hu hF hdu hdF heq

/-- **Mihlin–Hörmander `Lᵖ` (`1 < p < ∞`) partial-derivative estimate for `u = ℙ F`.** -/
theorem exists_eLpNorm_partial_le_of_lerayProjL2 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {u F : Euc d → Euc d} (m : Fin d),
      ContDiff ℝ 1 u → ContDiff ℝ 1 F →
      ∀ (hu : MemLp u 2 (volume : Measure (Euc d)))
        (hF : MemLp F 2 (volume : Measure (Euc d))),
      MemLp (fun x ↦ fderiv ℝ u x (EuclideanSpace.single m (1 : ℝ))) 2
        (volume : Measure (Euc d)) →
      MemLp (fun x ↦ fderiv ℝ F x (EuclideanSpace.single m (1 : ℝ))) 2
        (volume : Measure (Euc d)) →
      (eucToCVecCLM d).compLp (hu.toLp u) =
        lerayProjL2 d ((eucToCVecCLM d).compLp (hF.toLp F)) →
      eLpNorm (fun x ↦ fderiv ℝ u x (EuclideanSpace.single m (1 : ℝ))) p
          (volume : Measure (Euc d)) ≤
        C * eLpNorm (fun x ↦ fderiv ℝ F x (EuclideanSpace.single m (1 : ℝ))) p
          (volume : Measure (Euc d)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_lerayProjL2_le d hp hp_top
  refine ⟨C, fun {u F} m hu_cd hF_cd hu hF hdu hdF heq ↦ ?_⟩
  have hcomm := lerayProjL2_partial_comm m hu_cd hF_cd hu hF hdu hdF heq
  have h1 : eLpNorm (fun x ↦ fderiv ℝ u x (EuclideanSpace.single m (1 : ℝ))) p volume =
      eLpNorm ((eucToCVecCLM d).compLp (hdu.toLp _)) p volume := by
    rw [eLpNorm_compLp_eucToCVecCLM, eLpNorm_congr_ae hdu.coeFn_toLp]
  have h2 : eLpNorm (fun x ↦ fderiv ℝ F x (EuclideanSpace.single m (1 : ℝ))) p volume =
      eLpNorm ((eucToCVecCLM d).compLp (hdF.toLp _)) p volume := by
    rw [eLpNorm_compLp_eucToCVecCLM, eLpNorm_congr_ae hdF.coeFn_toLp]
  rw [h1, h2, hcomm]
  exact hC _

end LerayDarcy

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma memLp_finset_sum_local {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume : Measure (Euc d))) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 (volume : Measure (Euc d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_fderiv_schwartz_real {d : ℕ} (ψ : 𝓢(Euc d, ℝ)) :
    MemLp (fderiv ℝ (ψ : Euc d → ℝ)) 2 (volume : Measure (Euc d)) := by
  let dψ : Fin d → 𝓢(Euc d, ℝ) := fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} ψ
  have hdom : MemLp (fun x : Euc d ↦ ∑ j : Fin d, ‖dψ j x‖) 2 volume :=
    memLp_finset_sum_local Finset.univ fun j _ ↦ ((dψ j).memLp 2).norm
  have hmeas : AEStronglyMeasurable (fderiv ℝ (ψ : Euc d → ℝ)) volume :=
    ((ψ.smooth 2).continuous_fderiv (by norm_num)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hsq : ‖fderiv ℝ (ψ : Euc d → ℝ) x‖ ^ 2 ≤ (∑ j : Fin d, ‖dψ j x‖) ^ 2 := by
    rw [norm_fderiv_sq_eq_sum_single]
    have hterm (j : Fin d) :
        (fderiv ℝ (ψ : Euc d → ℝ) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 = ‖dψ j x‖ ^ 2 := by
      dsimp only [dψ]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _
  nlinarith [norm_nonneg (fderiv ℝ (ψ : Euc d → ℝ) x),
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (dψ j x)]

private lemma gaussian_real_fderiv_unit {d : ℕ} (v : Euc d) (hv : ‖v‖ = 1) :
    fderiv ℝ ((SchwartzMap.postcompCLM Complex.reCLM
      (SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos) : 𝓢(Euc d, ℝ)) : Euc d → ℝ) v v =
      -2 * Real.exp (-1) := by
  have hfn : ((SchwartzMap.postcompCLM Complex.reCLM
        (SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos) : 𝓢(Euc d, ℝ)) : Euc d → ℝ) =
      fun x : Euc d ↦ Real.exp (-(‖x‖ ^ 2)) := by
    ext x
    simp only [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.gaussian_apply, neg_mul, one_mul]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hd_exp : HasFDerivAt (fun x : Euc d ↦ Real.exp (-(‖x‖ ^ 2))) _ v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.neg).exp
  rw [hfn, hd_exp.fderiv]
  simp [hv]
  ring

/-- **3D Gaussian Poisson non-vacuity witness**: `Ψ(x) = exp(-‖x‖²)` and `g = -Δ Ψ` satisfy all
hypotheses of `fourier_partial_poisson_ae`, `homSobolevNorm_neg_one_sq_of_poisson`, and
`exists_eLpNorm_fderiv_le_L1_L2_of_poisson`, with strictly positive gradient `L²` norm and
`\dot{H}^{-1}` norm. -/
theorem exists_poisson_gaussian_witness_vec3 :
    ∃ Ψ g : Euc 3 → ℝ,
      ContDiff ℝ 2 Ψ ∧ MemLp (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3)) ∧
      Integrable g (volume : Measure (Euc 3)) ∧ MemLp g 2 (volume : Measure (Euc 3)) ∧
      (∀ x, -Δ Ψ x = g x) ∧
      0 < (eLpNorm (fderiv ℝ Ψ) 2 (volume : Measure (Euc 3))).toReal := by
  let ψ : 𝓢(Euc 3, ℝ) :=
    SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.gaussian (V := Euc 3) (b := 1) one_pos)
  let gSch : 𝓢(Euc 3, ℝ) := -Δ ψ
  have hΨ_cd : ContDiff ℝ 2 (ψ : Euc 3 → ℝ) := ψ.smooth 2
  have hgradΨ : MemLp (fderiv ℝ (ψ : Euc 3 → ℝ)) 2 volume := memLp_fderiv_schwartz_real ψ
  have hEq : ∀ x : Euc 3, -Δ (ψ : Euc 3 → ℝ) x = gSch x := by
    intro x
    have h1 := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
      ((hΨ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    have h2 : (Δ ψ : 𝓢(Euc 3, ℝ)) x =
        ∑ i : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (ψ : Euc 3 → ℝ) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) ψ, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfun : ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} ψ : 𝓢(Euc 3, ℝ)) : Euc 3 → ℝ) =
          fun y ↦ fderiv ℝ (ψ : Euc 3 → ℝ) y (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
        funext fun y ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun]
    change -Δ (ψ : Euc 3 → ℝ) x = -((Δ ψ : 𝓢(Euc 3, ℝ)) x)
    rw [h1, h2]
  have hpos : 0 < (eLpNorm (fderiv ℝ (ψ : Euc 3 → ℝ)) 2 (volume : Measure (Euc 3))).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
    have hlp0 : hgradΨ.toLp (fderiv ℝ (ψ : Euc 3 → ℝ)) = 0 :=
      norm_eq_zero.1 (by rw [Lp.norm_toLp]; exact h0)
    have hae0 : fderiv ℝ (ψ : Euc 3 → ℝ) =ᵐ[volume] 0 :=
      hgradΨ.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero _ 2 volume)
    have hcont : Continuous (fderiv ℝ (ψ : Euc 3 → ℝ)) := hΨ_cd.continuous_fderiv (by norm_num)
    have hall := (hcont.ae_eq_iff_eq (volume : Measure (Euc 3)) continuous_zero).1 hae0
    let e₀ : Euc 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have h0' := congrArg (fun L : Euc 3 →L[ℝ] ℝ ↦ L e₀) (congrFun hall e₀)
    rw [gaussian_real_fderiv_unit e₀ (by simp [e₀]), Pi.zero_apply, zero_apply] at h0'
    exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _) h0'
  exact ⟨ψ, gSch, hΨ_cd, hgradΨ, gSch.integrable, gSch.memLp 2, hEq, hpos⟩

/-- **Non-degenerate Darcy / Leray–Helmholtz witness in dimension `d ≥ 2`**: constructs explicit
smooth `L²` fields `(u, p, F)` with `u + ∇ p = F`, `div u = 0`, `u ≠ 0`, `∇ p ≠ 0`,
`eucToCVecCLM d u = lerayProjL2 d (eucToCVecCLM d F)`, and `∫ ⟪u, ∇ p⟫ = 0`. -/
theorem exists_darcy_leray_witness {d : ℕ} (hd : 2 ≤ d) :
    ∃ (u F : Euc d → Euc d) (p : Euc d → ℝ),
      ContDiff ℝ 1 u ∧ MemLp u 2 (volume : Measure (Euc d)) ∧
      (∀ x : Euc d,
        ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0) ∧
      ContDiff ℝ 2 p ∧ MemLp (fderiv ℝ p) 2 (volume : Measure (Euc d)) ∧
      MemLp F 2 (volume : Measure (Euc d)) ∧ (∀ x : Euc d, u x + ∇ p x = F x) ∧
      (∃ x : Euc d, u x ≠ 0) ∧ (∃ x : Euc d, ∇ p x ≠ 0) ∧
      ∫ x : Euc d, ⟪u x, ∇ p x⟫_ℝ = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : Euc d := EuclideanSpace.single i₁ (1 : ℝ)
  let φ : 𝓢(Euc d, ℝ) :=
    SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos)
  let uSch : 𝓢(Euc d, Euc d) :=
    SchwartzMap.postcompCLM (toSpanSingleton ℝ e₀) (∂_{e₁} φ) -
      SchwartzMap.postcompCLM (toSpanSingleton ℝ e₁) (∂_{e₀} φ)
  let p : Euc d → ℝ := φ
  let u : Euc d → Euc d := uSch
  let F : Euc d → Euc d := fun x ↦ u x + ∇ p x
  have hu_cd : ContDiff ℝ 1 u := uSch.smooth 1
  have hu_mem : MemLp u 2 volume := uSch.memLp 2
  have hp_cd : ContDiff ℝ 2 p := φ.smooth 2
  have hgradp : MemLp (fderiv ℝ p) 2 volume := memLp_fderiv_schwartz_real φ
  have hF_mem : MemLp F 2 volume := hu_mem.add (memLp_gradient_of_memLp_fderiv hgradp)
  have hdiv : ∀ x : Euc d,
      ∑ j : Fin d, fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    intro x
    have hcoord (j : Fin d) : (fun y : Euc d ↦ u y j) =
        fun y : Euc d ↦ (if j = i₀ then fderiv ℝ (φ : Euc d → ℝ) y e₁ else 0) -
          (if j = i₁ then fderiv ℝ (φ : Euc d → ℝ) y e₀ else 0) := by
      ext y
      simp only [u, uSch, sub_apply, PiLp.sub_apply, SchwartzMap.postcompCLM_apply,
        toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, e₀, e₁]
      by_cases h0 : j = i₀ <;> by_cases h1 : j = i₁ <;> simp [h0, h1]
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (φ : Euc d → ℝ)) x :=
      (hp_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hfderiv_d (v w : Euc d) :
        fderiv ℝ (fun y : Euc d ↦ fderiv ℝ (φ : Euc d → ℝ) y v) x w =
          fderiv ℝ (fderiv ℝ (φ : Euc d → ℝ)) x w v := by
      rw [fderiv_clm_apply hd1 (differentiableAt_const _)]; simp
    have hterm (j : Fin d) :
        fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single j (1 : ℝ)) =
          (if j = i₀ then fderiv ℝ (fderiv ℝ (φ : Euc d → ℝ)) x e₀ e₁ else 0) -
          (if j = i₁ then fderiv ℝ (fderiv ℝ (φ : Euc d → ℝ)) x e₁ e₀ else 0) := by
      rw [hcoord j]
      by_cases h0 : j = i₀
      · subst h0; simp only [ite_true, hi01, ite_false, sub_zero]; exact hfderiv_d e₁ e₀
      · by_cases h1 : j = i₁
        · subst h1
          simp only [h0, ite_false, ite_true, zero_sub]
          rw [fderiv_fun_neg, neg_apply]
          exact congrArg Neg.neg (hfderiv_d e₀ e₁)
        · simp [h0, h1]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i₀,
      Finset.sum_ite_eq' Finset.univ i₁, Finset.mem_univ, ite_true]
    rw [((hp_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq e₀ e₁, sub_self]
  have hu_ne : ∃ x : Euc d, u x ≠ 0 := by
    refine ⟨e₁, fun h0 ↦ ?_⟩
    have hc := congrArg (fun w : Euc d ↦ w i₀) h0
    simp only [u, uSch, sub_apply, PiLp.sub_apply, SchwartzMap.postcompCLM_apply,
      toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, hi01,
      ite_false, mul_one, mul_zero, sub_zero, PiLp.zero_apply, e₀, e₁,
      SchwartzMap.lineDerivOp_apply_eq_fderiv] at hc
    rw [gaussian_real_fderiv_unit e₁ (by simp [e₁])] at hc
    exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _) hc
  have hp_ne : ∃ x : Euc d, ∇ p x ≠ 0 := by
    refine ⟨e₀, fun h0 ↦ ?_⟩
    have hc : fderiv ℝ p e₀ e₀ = 0 := by
      have : ⟪∇ p e₀, e₀⟫_ℝ = 0 := by rw [h0, inner_zero_left]
      rwa [gradient, InnerProductSpace.toDual_symm_apply] at this
    rw [gaussian_real_fderiv_unit e₀ (by simp [e₀])] at hc
    exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _) hc
  exact ⟨u, F, p, hu_cd, hu_mem, hdiv, hp_cd, hgradp, hF_mem, fun _ ↦ rfl, hu_ne, hp_ne,
    integral_inner_grad_eq_zero_of_div_zero hu_cd hu_mem hdiv hp_cd hgradp⟩

end Witnesses

end TauCeti.PDE
