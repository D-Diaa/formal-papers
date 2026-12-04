/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import PaperLib.Analysis.Sobolev.FourierPlancherel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.W1p.Density
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Space `L²` Helmholtz Gradient Projection and `Lᵖ` Calderón–Zygmund Bounds

Using `TauCeti.PDE.lerayProjL2` from `PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector`,
this module develops the complementary whole-space `L²` Helmholtz gradient projection
`MeasureTheory.helmholtzGradProjL2` in general Euclidean dimension `d`:

1. **Definition and algebraic properties**:
   `helmholtzGradProjL2 d := Re ∘ (Id - lerayProjL2 d) ∘ ι_ℂ` on `L²(ℝ^d; ℝ^d)`, with
   self-adjointness, idempotence, `L²` non-expansiveness, and `P(u - P u) = 0`.
2. **Orthogonal projection onto `D^{1,2}_0(ℝ^d)`**:
   identification of `helmholtzGradProjL2 d` with the Hilbert-space orthogonal projection
   (`Submodule.starProjection`) onto `TauCeti.d1p0Submodule volume ⊤ 2` (via `TauCeti.castLpₗᵢ`).
3. **Calderón–Zygmund `Lᵖ` boundedness (`1 < p < ∞`)**:
   `‖helmholtzGradProjL2 d u‖_{Lᵖ} ≤ C ‖u‖_{Lᵖ}` for every `u ∈ L²(ℝ^d; ℝ^d)`.
4. **Three-dimensional Maxwell and curl-free characterizations**:
   distributional irrotationality `curl (P u) = 0`, distributional solenoidality
   `div (u - P u) = 0` and Gauss's law `div (m + P (-m)) = 0`, and the Poincaré–de Rham
   equivalence `w ∈ D^{1,2}_0(ℝ³) ↔ IsDistributionalCurlFreeOn univ w`.
5. **Non-vacuity and sharpness witnesses**:
   a nonzero fixed gradient witness for `d ≥ 1`, a nonzero divergence-free kernel witness for
   `d ≥ 2`, and `helmholtzGradProjL2 1 = id`.

## Main declarations

* `MeasureTheory.helmholtzGradProjL2`, `MeasureTheory.helmholtzGradProjL2_def`
* `MeasureTheory.helmholtzGradProjL2_idem`,
  `MeasureTheory.helmholtzGradProjL2_compL_helmholtzGradProjL2`,
  `MeasureTheory.inner_helmholtzGradProjL2_symm`, `MeasureTheory.norm_helmholtzGradProjL2_apply_le`,
  `MeasureTheory.norm_helmholtzGradProjL2_le`,
  `MeasureTheory.helmholtzGradProjL2_eq_orthogonalProjection`,
  `MeasureTheory.exists_eLpNorm_helmholtzGradProjL2_le`,
  `MeasureTheory.helmholtzGradProjL2_sub_eq_zero`
* `MeasureTheory.isDistributionalCurlFreeOn_helmholtzGradProjL2`,
  `MeasureTheory.isDistributionalDivFreeOn_sub_helmholtzGradProjL2`,
  `MeasureTheory.isDistributionalDivFreeOn_helmholtzGradProjL2_add`,
  `MeasureTheory.mem_d1p0Submodule_top_iff_isDistributionalCurlFreeOn`
* `MeasureTheory.exists_nontrivial_helmholtzGradProjL2`,
  `MeasureTheory.exists_ne_zero_helmholtzGradProjL2_eq_zero`,
  `MeasureTheory.helmholtzGradProjL2_one_eq_id`
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter FourierTransform IncompressibleNavierStokes Metric Set
open PaperLib.PDE TopologicalSpace TauCeti TauCeti.PDE
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform Gradient
  InnerProductSpace LineDeriv NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Real/Complex Euclidean Bridges and Whole-Space Gradient Projection -/

section Helpers

private def mkEucCLM {d : ℕ} {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) :
    EuclideanSpace 𝕜₁ (Fin d) →L[ℝ] EuclideanSpace 𝕜₂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ f (v i)
      map_add' := fun u v ↦ by ext i; simp [hf_add]
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul, hf_smul]; rfl }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hf_norm _)

private lemma norm_mkEucCLM_le {d : ℕ} {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖mkEucCLM (d := d) f hf_add hf_smul hf_norm‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def eucRealToCVecCLM (d : ℕ) : Euc d →L[ℝ] CVec d :=
  mkEucCLM Complex.ofReal (fun x y ↦ by push_cast; ring)
    (fun c x ↦ by simp [Complex.coe_algebraMap]) (fun x ↦ by simp [Complex.norm_real])

private def eucCVecToReCLM (d : ℕ) : CVec d →L[ℝ] Euc d :=
  mkEucCLM Complex.re Complex.add_re (fun c x ↦ by simp) Complex.abs_re_le_norm

private def eucConjCLM (d : ℕ) : CVec d →L[ℝ] CVec d :=
  mkEucCLM star star_add (fun c x ↦ by simp) (fun x ↦ by simp)

@[simp]
private lemma eucRealToCVecCLM_apply {d : ℕ} (v : Euc d) (i : Fin d) :
    eucRealToCVecCLM d v i = (v i : ℂ) := rfl

@[simp]
private lemma eucCVecToReCLM_apply {d : ℕ} (v : CVec d) (i : Fin d) :
    eucCVecToReCLM d v i = (v i).re := rfl

@[simp]
private lemma eucConjCLM_apply {d : ℕ} (v : CVec d) (i : Fin d) :
    eucConjCLM d v i = star (v i) := rfl

private lemma eucConjCLM_smul_complex {d : ℕ} (c : ℂ) (v : CVec d) :
    eucConjCLM d (c • v) = star c • eucConjCLM d v := by ext i; simp

private lemma eucRealToCVecCLM_re_of_conj_eq {d : ℕ} {v : CVec d} (hv : eucConjCLM d v = v) :
    eucRealToCVecCLM d (eucCVecToReCLM d v) = v := by
  ext i; exact Complex.conj_eq_iff_re.mp (congrArg (fun x : CVec d ↦ x i) hv)

private lemma inner_eucRealToCVecCLM {d : ℕ} (u v : Euc d) :
    ⟪eucRealToCVecCLM d u, eucRealToCVecCLM d v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma norm_eucRealToCVecCLM {d : ℕ} (v : Euc d) : ‖eucRealToCVecCLM d v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.norm_real]

private lemma eucRealToCVecCLM_injective {d : ℕ} : Function.Injective (eucRealToCVecCLM d) :=
  fun u v huv ↦ by ext i; exact Complex.ofReal_injective (congrArg (fun x : CVec d ↦ x i) huv)

private def eucRealToCVecLp (d : ℕ) :
    Lp (Euc d) 2 (volume : Measure (Euc d)) →L[ℝ] Lp (CVec d) 2 (volume : Measure (Euc d)) :=
  (eucRealToCVecCLM d).compLpL 2 (volume : Measure (Euc d))

private lemma coeFn_eucRealToCVecLp {d : ℕ} (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    (eucRealToCVecLp d u : Euc d → CVec d) =ᵐ[volume] fun x ↦ eucRealToCVecCLM d (u x) :=
  (eucRealToCVecCLM d).coeFn_compLpL u

private lemma inner_eucRealToCVecLp {d : ℕ} (u v : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    ⟪eucRealToCVecLp d u, eucRealToCVecLp d v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner u v)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_eucRealToCVecLp u, coeFn_eucRealToCVecLp v] with x hu hv
  rw [hu, hv, Complex.ofRealCLM_apply, inner_eucRealToCVecCLM]

private lemma norm_eucRealToCVecLp {d : ℕ} (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    ‖eucRealToCVecLp d u‖ = ‖u‖ := by
  have hsq : ‖eucRealToCVecLp d u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((coeFn_eucRealToCVecLp u).mono fun x hx ↦ by
      dsimp only; rw [hx, norm_eucRealToCVecCLM])
  nlinarith [norm_nonneg (eucRealToCVecLp d u), norm_nonneg u]

private lemma eucRealToCVecLp_injective {d : ℕ} : Function.Injective (eucRealToCVecLp d) :=
  fun u v huv ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_eucRealToCVecLp, map_sub, huv, sub_self, norm_zero]

private def gradProjComplex (d : ℕ) :
    Lp (CVec d) 2 (volume : Measure (Euc d)) →L[ℂ] Lp (CVec d) 2 (volume : Measure (Euc d)) :=
  ContinuousLinearMap.id ℂ _ - lerayProjL2 d

private lemma fourier_gradProjComplex_apply_ae (d : ℕ)
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), ∀ j : Fin d,
      (𝓕 (gradProjComplex d u) ξ) j =
        ∑ k : Fin d, (((ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ)) * (𝓕 u ξ) k := by
  have hsub : 𝓕 (gradProjComplex d u) = 𝓕 u - 𝓕 (lerayProjL2 d u) := by
    change Lp.fourierTransformₗᵢ (Euc d) (CVec d) (u - lerayProjL2 d u) =
      Lp.fourierTransformₗᵢ (Euc d) (CVec d) u -
        Lp.fourierTransformₗᵢ (Euc d) (CVec d) (lerayProjL2 d u)
    exact map_sub _ _ _
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (𝓕 u) (𝓕 (lerayProjL2 d u)),
    fourier_lerayProjL2_apply_ae d u] with ξ hsubξ hL j
  rw [hsubξ, Pi.sub_apply, PiLp.sub_apply, hL j]
  have hdiag : (𝓕 u ξ) j = ∑ k : Fin d, (if j = k then (1 : ℂ) else 0) * (𝓕 u ξ) k := by
    simp [Finset.sum_ite_eq Finset.univ j]
  conv_lhs => rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k
  · simp [hjk, lerayMatrixSymbol_eq_ofReal]; ring
  · simp [hjk, lerayMatrixSymbol_eq_ofReal]

private lemma fourier_conj_schwartz {d : ℕ} (φ : 𝓢(Euc d, CVec d)) (ξ : Euc d) :
    𝓕 (φ.postcompCLM (eucConjCLM d) : Euc d → CVec d) ξ =
      eucConjCLM d (𝓕 (φ : Euc d → CVec d) (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable (fun x : Euc d ↦ (𝐞 (-⟪x, -ξ⟫_ℝ) : Circle) • φ x) volume := by
    refine φ.integrable.norm.mono' ?_ (ae_of_all volume fun x ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg)).smul φ.continuous).aestronglyMeasurable
    · rw [Circle.smul_def, norm_smul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I,
        one_mul]
  rw [← (eucConjCLM d).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  simp only [SchwartzMap.postcompCLM_apply, Circle.smul_def, Real.fourierChar_apply,
    eucConjCLM_smul_complex, inner_neg_right, neg_neg]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma fourier_eucConjLp {d : ℕ} (f : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    𝓕 ((eucConjCLM d).compLpL 2 (volume : Measure (Euc d)) f) =
      Lp.dilateLinearIsometryEquiv (Euc d) (CVec d) (-1) (by norm_num)
        ((eucConjCLM d).compLpL 2 (volume : Measure (Euc d)) (𝓕 f)) := by
  let C := (eucConjCLM d).compLpL 2 (volume : Measure (Euc d))
  let F := Lp.fourierTransformₗᵢ (Euc d) (CVec d)
  let R := Lp.dilateLinearIsometryEquiv (Euc d) (CVec d) (-1) (by norm_num)
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top).equalizer (F.continuous.comp C.continuous)
    (R.continuous.comp (C.continuous.comp F.continuous)) (funext fun φ ↦ ?_)) f
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  let ψ : 𝓢(Euc d, CVec d) := φ.postcompCLM (eucConjCLM d)
  have hCφ : C (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(eucConjCLM d).coeFn_compLpL (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      ψ.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  change F (C (φ.toLp 2 volume)) = R (C (F (φ.toLp 2 volume)))
  rw [hCφ]
  have hFψ : F (ψ.toLp 2 volume) = (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
  have hFφ : F (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := SchwartzMap.toLp_fourier_eq φ
  rw [hFψ, hFφ]
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun ξ : Euc d ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (C ((𝓕 φ).toLp 2 volume)),
    hqmp.ae_eq_comp ((eucConjCLM d).coeFn_compLpL ((𝓕 φ).toLp 2 volume)),
    hqmp.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h3 h4
  rw [h1, h2, h3, h4]
  simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, ψ]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_conj_schwartz φ ξ

private lemma fourier_gradProjComplex_conj {d : ℕ}
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    (eucConjCLM d).compLpL 2 (volume : Measure (Euc d)) (gradProjComplex d u) =
      gradProjComplex d ((eucConjCLM d).compLpL 2 (volume : Measure (Euc d)) u) := by
  let C := (eucConjCLM d).compLpL 2 (volume : Measure (Euc d))
  let F := Lp.fourierTransformₗᵢ (Euc d) (CVec d)
  let R := Lp.dilateLinearIsometryEquiv (Euc d) (CVec d) (-1) (by norm_num)
  apply F.injective
  have h1 : F (C (gradProjComplex d u)) = R (C (F (gradProjComplex d u))) := fourier_eucConjLp _
  have h2 : R (C (F (gradProjComplex d u))) = F (gradProjComplex d (C u)) := by
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun ξ : Euc d ↦ (-1 : ℝ) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards
      [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (C (F (gradProjComplex d u))),
      hqmp.ae_eq_comp ((eucConjCLM d).coeFn_compLpL (F (gradProjComplex d u))),
      hqmp.ae (fourier_gradProjComplex_apply_ae d u),
      fourier_gradProjComplex_apply_ae d (C u),
      Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (C (F u)),
      hqmp.ae_eq_comp ((eucConjCLM d).coeFn_compLpL (F u))]
      with ξ hR hC hG1 hG2 hRF hCF
    dsimp only [Function.comp_apply] at hC hCF
    rw [hR, hC]
    ext j
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, eucConjCLM_apply]
    simp only [neg_smul, one_smul] at hG1
    change star ((𝓕 (gradProjComplex d u) (-ξ)) j) = (𝓕 (gradProjComplex d (C u)) ξ) j
    rw [hG1 j, hG2 j, Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
    have hcoeff : ((-ξ) j * (-ξ) k / ‖-ξ‖ ^ 2 : ℝ) = ξ j * ξ k / ‖ξ‖ ^ 2 := by
      simp only [PiLp.neg_apply, norm_neg]; ring
    rw [hcoeff]
    congr 1
    have hF_coord : (𝓕 (C u) ξ) k = star ((𝓕 u (-ξ)) k) := by
      have hfu := congrArg (fun v : CVec d ↦ v k)
        (congrFun (congrArg (fun q : Lp (CVec d) 2 (volume : Measure (Euc d)) ↦
          (q : Euc d → CVec d)) (fourier_eucConjLp u)) ξ)
      change (𝓕 (C u) ξ) k = (R (C (F u)) ξ) k at hfu
      have hR' := hRF
      have hCF' := hCF
      simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul] at hR' hCF'
      rw [hR', hCF', eucConjCLM_apply] at hfu
      exact hfu
    exact hF_coord.symm
  exact h1.trans h2

end Helpers

/-! ### Definition and Orthogonal Projection onto `D^{1,2}_0(ℝ^d)` -/

section DefinitionAndProjection

/-- **Whole-space `L²` Helmholtz gradient projection**:
`helmholtzGradProjL2 d u = Re ((Id - lerayProjL2 d) (ι_ℂ u))` acting on `L²(ℝ^d; ℝ^d)`. -/
def helmholtzGradProjL2 (d : ℕ) :
    Lp (Euc d) 2 (volume : Measure (Euc d)) →L[ℝ] Lp (Euc d) 2 (volume : Measure (Euc d)) :=
  (eucCVecToReCLM d).compLpL 2 (volume : Measure (Euc d)) ∘L
    (gradProjComplex d).restrictScalars ℝ ∘L
    eucRealToCVecLp d

theorem helmholtzGradProjL2_def (d : ℕ) :
    helmholtzGradProjL2 d =
      (∑ j : Fin d,
        (Complex.reCLM.comp
          ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).restrictScalars ℝ)).smulRight
          (EuclideanSpace.single j (1 : ℝ))).compLpL 2 (volume : Measure (Euc d)) ∘L
        ((ContinuousLinearMap.id ℂ _ - lerayProjL2 d).restrictScalars ℝ) ∘L
        (∑ j : Fin d,
          (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single j (1 : ℂ))).compLpL 2 (volume : Measure (Euc d)) := by
  have hre : eucCVecToReCLM d = ∑ j : Fin d,
      (Complex.reCLM.comp
        ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).restrictScalars ℝ)).smulRight
        (EuclideanSpace.single j (1 : ℝ)) := by
    ext v i
    simp [Finset.sum_apply, Pi.single_apply]
  have hiota : eucRealToCVecCLM d = ∑ j : Fin d,
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single j (1 : ℂ)) := by
    ext v i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hre, ← hiota]
  rfl

private lemma eucRealToCVecLp_helmholtzGradProjL2 (d : ℕ)
    (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    eucRealToCVecLp d (helmholtzGradProjL2 d u) = gradProjComplex d (eucRealToCVecLp d u) := by
  have hre : ∀ v : Lp (CVec d) 2 (volume : Measure (Euc d)),
      (eucConjCLM d).compLpL 2 volume v = v →
        eucRealToCVecLp d ((eucCVecToReCLM d).compLpL 2 volume v) = v := by
    intro v hv
    apply Lp.ext
    have hconj : (fun x : Euc d ↦ eucConjCLM d (v x)) =ᵐ[volume] v :=
      ((eucConjCLM d).coeFn_compLpL v).symm.trans (by rw [hv])
    filter_upwards [coeFn_eucRealToCVecLp ((eucCVecToReCLM d).compLpL 2 volume v),
      (eucCVecToReCLM d).coeFn_compLpL v, hconj] with x h1 h2 h3
    rw [h1, h2]
    exact eucRealToCVecCLM_re_of_conj_eq h3
  change eucRealToCVecLp d ((eucCVecToReCLM d).compLpL 2 volume
    (gradProjComplex d (eucRealToCVecLp d u))) = gradProjComplex d (eucRealToCVecLp d u)
  refine hre _ ?_
  rw [fourier_gradProjComplex_conj]
  congr 1
  apply Lp.ext
  filter_upwards [(eucConjCLM d).coeFn_compLpL (eucRealToCVecLp d u),
    coeFn_eucRealToCVecLp u] with x h1 h2
  rw [h1, h2]
  ext i; simp

private lemma gradProjComplex_compL (d : ℕ) :
    gradProjComplex d ∘L gradProjComplex d = gradProjComplex d := by
  simp only [gradProjComplex, comp_sub, sub_comp, id_comp, comp_id, lerayProjL2_compL_lerayProjL2]
  abel

private lemma adjoint_gradProjComplex (d : ℕ) :
    ContinuousLinearMap.adjoint (gradProjComplex d) = gradProjComplex d := by
  simp only [gradProjComplex, map_sub, ContinuousLinearMap.adjoint_id, adjoint_lerayProjL2]

/-- **Composition idempotence of `helmholtzGradProjL2`:** `P ∘L P = P`. -/
@[simp]
theorem helmholtzGradProjL2_compL_helmholtzGradProjL2 (d : ℕ) :
    helmholtzGradProjL2 d ∘L helmholtzGradProjL2 d = helmholtzGradProjL2 d := by
  ext1 u
  apply eucRealToCVecLp_injective
  simp only [comp_apply, eucRealToCVecLp_helmholtzGradProjL2]
  exact congrArg (fun T ↦ T (eucRealToCVecLp d u)) (gradProjComplex_compL d)

/-- **Idempotence of `helmholtzGradProjL2`:** `P (P u) = P u`. -/
@[simp]
theorem helmholtzGradProjL2_idem (d : ℕ) (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    helmholtzGradProjL2 d (helmholtzGradProjL2 d u) = helmholtzGradProjL2 d u :=
  congrArg (fun T ↦ T u) (helmholtzGradProjL2_compL_helmholtzGradProjL2 d)

/-- `helmholtzGradProjL2 d (u - helmholtzGradProjL2 d u) = 0`. -/
@[simp]
theorem helmholtzGradProjL2_sub_eq_zero (d : ℕ) (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    helmholtzGradProjL2 d (u - helmholtzGradProjL2 d u) = 0 := by
  rw [map_sub, helmholtzGradProjL2_idem, sub_self]

/-- **Self-adjointness of `helmholtzGradProjL2`:** `⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ`. -/
theorem inner_helmholtzGradProjL2_symm (d : ℕ)
    (u v : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    ⟪helmholtzGradProjL2 d u, v⟫_ℝ = ⟪u, helmholtzGradProjL2 d v⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← inner_eucRealToCVecLp, ← inner_eucRealToCVecLp, eucRealToCVecLp_helmholtzGradProjL2,
    eucRealToCVecLp_helmholtzGradProjL2, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_gradProjComplex]

/-- `helmholtzGradProjL2 d` is non-expansive on `L²`: `‖P u‖₂ ≤ ‖u‖₂`. -/
theorem norm_helmholtzGradProjL2_apply_le (d : ℕ)
    (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    ‖helmholtzGradProjL2 d u‖ ≤ ‖u‖ := by
  by_cases h0 : ‖helmholtzGradProjL2 d u‖ = 0
  · rw [h0]; exact norm_nonneg u
  have hsq : ‖helmholtzGradProjL2 d u‖ ^ 2 ≤ ‖u‖ * ‖helmholtzGradProjL2 d u‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_helmholtzGradProjL2_symm, helmholtzGradProjL2_idem]
    exact real_inner_le_norm u (helmholtzGradProjL2 d u)
  exact le_of_mul_le_mul_right (sq (‖helmholtzGradProjL2 d u‖) ▸ hsq)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- The operator norm of `helmholtzGradProjL2 d` on `L²` is at most `1`. -/
theorem norm_helmholtzGradProjL2_le (d : ℕ) : ‖helmholtzGradProjL2 d‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦
    (norm_helmholtzGradProjL2_apply_le d u).trans (one_mul _).symm.le

private lemma eLpNorm_mkEucCLM_compLpL_le {d : ℕ} {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) (p : ℝ≥0∞)
    (u : Lp (EuclideanSpace 𝕜₁ (Fin d)) 2 (volume : Measure (Euc d))) :
    eLpNorm ((mkEucCLM (d := d) f hf_add hf_smul hf_norm).compLpL 2 volume u) p volume ≤
      eLpNorm u p volume := by
  let L := mkEucCLM (d := d) f hf_add hf_smul hf_norm
  have hL : ‖L‖ ≤ 1 := norm_mkEucCLM_le f hf_add hf_smul hf_norm
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ((L.coeFn_compLpL u).mono fun x hx ↦ ?_)
  rw [hx]
  exact (L.le_opNorm (u x)).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

/-- **Calderón–Zygmund `Lᵖ` bound for `helmholtzGradProjL2`:** for every `1 < p < ∞`,
`‖P u‖_{Lᵖ} ≤ C ‖u‖_{Lᵖ}` for every `u ∈ L²(ℝ^d; ℝ^d)`. -/
theorem exists_eLpNorm_helmholtzGradProjL2_le (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : Lp (Euc d) 2 (volume : Measure (Euc d)),
      eLpNorm (helmholtzGradProjL2 d u) p volume ≤ C * eLpNorm u p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_lerayProjL2_le d hp hp_top
  refine ⟨1 + C, fun u ↦ ?_⟩
  have hre : eLpNorm (helmholtzGradProjL2 d u) p volume ≤
      eLpNorm (gradProjComplex d (eucRealToCVecLp d u)) p volume :=
    eLpNorm_mkEucCLM_compLpL_le Complex.re Complex.add_re (fun c x ↦ by simp)
      Complex.abs_re_le_norm p _
  have hsub : eLpNorm (gradProjComplex d (eucRealToCVecLp d u)) p volume ≤
      eLpNorm (eucRealToCVecLp d u) p volume +
        eLpNorm (lerayProjL2 d (eucRealToCVecLp d u)) p volume := by
    have hae : (gradProjComplex d (eucRealToCVecLp d u) : Euc d → CVec d) =ᵐ[volume]
        fun x ↦ eucRealToCVecLp d u x - lerayProjL2 d (eucRealToCVecLp d u) x :=
      Lp.coeFn_sub (eucRealToCVecLp d u) (lerayProjL2 d (eucRealToCVecLp d u))
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_sub_le hp.le
  have hdom : eLpNorm (eucRealToCVecLp d u) p volume ≤ eLpNorm u p volume :=
    eLpNorm_mkEucCLM_compLpL_le Complex.ofReal (fun x y ↦ by push_cast; ring)
      (fun c x ↦ by simp [Complex.coe_algebraMap]) (fun x ↦ by simp [Complex.norm_real]) p u
  calc eLpNorm (helmholtzGradProjL2 d u) p volume
      ≤ eLpNorm (gradProjComplex d (eucRealToCVecLp d u)) p volume := hre
    _ ≤ eLpNorm (eucRealToCVecLp d u) p volume +
          eLpNorm (lerayProjL2 d (eucRealToCVecLp d u)) p volume := hsub
    _ ≤ eLpNorm (eucRealToCVecLp d u) p volume +
          (C : ℝ≥0∞) * eLpNorm (eucRealToCVecLp d u) p volume :=
        add_le_add le_rfl (hC _)
    _ = ((1 + C : ℝ≥0) : ℝ≥0∞) * eLpNorm (eucRealToCVecLp d u) p volume := by push_cast; ring
    _ ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) * eLpNorm u p volume :=
        mul_le_mul_of_nonneg_left hdom bot_le

private lemma restrict_top_vol_eq (d : ℕ) :
    (volume : Measure (Euc d)).restrict ((⊤ : Opens (Euc d)) : Set (Euc d)) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private abbrev castTopLp (d : ℕ) :
    Lp (Euc d) 2 ((volume : Measure (Euc d)).restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) ≃ₗᵢ[ℝ]
      Lp (Euc d) 2 (volume : Measure (Euc d)) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Euc d) (p := 2) (restrict_top_vol_eq d)

private def toE_d (d : ℕ) (k : Fin d) : ℂ →L[ℂ] CVec d :=
  toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ))

private lemma fourier_postcompCLM_apply' {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (L : F →L[ℂ] G) (φ : 𝓢(E, F)) (ξ : E) :
    𝓕 (φ.postcompCLM L : E → G) ξ = L (𝓕 (φ : E → F) ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · exact φ.integrable.norm.mono' (((Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).smul φ.continuous).aestronglyMeasurable)
      (.of_forall fun v ↦ by
        rw [Circle.smul_def, norm_smul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I,
          one_mul])

private lemma fourier_grad_schwartz_ae {d : ℕ} (φ : 𝓢(Euc d, ℝ))
    (g : Lp (Euc d) 2 (volume : Measure (Euc d)))
    (hg : (g : Euc d → Euc d) =ᵐ[volume] _root_.gradient (φ : Euc d → ℝ)) :
    let φC : 𝓢(Euc d, ℂ) := φ.postcompCLM Complex.ofRealCLM
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), ∀ j : Fin d,
      (𝓕 (eucRealToCVecLp d g) ξ) j =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * 𝓕 (φC : Euc d → ℂ) ξ := by
  intro φC
  let gSch : 𝓢(Euc d, CVec d) :=
    ∑ k : Fin d, (∂_{EuclideanSpace.single k (1 : ℝ)} φC).postcompCLM (toE_d d k)
  have heq_Lp : eucRealToCVecLp d g = gSch.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_eucRealToCVecLp g, hg, gSch.coeFn_toLp 2 volume]
      with x h1 h2 h3
    rw [h1, h2, h3]
    ext k
    have hg_k : (_root_.gradient (φ : Euc d → ℝ) x) k =
        fderiv ℝ (φ : Euc d → ℝ) x (EuclideanSpace.single k 1) := by
      rw [show (_root_.gradient (φ : Euc d → ℝ) x) k =
        ⟪_root_.gradient (φ : Euc d → ℝ) x, EuclideanSpace.single k 1⟫_ℝ by
        rw [PiLp.inner_apply]; simp, inner_gradient_left]
    rw [eucRealToCVecCLM_apply, hg_k]
    symm
    dsimp only [gSch]
    rw [sum_apply]
    change (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ)
      (∑ j : Fin d, ((∂_{EuclideanSpace.single j (1 : ℝ)} φC).postcompCLM (toE_d d j)) x) = _
    rw [map_sum]
    have hfin : (∑ j : Fin d, (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ)
        (((∂_{EuclideanSpace.single j (1 : ℝ)} φC).postcompCLM (toE_d d j)) x)) =
        (∂_{EuclideanSpace.single k (1 : ℝ)} φC) x := by
      simp only [PiLp.proj_apply, SchwartzMap.postcompCLM_apply, toE_d, toSpanSingleton_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hfin, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hφC : (φC : Euc d → ℂ) = Complex.ofRealCLM ∘ (φ : Euc d → ℝ) := funext fun y ↦ rfl
    rw [hφC, (Complex.ofRealCLM.hasFDerivAt.comp x φ.differentiableAt.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hF : 𝓕 (eucRealToCVecLp d g) = (𝓕 gSch).toLp 2 volume := by
    rw [heq_Lp]
    exact SchwartzMap.toLp_fourier_eq gSch
  rw [hF]
  filter_upwards [(𝓕 gSch).coeFn_toLp 2 volume] with ξ hξ j
  rw [hξ]
  have hsumF : (𝓕 gSch ξ) j = ∑ k : Fin d,
      (𝓕 ((∂_{EuclideanSpace.single k (1 : ℝ)} φC).postcompCLM (toE_d d k)) ξ) j := by
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ gSch]
    dsimp only [gSch]
    rw [map_sum]
    simp only [sum_apply, SchwartzMap.fourierTransformCLM_apply ℂ]
    change (EuclideanSpace.proj j : CVec d →L[ℂ] ℂ)
      (∑ k : Fin d, 𝓕 ((∂_{EuclideanSpace.single k (1 : ℝ)} φC).postcompCLM (toE_d d k) :
        Euc d → CVec d) ξ) = _
    rw [map_sum]
    rfl
  rw [hsumF]
  have hterm (k : Fin d) :
      (𝓕 ((∂_{EuclideanSpace.single k (1 : ℝ)} φC).postcompCLM (toE_d d k)) ξ) j =
        if k = j then (2 * Real.pi * Complex.I * (ξ j : ℂ)) * 𝓕 (φC : Euc d → ℂ) ξ else 0 := by
    rw [SchwartzMap.fourier_coe, fourier_postcompCLM_apply', ← SchwartzMap.fourier_coe,
      SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right]
    simp only [toE_d, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp [SchwartzMap.fourier_coe]
    · simp [hkj, Ne.symm hkj]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]

private lemma helmholtzGradProjL2_gradientTestFunctionLp {d : ℕ} (φ : 𝓓((⊤ : Opens (Euc d)), ℝ)) :
    helmholtzGradProjL2 d (castTopLp d (gradientTestFunctionLp 2 φ)) =
      castTopLp d (gradientTestFunctionLp 2 φ) := by
  let g := castTopLp d (gradientTestFunctionLp 2 φ)
  let φS : 𝓢(Euc d, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hg : (g : Euc d → Euc d) =ᵐ[volume] _root_.gradient (φS : Euc d → ℝ) := by
    have h1 := gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Euc d)))
      (Omega := (⊤ : Opens (Euc d))) 2 φ
    filter_upwards [h1.filter_mono (ae_mono (restrict_top_vol_eq d).ge)] with x hx
    change ((castTopLp d (gradientTestFunctionLp 2 φ) : Lp (Euc d) 2 volume) : Euc d → Euc d) x = _
    rw [TauCeti.coeFn_castLpₗᵢ, hx]
    rfl
  have hL : lerayProjL2 d (eucRealToCVecLp d g) = 0 := by
    apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [fourier_lerayProjL2_apply_ae d (eucRealToCVecLp d g),
      fourier_grad_schwartz_ae φS g hg, Lp.coeFn_zero (CVec d) 2 volume] with ξ h1 h2 h3
    rw [h3, Pi.zero_apply]
    ext j
    change (𝓕 (lerayProjL2 d (eucRealToCVecLp d g)) ξ) j = (0 : CVec d) j
    rw [h1 j, PiLp.zero_apply]
    simp_rw [fun k ↦ h2 k, fun k ↦ lerayMatrixSymbol_symm d j k ξ]
    have hrearr : (∑ k : Fin d, lerayMatrixSymbol d k j ξ *
        (2 * Real.pi * Complex.I * (ξ k : ℂ) *
          𝓕 (φS.postcompCLM Complex.ofRealCLM : Euc d → ℂ) ξ)) =
        (∑ k : Fin d, (ξ k : ℂ) * lerayMatrixSymbol d k j ξ) *
          (2 * Real.pi * Complex.I * 𝓕 (φS.postcompCLM Complex.ofRealCLM : Euc d → ℂ) ξ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrearr, sum_mul_lerayMatrixSymbol, zero_mul]
  apply eucRealToCVecLp_injective
  rw [eucRealToCVecLp_helmholtzGradProjL2, gradProjComplex, sub_apply, id_apply, hL, sub_zero]

private lemma gradSchwartzLp_eq_cast_gradientTestFunctionLp {d : ℕ}
    (v : Lp (Euc d) 2 (volume : Measure (Euc d)))
    (hv : ∀ φ : 𝓓((⊤ : Opens (Euc d)), ℝ), ⟪v, castTopLp d (gradientTestFunctionLp 2 φ)⟫_ℝ = 0)
    (ψ : 𝓢(Euc d, ℝ)) :
    ⟪v, ((SchwartzMap.fderivCLM ℝ (Euc d) ℝ ψ).postcompCLM
      ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap)).toLp 2 volume⟫_ℝ = 0 := by
  let g_ψ : Lp (Euc d) 2
      ((volume : Measure (Euc d)).restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) :=
    (castTopLp d).symm (((SchwartzMap.fderivCLM ℝ (Euc d) ℝ ψ).postcompCLM
      ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap)).toLp 2 volume)
  have hg_eq : W1p.gradientL (SchwartzMap.realToW1p ψ) = g_ψ := by
    rw [W1p.gradientL_apply, SchwartzMap.gradient_realToW1p]
    simp [g_ψ]
  have hdense : DenseRange (W1p.ofTestFunctionₗ (volume : Measure (Euc d)) ⊤ 2) :=
    W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
  let F : W1p (volume : Measure (Euc d)) ⊤ 2 → ℝ := fun w ↦
    ⟪v, castTopLp d (W1p.gradientL w)⟫_ℝ
  have hF_cont : Continuous F :=
    continuous_const.inner ((castTopLp d).continuous.comp W1p.gradientL.continuous)
  have hF_zero : ∀ φ : 𝓓((⊤ : Opens (Euc d)), ℝ),
      F (W1p.ofTestFunctionₗ (volume : Measure (Euc d)) ⊤ 2 φ) = 0 := fun φ ↦ by
    dsimp only [F]
    rw [W1p.gradientL_apply, W1p.gradient_ofTestFunctionₗ]
    exact hv φ
  have hF_all := hdense.equalizer hF_cont continuous_const (funext hF_zero)
  have hres := congrFun hF_all (SchwartzMap.realToW1p ψ)
  dsimp only [F] at hres
  rw [hg_eq] at hres
  simpa only [g_ψ, LinearIsometryEquiv.apply_symm_apply] using hres

private lemma helmholtzGradProjL2_eq_zero_of_mem_d1p0_orthogonal {d : ℕ}
    (v : Lp (Euc d) 2 (volume : Measure (Euc d)))
    (hv : ∀ φ : 𝓓((⊤ : Opens (Euc d)), ℝ), ⟪v, castTopLp d (gradientTestFunctionLp 2 φ)⟫_ℝ = 0) :
    helmholtzGradProjL2 d v = 0 := by
  let F := Lp.fourierTransformₗᵢ (Euc d) (CVec d)
  let V_hat := F (eucRealToCVecLp d v)
  let g : Euc d → ℂ := fun ξ ↦ ∑ j : Fin d, (ξ j : ℂ) * star (V_hat ξ j)
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hV_int : IntegrableOn (fun ξ : Euc d ↦ (d : ℝ) * R * ‖V_hat ξ‖) K volume :=
      (((Lp.memLp V_hat).locallyIntegrable (by norm_num)).integrableOn_isCompact
        hK).norm.const_mul _
    refine hV_int.mono' ?_ ?_
    · refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hj1 : AEStronglyMeasurable (fun ξ : Euc d ↦ (ξ j : ℂ)) (volume.restrict K) :=
        (Complex.ofRealCLM.continuous.comp (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable
      have hj2 : AEStronglyMeasurable (fun ξ : Euc d ↦ star (V_hat ξ j)) volume :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable
          ((EuclideanSpace.proj j : CVec d →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable V_hat))
      exact hj1.mul hj2.restrict
    · filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξK
      have hnorm : ‖ξ‖ ≤ R := hR ξ hξK
      calc ‖g ξ‖ ≤ ∑ j : Fin d, ‖(ξ j : ℂ) * star (V_hat ξ j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, R * ‖V_hat ξ‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, norm_star]
            have h1 : ‖ξ j‖ ≤ R := (PiLp.norm_apply_le ξ j).trans hnorm
            have h2 : ‖V_hat ξ j‖ ≤ ‖V_hat ξ‖ := PiLp.norm_apply_le (V_hat ξ) j
            exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _ |>.trans h1)
        _ = (d : ℝ) * R * ‖V_hat ξ‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hpair : ∀ ψ : 𝓢(Euc d, ℝ),
      ∫ ξ : Euc d, g ξ * 𝓕 ((ψ.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ = 0 := by
    intro ψ
    let ψC : 𝓢(Euc d, ℂ) := ψ.postcompCLM Complex.ofRealCLM
    let gSch : 𝓢(Euc d, Euc d) := (SchwartzMap.fderivCLM ℝ (Euc d) ℝ ψ).postcompCLM
      ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap)
    let gLp : Lp (Euc d) 2 (volume : Measure (Euc d)) := gSch.toLp 2 volume
    have hgLp_ae : (gLp : Euc d → Euc d) =ᵐ[volume] _root_.gradient (ψ : Euc d → ℝ) := by
      filter_upwards [gSch.coeFn_toLp 2 volume] with x hx
      rw [hx]; rfl
    have h0 : ⟪eucRealToCVecLp d v, eucRealToCVecLp d gLp⟫_ℂ = 0 := by
      rw [inner_eucRealToCVecLp, gradSchwartzLp_eq_cast_gradientTestFunctionLp v hv ψ,
        Complex.ofReal_zero]
    rw [← F.inner_map_map, L2.inner_def] at h0
    have hint : Integrable (fun ξ : Euc d ↦
        (2 * Real.pi * Complex.I) * (g ξ * 𝓕 (ψC : Euc d → ℂ) ξ)) volume := by
      refine (L2.integrable_inner V_hat (F (eucRealToCVecLp d gLp))).congr ?_
      filter_upwards [fourier_grad_schwartz_ae ψ gLp hgLp_ae] with ξ hξ
      change ⟪V_hat ξ, 𝓕 (eucRealToCVecLp d gLp) ξ⟫_ℂ = _
      rw [PiLp.inner_apply]
      simp_rw [hξ, RCLike.inner_apply, ← Complex.star_def]
      dsimp only [g]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_g : Integrable (fun ξ : Euc d ↦ g ξ * 𝓕 (ψC : Euc d → ℂ) ξ) volume := by
      have hmul := hint.const_mul (2 * Real.pi * Complex.I)⁻¹
      have hnz : (2 * Real.pi * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      refine hmul.congr (ae_of_all volume fun ξ ↦ ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    have hpt : (fun ξ : Euc d ↦ ⟪V_hat ξ, F (eucRealToCVecLp d gLp) ξ⟫_ℂ) =ᵐ[volume]
        fun ξ : Euc d ↦ (2 * Real.pi * Complex.I) * (g ξ * 𝓕 (ψC : Euc d → ℂ) ξ) := by
      filter_upwards [fourier_grad_schwartz_ae ψ gLp hgLp_ae] with ξ hξ
      change ⟪V_hat ξ, 𝓕 (eucRealToCVecLp d gLp) ξ⟫_ℂ = _
      rw [PiLp.inner_apply]
      simp_rw [hξ, RCLike.inner_apply, ← Complex.star_def]
      dsimp only [g]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_congr_ae hpt, integral_const_mul, mul_eq_zero] at h0
    have hnz : (2 * Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact h0.resolve_left hnz
  have hmem_schwartz : ∀ S : 𝓢(Euc d, ℂ), MemLp (fun ξ : Euc d ↦ ‖ξ‖ * ‖S ξ‖) 2 volume := by
    intro S
    have h1 : AEStronglyMeasurable (fun ξ : Euc d ↦ ‖ξ‖ * ‖S ξ‖) volume :=
      (continuous_norm.mul S.continuous.norm).aestronglyMeasurable
    obtain ⟨C0, _, hC0⟩ := S.decay 0 0
    obtain ⟨Ck, _, hCk⟩ := S.decay (Module.finrank ℝ (Euc d) + 2) 0
    let C : ℝ := (2 : ℝ) ^ (Module.finrank ℝ (Euc d) + 1) * max C0 Ck
    have hpow : ∀ ξ : Euc d, ‖‖ξ‖ * ‖S ξ‖‖ ≤
        C * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1)) := fun ξ ↦ by
      have h1ξ : 0 < 1 + ‖ξ‖ := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.rpow_neg h1ξ.le, ← Nat.cast_succ, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1ξ _)]
      by_cases hle : ‖ξ‖ ≤ 1
      · have hS0 : ‖S ξ‖ ≤ C0 := by simpa [norm_iteratedFDeriv_zero] using hC0 ξ
        have h12 : (1 + ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1) ≤
            (2 : ℝ) ^ (Module.finrank ℝ (Euc d) + 1) :=
          pow_le_pow_left₀ h1ξ.le (by linarith) _
        calc ‖ξ‖ * ‖S ξ‖ * (1 + ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1)
            ≤ 1 * C0 * (2 : ℝ) ^ (Module.finrank ℝ (Euc d) + 1) := by
              gcongr
          _ ≤ C := by
              dsimp only [C]
              nlinarith [le_max_left C0 Ck,
                pow_pos (by norm_num : (0 : ℝ) < 2) (Module.finrank ℝ (Euc d) + 1)]
      · have hgt : 1 ≤ ‖ξ‖ := (not_le.mp hle).le
        have hSk : ‖ξ‖ ^ (Module.finrank ℝ (Euc d) + 2) * ‖S ξ‖ ≤ Ck := by
          simpa [norm_iteratedFDeriv_zero] using hCk ξ
        have h12 : (1 + ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1) ≤
            (2 * ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1) :=
          pow_le_pow_left₀ h1ξ.le (by linarith) _
        calc ‖ξ‖ * ‖S ξ‖ * (1 + ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1)
            ≤ ‖ξ‖ * ‖S ξ‖ * (2 * ‖ξ‖) ^ (Module.finrank ℝ (Euc d) + 1) := by gcongr
          _ = (2 : ℝ) ^ (Module.finrank ℝ (Euc d) + 1) *
                (‖ξ‖ ^ (Module.finrank ℝ (Euc d) + 2) * ‖S ξ‖) := by
              rw [mul_pow, pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (Module.finrank ℝ (Euc d) + 1) * Ck := by gcongr
          _ ≤ C := by dsimp only [C]; gcongr; exact le_max_right _ _
    have hdecay : Integrable (fun ξ : Euc d ↦
        ((1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1))) ^ 2) volume := by
      have h2 : ∀ ξ : Euc d, ((1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1))) ^ 2 ≤
          (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1)) := fun ξ ↦ by
        have h1ξ : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
        have hp : (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1ξ (by linarith)
        nlinarith [Real.rpow_nonneg (zero_le_one.trans h1ξ)
          (-((Module.finrank ℝ (Euc d) : ℝ) + 1))]
      have hcont : Continuous (fun ξ : Euc d ↦
          ((1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1))) ^ 2) :=
        ((continuous_const.add continuous_norm).rpow_const
          (fun ξ ↦ Or.inl (ne_of_gt (show (0 : ℝ) < 1 + ‖ξ‖ by positivity)))).pow 2
      exact (integrable_one_add_norm
        (r := (Module.finrank ℝ (Euc d) : ℝ) + 1) (by linarith)).mono'
        hcont.aestronglyMeasurable
        (.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h2 ξ)
    refine (memLp_two_iff_integrable_sq_norm h1).mpr ?_
    exact (hdecay.const_mul (C ^ 2)).mono' (h1.norm.pow 2) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖‖ξ‖ * ‖S ξ‖‖ ^ 2
          ≤ (C * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hpow ξ) 2
        _ = C ^ 2 * ((1 + ‖ξ‖) ^ (-((Module.finrank ℝ (Euc d) : ℝ) + 1))) ^ 2 := by ring)
  have hnorm_g : ∀ ξ : Euc d, ‖g ξ‖ ≤ (d : ℝ) * ‖ξ‖ * ‖V_hat ξ‖ := fun ξ ↦
    (norm_sum_le _ _).trans <| by
      have hle : ∀ j : Fin d, ‖(ξ j : ℂ) * star (V_hat ξ j)‖ ≤ ‖ξ‖ * ‖V_hat ξ‖ := fun j ↦ by
        rw [norm_mul, Complex.norm_real, norm_star]
        exact mul_le_mul (PiLp.norm_apply_le ξ j) (PiLp.norm_apply_le (V_hat ξ) j)
          (norm_nonneg _) (norm_nonneg _)
      calc ∑ j : Fin d, ‖(ξ j : ℂ) * star (V_hat ξ j)‖
          ≤ ∑ _j : Fin d, ‖ξ‖ * ‖V_hat ξ‖ := Finset.sum_le_sum fun j _ ↦ hle j
        _ = (d : ℝ) * ‖ξ‖ * ‖V_hat ξ‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hint_mul_schwartz : ∀ ψ : 𝓢(Euc d, ℝ), Integrable (fun ξ : Euc d ↦
      g ξ * 𝓕 ((ψ.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ) volume := by
    intro ψ
    let S : 𝓢(Euc d, ℂ) := 𝓕 (ψ.postcompCLM Complex.ofRealCLM)
    have hS : MemLp (fun ξ : Euc d ↦ (d : ℝ) * (‖ξ‖ * ‖S ξ‖)) 2 volume :=
      (hmem_schwartz S).const_mul (d : ℝ)
    simp_rw [← SchwartzMap.fourier_coe]
    refine Integrable.mono' (g := fun ξ ↦ ‖g ξ‖ * ‖S ξ‖) ?_
      (hg_loc.aestronglyMeasurable.mul S.continuous.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by simp [S])
    refine ((Lp.memLp V_hat).norm.integrable_mul hS).mono'
      (hg_loc.aestronglyMeasurable.norm.mul S.continuous.norm.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc ‖g ξ‖ * ‖S ξ‖ ≤ ((d : ℝ) * ‖ξ‖ * ‖V_hat ξ‖) * ‖S ξ‖ := by gcongr; exact hnorm_g ξ
      _ = ‖V_hat ξ‖ * ((d : ℝ) * (‖ξ‖ * ‖S ξ‖)) := by ring
  have hg_ae : ∀ᵐ ξ ∂(volume : Measure (Euc d)), g ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc fun f hf_cd hf_cs ↦ ?_
    let fC : 𝓢(Euc d, ℂ) := (hf_cs.toSchwartzMap hf_cd).postcompCLM Complex.ofRealCLM
    let G : 𝓢(Euc d, ℂ) := 𝓕⁻ fC
    let ψ₁ : 𝓢(Euc d, ℝ) := G.postcompCLM Complex.reCLM
    let ψ₂ : 𝓢(Euc d, ℝ) := G.postcompCLM Complex.imCLM
    have hG_eq : ψ₁.postcompCLM Complex.ofRealCLM +
        Complex.I • (ψ₂.postcompCLM Complex.ofRealCLM) = G := by
      ext x
      simp only [add_apply, smul_apply, SchwartzMap.postcompCLM_apply,
        Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, ψ₁, ψ₂, smul_eq_mul]
      rw [mul_comm Complex.I]
      exact Complex.re_add_im (G x)
    have hf_fourier : ∀ ξ : Euc d,
        (f ξ : ℂ) = 𝓕 ((ψ₁.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ +
          Complex.I * 𝓕 ((ψ₂.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ := by
      intro ξ
      have heq : 𝓕 (ψ₁.postcompCLM Complex.ofRealCLM) +
          Complex.I • 𝓕 (ψ₂.postcompCLM Complex.ofRealCLM) = fC := by
        rw [← SchwartzMap.fourierTransformCLM_apply ℂ, ← SchwartzMap.fourierTransformCLM_apply ℂ,
          ← map_smul, ← map_add, hG_eq, SchwartzMap.fourierTransformCLM_apply ℂ]
        exact FourierTransform.fourier_fourierInv_eq fC
      have hξ := congrArg (fun S : 𝓢(Euc d, ℂ) ↦ S ξ) heq
      simpa [fC, HasCompactSupport.toSchwartzMap_toFun, SchwartzMap.fourier_coe] using hξ.symm
    have hcomb : ∫ ξ : Euc d, f ξ • g ξ =
        ∫ ξ : Euc d,
          (g ξ * 𝓕 ((ψ₁.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ +
            Complex.I *
              (g ξ * 𝓕 ((ψ₂.postcompCLM Complex.ofRealCLM : 𝓢(Euc d, ℂ)) : Euc d → ℂ) ξ)) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Complex.real_smul, hf_fourier ξ]
      ring
    rw [hcomb, integral_add (hint_mul_schwartz ψ₁) ((hint_mul_schwartz ψ₂).const_mul Complex.I),
      integral_const_mul, hpair ψ₁, hpair ψ₂, mul_zero, add_zero]
  apply eucRealToCVecLp_injective
  rw [map_zero, eucRealToCVecLp_helmholtzGradProjL2]
  apply F.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fourier_gradProjComplex_apply_ae d (eucRealToCVecLp d v), hg_ae,
    Lp.coeFn_zero (CVec d) 2 volume] with ξ h1 h2 h3
  rw [h3, Pi.zero_apply]
  ext i
  change (𝓕 (gradProjComplex d (eucRealToCVecLp d v)) ξ) i = (0 : CVec d) i
  rw [h1 i, PiLp.zero_apply]
  have hsum_v : ∑ k : Fin d, (ξ k : ℂ) * V_hat ξ k = 0 := by
    have hs := congrArg star h2
    simp only [g, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply, map_zero] at hs
    exact hs
  have hfactor : ∑ k : Fin d, (((ξ i * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ)) * V_hat ξ k =
      (((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)) * ∑ k : Fin d, (ξ k : ℂ) * V_hat ξ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  change ∑ k : Fin d, (ξ k : ℂ) * 𝓕 (eucRealToCVecLp d v) ξ k = 0 at hsum_v
  change ∑ k : Fin d, (((ξ i * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 (eucRealToCVecLp d v) ξ k =
    (((ξ i / ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
      ∑ k : Fin d, (ξ k : ℂ) * 𝓕 (eucRealToCVecLp d v) ξ k at hfactor
  rw [hfactor, hsum_v, mul_zero]

/-- **Orthogonal projection characterization:** `helmholtzGradProjL2 d u` coincides with the
Hilbert-space orthogonal projection (`Submodule.starProjection`) of `u` onto
`TauCeti.d1p0Submodule volume ⊤ 2` (transported along `TauCeti.castLpₗᵢ`). -/
theorem helmholtzGradProjL2_eq_orthogonalProjection (d : ℕ)
    (u : Lp (Euc d) 2 (volume : Measure (Euc d))) :
    helmholtzGradProjL2 d u =
      TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Euc d) (p := 2)
        (by rw [Opens.coe_top, Measure.restrict_univ])
        ((TauCeti.d1p0Submodule (volume : Measure (Euc d)) ⊤ 2).toSubmodule.starProjection
          ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Euc d) (p := 2)
            (by rw [Opens.coe_top, Measure.restrict_univ])).symm u)) := by
  let K0 : ClosedSubmodule ℝ (Lp (Euc d) 2
      ((volume : Measure (Euc d)).restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))) :=
    TauCeti.d1p0Submodule (volume : Measure (Euc d)) ⊤ 2
  let K : Submodule ℝ (Lp (Euc d) 2 (volume : Measure (Euc d))) :=
    K0.toSubmodule.map (castTopLp d).toLinearEquiv.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp (Euc d) 2 (volume : Measure (Euc d)))) := by
    have heq : (K : Set _) = (castTopLp d).symm ⁻¹' (K0 : Set _) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [K0] using hx
      · intro hw
        exact ⟨(castTopLp d).symm w, hw, by simp⟩
    rw [heq]
    exact K0.isClosed.preimage (castTopLp d).symm.continuous
  let Kcl : ClosedSubmodule ℝ (Lp (Euc d) 2 (volume : Measure (Euc d))) := ⟨K, hK_closed⟩
  have hK_proj : ∀ w : Lp (Euc d) 2 (volume : Measure (Euc d)),
      w ∈ K → helmholtzGradProjL2 d w = w := by
    intro w hw
    have hset : w ∈ closure (Set.range fun φ : 𝓓((⊤ : Opens (Euc d)), ℝ) ↦
        castTopLp d (gradientTestFunctionLp 2 φ)) := by
      rcases hw with ⟨w0, hw0, rfl⟩
      have hw0' : w0 ∈ closure (Set.range (gradientTestFunctionLp (mu := (volume : Measure (Euc d)))
          (Omega := (⊤ : Opens (Euc d))) 2)) := by
        have hw0'' : w0 ∈ (K0 : Set _) := hw0
        rwa [TauCeti.coe_d1p0Submodule] at hw0''
      have hcl : castTopLp d w0 ∈ (castTopLp d).toHomeomorph ''
          closure (Set.range (gradientTestFunctionLp (mu := (volume : Measure (Euc d)))
            (Omega := (⊤ : Opens (Euc d))) 2)) :=
        ⟨w0, hw0', rfl⟩
      rw [Homeomorph.image_closure, ← Set.range_comp] at hcl
      exact hcl
    have hsub : Set.range (fun φ : 𝓓((⊤ : Opens (Euc d)), ℝ) ↦
        castTopLp d (gradientTestFunctionLp 2 φ)) ⊆
        {x : Lp (Euc d) 2 (volume : Measure (Euc d)) | helmholtzGradProjL2 d x = x} := by
      rintro _ ⟨φ, rfl⟩
      exact helmholtzGradProjL2_gradientTestFunctionLp φ
    have hmem : w ∈ {x : Lp (Euc d) 2 (volume : Measure (Euc d)) | helmholtzGradProjL2 d x = x} :=
      (isClosed_eq (helmholtzGradProjL2 d).continuous continuous_id).closure_subset_iff.mpr
        hsub hset
    exact hmem
  have hsub_orth : u - helmholtzGradProjL2 d u ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_sub_right, ← inner_helmholtzGradProjL2_symm, hK_proj w hw, sub_self]
  have hmem_K : helmholtzGradProjL2 d u ∈ K := by
    change helmholtzGradProjL2 d u ∈ Kcl
    rw [← Kcl.orthogonal_orthogonal_eq]
    change helmholtzGradProjL2 d u ∈ (Kcl : Submodule ℝ _)ᗮᗮ
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv_test : ∀ φ : 𝓓((⊤ : Opens (Euc d)), ℝ),
        ⟪v, castTopLp d (gradientTestFunctionLp 2 φ)⟫_ℝ = 0 := fun φ ↦ by
      rw [real_inner_comm]
      have hmem0 : gradientTestFunctionLp (mu := (volume : Measure (Euc d)))
          (Omega := (⊤ : Opens (Euc d))) 2 φ ∈ K0 := by
        change gradientTestFunctionLp (mu := (volume : Measure (Euc d)))
          (Omega := (⊤ : Opens (Euc d))) 2 φ ∈ (K0 : Set _)
        dsimp only [K0]
        rw [TauCeti.coe_d1p0Submodule]
        exact subset_closure ⟨φ, rfl⟩
      exact (Submodule.mem_orthogonal K v).mp hv _ ⟨_, hmem0, rfl⟩
    rw [real_inner_comm, inner_helmholtzGradProjL2_symm,
      helmholtzGradProjL2_eq_zero_of_mem_d1p0_orthogonal v hv_test, inner_zero_right]
  rw [← Submodule.starProjection_map_apply (castTopLp d) K0.toSubmodule u]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem_K hsub_orth).symm

end DefinitionAndProjection

/-! ### Three-Dimensional Maxwell & Curl-Free Characterizations -/

section MaxwellAndCurlFree

private lemma isDistributionalCurlFreeOn_of_mem_d1p0
    {w : Lp (Euc 3) 2 (volume : Measure (Euc 3))}
    (hw : (castTopLp 3).symm w ∈ TauCeti.d1p0Submodule (volume : Measure (Euc 3)) ⊤ 2) :
    IsDistributionalCurlFreeOn Set.univ (w : Euc 3 → Euc 3) := by
  rw [isDistributionalCurlFreeOn_def]
  refine ⟨locallyIntegrableOn_univ.mpr ((Lp.memLp w).locallyIntegrable (by norm_num)),
    fun Φ hΦ hΦ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  let cLp : Lp (Euc 3) 2 (volume : Measure (Euc 3)) :=
    ((hΦ.vecCurl (m := 0) (by simp)).continuous.memLp_of_hasCompactSupport hΦ_cs.vecCurl).toLp
      (vecCurl Φ)
  have hint_eq (z : Lp (Euc 3) 2 (volume : Measure (Euc 3))) :
      ∫ x : Euc 3, ⟪z x, vecCurl Φ x⟫_ℝ = ⟪z, cLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp
      ((hΦ.vecCurl (m := 0) (by simp)).continuous.memLp_of_hasCompactSupport hΦ_cs.vecCurl)]
      with x hx
    rw [hx]
  rw [hint_eq w]
  have hw_clos : w ∈ closure (Set.range fun φ : 𝓓((⊤ : Opens (Euc 3)), ℝ) ↦
      castTopLp 3 (gradientTestFunctionLp 2 φ)) := by
    have hw' : (castTopLp 3).symm w ∈ closure (Set.range
        (gradientTestFunctionLp (mu := (volume : Measure (Euc 3)))
          (Omega := (⊤ : Opens (Euc 3))) 2)) := by
      have hw'' : (castTopLp 3).symm w ∈ (TauCeti.d1p0Submodule (volume : Measure (Euc 3)) ⊤ 2 :
          Set _) := hw
      rwa [TauCeti.coe_d1p0Submodule] at hw''
    have him : castTopLp 3 ((castTopLp 3).symm w) ∈ (castTopLp 3).toHomeomorph ''
        closure (Set.range (gradientTestFunctionLp (mu := (volume : Measure (Euc 3)))
          (Omega := (⊤ : Opens (Euc 3))) 2)) :=
      ⟨_, hw', rfl⟩
    rw [Homeomorph.image_closure, ← Set.range_comp, LinearIsometryEquiv.apply_symm_apply] at him
    exact him
  have hzero_on_range : Set.range (fun φ : 𝓓((⊤ : Opens (Euc 3)), ℝ) ↦
      castTopLp 3 (gradientTestFunctionLp 2 φ)) ⊆
      {z : Lp (Euc 3) 2 (volume : Measure (Euc 3)) | ⟪z, cLp⟫_ℝ = 0} := by
    rintro _ ⟨φ, rfl⟩
    change ⟪castTopLp 3 (gradientTestFunctionLp 2 φ), cLp⟫_ℝ = 0
    rw [← hint_eq]
    have hcongr : (fun x : Euc 3 ↦ ⟪(castTopLp 3 (gradientTestFunctionLp 2 φ)) x, vecCurl Φ x⟫_ℝ)
        =ᵐ[volume] fun x : Euc 3 ↦ ⟪_root_.gradient (φ : Euc 3 → ℝ) x, vecCurl Φ x⟫_ℝ := by
      have h1 := (gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Euc 3)))
        (Omega := (⊤ : Opens (Euc 3))) 2 φ).filter_mono (ae_mono (restrict_top_vol_eq 3).ge)
      filter_upwards [h1] with x hx
      rw [TauCeti.coeFn_castLpₗᵢ, hx]
    rw [integral_congr_ae hcongr,
      integral_inner_vecCurl_eq (φ.contDiff.gradient_right (m := 1) (by simp)) hΦ hΦ_cs]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [vecCurl_gradient_eq_zero (φ.contDiff.of_le (by simp)) x, inner_zero_left]
    rfl
  exact (isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
    hzero_on_range hw_clos

/-- `helmholtzGradProjL2 3 u` is distributionally curl-free on `ℝ³`. -/
theorem isDistributionalCurlFreeOn_helmholtzGradProjL2
    (u : Lp (Euc 3) 2 (volume : Measure (Euc 3))) :
    IsDistributionalCurlFreeOn Set.univ (helmholtzGradProjL2 3 u : Euc 3 → Euc 3) := by
  refine isDistributionalCurlFreeOn_of_mem_d1p0 ?_
  rw [helmholtzGradProjL2_eq_orthogonalProjection, LinearIsometryEquiv.symm_apply_apply]
  exact Submodule.starProjection_apply_mem _ _

/-- `u - helmholtzGradProjL2 3 u` is distributionally divergence-free on `ℝ³`. -/
theorem isDistributionalDivFreeOn_sub_helmholtzGradProjL2
    (u : Lp (Euc 3) 2 (volume : Measure (Euc 3))) :
    IsDistributionalDivFreeOn Set.univ ((u - helmholtzGradProjL2 3 u : Lp (Euc 3) 2 volume) :
      Euc 3 → Euc 3) := by
  rw [isDistributionalDivFreeOn_def]
  refine ⟨locallyIntegrableOn_univ.mpr ((Lp.memLp _).locallyIntegrable (by norm_num)),
    fun φ hφ hφ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  let φtf : 𝓓((⊤ : Opens (Euc 3)), ℝ) := ⟨φ, hφ, hφ_cs, subset_univ _⟩
  let gφ : Lp (Euc 3) 2 (volume : Measure (Euc 3)) :=
    castTopLp 3 (gradientTestFunctionLp 2 φtf)
  have hcongr : (fun x : Euc 3 ↦ ⟪(u - helmholtzGradProjL2 3 u) x, _root_.gradient φ x⟫_ℝ)
      =ᵐ[volume] fun x : Euc 3 ↦ ⟪(u - helmholtzGradProjL2 3 u) x, gφ x⟫_ℝ := by
    have h1 := (gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Euc 3)))
      (Omega := (⊤ : Opens (Euc 3))) 2 φtf).filter_mono (ae_mono (restrict_top_vol_eq 3).ge)
    filter_upwards [h1] with x hx
    change _ = ⟪(u - helmholtzGradProjL2 3 u) x,
      (castTopLp 3 (gradientTestFunctionLp 2 φtf)) x⟫_ℝ
    rw [TauCeti.coeFn_castLpₗᵢ, hx]
    rfl
  rw [integral_congr_ae hcongr, ← L2.inner_def, inner_sub_left, inner_helmholtzGradProjL2_symm,
    helmholtzGradProjL2_gradientTestFunctionLp, sub_self]

/-- **Gauss's law for `helmholtzGradProjL2`:** for every `m ∈ L²(ℝ³; ℝ³)`, setting
`H_m := helmholtzGradProjL2 3 (-m)`, `m + H_m` is distributionally divergence-free on `ℝ³`. -/
theorem isDistributionalDivFreeOn_helmholtzGradProjL2_add
    (m : Lp (Euc 3) 2 (volume : Measure (Euc 3))) :
    IsDistributionalDivFreeOn Set.univ
      ((m + helmholtzGradProjL2 3 (-m) : Lp (Euc 3) 2 volume) : Euc 3 → Euc 3) := by
  have hneg : m + helmholtzGradProjL2 3 (-m) = -((-m) - helmholtzGradProjL2 3 (-m)) := by abel
  rw [hneg]
  have hdiv := isDistributionalDivFreeOn_sub_helmholtzGradProjL2 (-m)
  rw [isDistributionalDivFreeOn_def] at hdiv ⊢
  refine ⟨locallyIntegrableOn_univ.mpr ((Lp.memLp _).locallyIntegrable (by norm_num)),
    fun φ hφ hφ_cs hsub ↦ ?_⟩
  rw [Measure.restrict_univ]
  have hae : (fun x : Euc 3 ↦ ⟪(-((-m) - helmholtzGradProjL2 3 (-m))) x, _root_.gradient φ x⟫_ℝ)
      =ᵐ[volume] fun x : Euc 3 ↦
        -⟪((-m) - helmholtzGradProjL2 3 (-m)) x, _root_.gradient φ x⟫_ℝ := by
    filter_upwards [Lp.coeFn_neg ((-m) - helmholtzGradProjL2 3 (-m))] with x hx
    rw [hx, Pi.neg_apply, inner_neg_left]
  rw [integral_congr_ae hae, integral_neg]
  have h0 := hdiv.2 φ hφ hφ_cs hsub
  rw [Measure.restrict_univ] at h0
  rw [h0, neg_zero]

/-- **Poincaré–de Rham characterization of `D^{1,2}_0(ℝ³)`:** a field `w ∈ L²(ℝ³; ℝ³)` belongs
to `TauCeti.d1p0Submodule volume ⊤ 2` if and only if `w` is distributionally curl-free on `ℝ³`. -/
theorem mem_d1p0Submodule_top_iff_isDistributionalCurlFreeOn
    (w : Lp (Euc 3) 2 (volume : Measure (Euc 3))) :
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := Euc 3) (p := 2)
        (by rw [Opens.coe_top, Measure.restrict_univ])).symm w ∈
      TauCeti.d1p0Submodule (volume : Measure (Euc 3)) ⊤ 2 ↔
      IsDistributionalCurlFreeOn Set.univ (w : Euc 3 → Euc 3) := by
  refine ⟨isDistributionalCurlFreeOn_of_mem_d1p0, fun hcurl ↦ ?_⟩
  let r : Lp (Euc 3) 2 (volume : Measure (Euc 3)) := w - helmholtzGradProjL2 3 w
  have hr_div : IsDistributionalDivFreeOn Set.univ (r : Euc 3 → Euc 3) :=
    isDistributionalDivFreeOn_sub_helmholtzGradProjL2 w
  have hr_curl : IsDistributionalCurlFreeOn Set.univ (r : Euc 3 → Euc 3) := by
    have hP := isDistributionalCurlFreeOn_helmholtzGradProjL2 w
    rw [isDistributionalCurlFreeOn_def] at hcurl hP ⊢
    refine ⟨locallyIntegrableOn_univ.mpr ((Lp.memLp r).locallyIntegrable (by norm_num)),
      fun Φ hΦ hΦ_cs hsub ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hae : (fun x : Euc 3 ↦ ⟪r x, vecCurl Φ x⟫_ℝ) =ᵐ[volume]
        fun x : Euc 3 ↦ ⟪w x, vecCurl Φ x⟫_ℝ - ⟪helmholtzGradProjL2 3 w x, vecCurl Φ x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub w (helmholtzGradProjL2 3 w)] with x hx
      rw [hx, Pi.sub_apply, inner_sub_left]
    have hc_mem : MemLp (vecCurl Φ) 2 (volume : Measure (Euc 3)) :=
      (hΦ.vecCurl (m := 0) (by simp)).continuous.memLp_of_hasCompactSupport hΦ_cs.vecCurl
    have hi1 : Integrable (fun x : Euc 3 ↦ ⟪w x, vecCurl Φ x⟫_ℝ) volume :=
      (L2.integrable_inner w (hc_mem.toLp (vecCurl Φ))).congr
        (hc_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hi2 : Integrable (fun x : Euc 3 ↦ ⟪helmholtzGradProjL2 3 w x, vecCurl Φ x⟫_ℝ) volume :=
      (L2.integrable_inner (helmholtzGradProjL2 3 w) (hc_mem.toLp (vecCurl Φ))).congr
        (hc_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [integral_congr_ae hae, integral_sub hi1 hi2]
    have h1 := hcurl.2 Φ hΦ hΦ_cs hsub
    have h2 := hP.2 Φ hΦ hΦ_cs hsub
    rw [Measure.restrict_univ] at h1 h2
    rw [h1, h2, sub_zero]
  have hball : ∀ x₀ : Euc 3,
      IntegrableOn (fun x ↦ ‖r x‖ ^ 2) (euclidBall x₀ 1) volume ∧
        (∫ x in euclidBall x₀ 1, ‖r x‖ ^ 2) ≤ ‖r‖ ^ 2 := fun x₀ ↦ by
    have hint : Integrable (fun x : Euc 3 ↦ ‖r x‖ ^ 2) volume :=
      (Lp.memLp r).norm.integrable_sq
    refine ⟨hint.integrableOn, ?_⟩
    rw [euclidBall_def, ← Lp.integral_norm_sq_eq_norm_sq r]
    exact setIntegral_le_integral hint (ae_of_all volume fun x ↦ sq_nonneg _)
  obtain ⟨c, hrc⟩ := exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le hr_div hr_curl hball
  have hc0 : c = 0 := by
    by_contra hne
    have hnorm_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ ‖r‖ ^ 2 < ‖c‖ ^ 2 * volume.real (ball (0 : Euc 3) R) := by
      have hpos1 : 0 < volume.real (ball (0 : Euc 3) 1) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne'
          measure_ball_lt_top.ne
      obtain ⟨k, hk⟩ := exists_nat_gt (‖r‖ ^ 2 / (‖c‖ ^ 2 * volume.real (ball (0 : Euc 3) 1)))
      have hk1 : 1 ≤ (k : ℝ) := by
        have hk_pos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
      refine ⟨max 1 (k : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      have hvol : (k : ℝ) ^ (3 : ℕ) * volume.real (ball (0 : Euc 3) 1) ≤
          volume.real (ball (0 : Euc 3) (max 1 (k : ℝ))) := by
        have hle1 : (k : ℝ) ≤ max 1 (k : ℝ) := le_max_right _ _
        have hball_k : ball (0 : Euc 3) (k : ℝ) ⊆ ball (0 : Euc 3) (max 1 (k : ℝ)) :=
          ball_subset_ball hle1
        have hk_pos : 0 ≤ (k : ℝ) := k.cast_nonneg
        have hscale : volume.real (ball (0 : Euc 3) (k : ℝ)) =
            (k : ℝ) ^ (3 : ℕ) * volume.real (ball (0 : Euc 3) 1) := by
          simp only [Measure.real_def, Measure.addHaar_ball volume (0 : Euc 3) hk_pos,
            finrank_euclideanSpace_fin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hk_pos 3)]
        rw [← hscale]
        exact measureReal_mono hball_k measure_ball_lt_top.ne
      have hpow_ge : (k : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := by
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ hk1 (by decide)
      calc ‖r‖ ^ 2 < ‖c‖ ^ 2 * volume.real (ball (0 : Euc 3) 1) * (k : ℝ) := by
              rw [← div_lt_iff₀' (mul_pos hnorm_pos hpos1)]
              exact hk
        _ ≤ ‖c‖ ^ 2 * ((k : ℝ) ^ (3 : ℕ) * volume.real (ball (0 : Euc 3) 1)) := by
              nlinarith [mul_pos hnorm_pos hpos1]
        _ ≤ ‖c‖ ^ 2 * volume.real (ball (0 : Euc 3) (max 1 (k : ℝ))) := by
              gcongr
    have hint_R : IntegrableOn (fun x : Euc 3 ↦ ‖r x‖ ^ 2) (ball 0 R) volume :=
      (Lp.memLp r).norm.integrable_sq.integrableOn
    have hcongr : ∫ x in ball (0 : Euc 3) R, ‖r x‖ ^ 2 =
        ∫ _x in ball (0 : Euc 3) R, ‖c‖ ^ 2 :=
      setIntegral_congr_ae measurableSet_ball
        (hrc.mono fun x hx _ ↦ by rw [hx, Function.const_apply])
    have hle : ∫ x in ball (0 : Euc 3) R, ‖r x‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq r]
      exact setIntegral_le_integral (Lp.memLp r).norm.integrable_sq
        (ae_of_all volume fun x ↦ sq_nonneg _)
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm] at hle
    linarith
  have hr0 : r = 0 := by
    apply Lp.ext
    refine hrc.trans ?_
    filter_upwards [Lp.coeFn_zero (Euc 3) 2 volume] with x hx
    rw [Function.const_apply, hc0, hx, Pi.zero_apply]
  have hwP : w = helmholtzGradProjL2 3 w := sub_eq_zero.mp hr0
  rw [hwP, helmholtzGradProjL2_eq_orthogonalProjection, LinearIsometryEquiv.symm_apply_apply]
  exact Submodule.starProjection_apply_mem _ _

end MaxwellAndCurlFree

/-! ### Non-Vacuity and Dimensional Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness (`d ≥ 1`):** there exists a nonzero vector field
`u ∈ L²(ℝ^d; ℝ^d)` fixed by `helmholtzGradProjL2 d`. -/
theorem exists_nontrivial_helmholtzGradProjL2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ u : Lp (Euc d) 2 (volume : Measure (Euc d)), u ≠ 0 ∧ helmholtzGradProjL2 d u = u := by
  let b : ContDiffBump (0 : Euc d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens (Euc d)), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let u : Lp (Euc d) 2 (volume : Measure (Euc d)) := castTopLp d (gradientTestFunctionLp 2 φ)
  refine ⟨u, fun hu0 ↦ ?_, helmholtzGradProjL2_gradientTestFunctionLp φ⟩
  have hgrad0 : (_root_.gradient (φ : Euc d → ℝ)) =ᵐ[volume] 0 := by
    have h1 := (gradientTestFunctionLp_apply_ae (mu := (volume : Measure (Euc d)))
      (Omega := (⊤ : Opens (Euc d))) 2 φ).filter_mono (ae_mono (restrict_top_vol_eq d).ge)
    filter_upwards [h1, hu0 ▸ Lp.coeFn_zero (Euc d) 2 volume] with x hx1 hx2
    change (castTopLp d (gradientTestFunctionLp 2 φ)) x = 0 at hx2
    rw [TauCeti.coeFn_castLpₗᵢ, hx1] at hx2
    exact hx2
  have hgrad_every : ∀ x : Euc d, _root_.gradient (φ : Euc d → ℝ) x = 0 := fun x ↦
    congrFun (Measure.eq_of_ae_eq hgrad0
      (φ.contDiff.gradient_right (m := 1) (by simp)).continuous continuous_zero) x
  let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hconst : (φ : Euc d → ℝ) ((2 : ℝ) • e₀) = (φ : Euc d → ℝ) 0 :=
    is_const_of_fderiv_eq_zero (φ.contDiff.differentiable (by simp))
      (fun x ↦ by
        ext v
        simp [← inner_gradient_left, hgrad_every])
      ((2 : ℝ) • e₀) 0
  have hval0 : (φ : Euc d → ℝ) 0 = 1 :=
    b.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b]))
  have hval2 : (φ : Euc d → ℝ) ((2 : ℝ) • e₀) = 0 := by
    change (b : Euc d → ℝ) ((2 : ℝ) • e₀) = 0
    rw [← Function.notMem_support, b.support_eq, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (by norm_num), show ‖e₀‖ = 1 by simp [e₀], mul_one, not_lt]
    norm_num [b]
  have hcontra := hconst.symm.trans hval2
  linarith [hval0]

/-- **Sharpness witness (`d ≥ 2`):** for every `d ≥ 2`, there exists a nonzero vector field
`v ∈ L²(ℝ^d; ℝ^d)` in the kernel of `helmholtzGradProjL2 d`. -/
theorem exists_ne_zero_helmholtzGradProjL2_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∃ v : Lp (Euc d) 2 (volume : Measure (Euc d)), v ≠ 0 ∧ helmholtzGradProjL2 d v = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : Euc d := EuclideanSpace.single i₁ (1 : ℝ)
  let g : 𝓢(Euc d, ℝ) :=
    (SchwartzMap.gaussian (V := Euc d) (b := (1 : ℂ)) one_pos).postcompCLM Complex.reCLM
  let s₀ : ℝ →L[ℝ] Euc d := toSpanSingleton ℝ e₀
  let s₁ : ℝ →L[ℝ] Euc d := toSpanSingleton ℝ e₁
  let ψ : 𝓢(Euc d, Euc d) := (∂_{e₁} g).postcompCLM s₀ - (∂_{e₀} g).postcompCLM s₁
  let v : Lp (Euc d) 2 (volume : Measure (Euc d)) := ψ.toLp 2 volume
  let ψC : 𝓢(Euc d, CVec d) := ψ.postcompCLM (eucRealToCVecCLM d)
  let gC : 𝓢(Euc d, ℂ) := SchwartzMap.gaussian (V := Euc d) (b := (1 : ℂ)) one_pos
  have hg_eq : ∀ x : Euc d, g x = Real.exp (-‖x‖ ^ 2) := fun x ↦ by
    simp only [g, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.reCLM_apply,
      neg_mul, one_mul]
    rw [show -((‖x‖ : ℂ) ^ 2) = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  have hgC_eq : g.postcompCLM Complex.ofRealCLM = gC := by
    ext x
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hg_eq, gC,
      SchwartzMap.gaussian_apply, neg_mul, one_mul]
    simp [Complex.ofReal_exp]
  have hψC_eq : ψC = (∂_{e₁} gC).postcompCLM (toE_d d i₀) -
      (∂_{e₀} gC).postcompCLM (toE_d d i₁) := by
    ext x k
    have hder (e : Euc d) : (∂_{e} gC) x = ((∂_{e} g) x : ℂ) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        ← hgC_eq]
      have hfn : (g.postcompCLM Complex.ofRealCLM : Euc d → ℂ) =
          Complex.ofRealCLM ∘ (g : Euc d → ℝ) :=
        funext fun y ↦ rfl
      rw [hfn, (Complex.ofRealCLM.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt).fderiv]
      rfl
    simp only [ψC, ψ, sub_apply, SchwartzMap.postcompCLM_apply, PiLp.sub_apply,
      eucRealToCVecCLM_apply, toE_d, s₀, s₁, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Complex.ofReal_sub, Complex.ofReal_mul, hder, e₀, e₁]
    by_cases h0 : k = i₀ <;> by_cases h1 : k = i₁ <;> simp [h0, h1, hi01, hi01.symm]
  have hL2 : lerayProjL2 d (eucRealToCVecLp d v) = eucRealToCVecLp d v := by
    have hvC : eucRealToCVecLp d v = ψC.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [coeFn_eucRealToCVecLp v, ψ.coeFn_toLp 2 volume,
        ψC.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    rw [hvC]
    apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
    apply Lp.ext
    filter_upwards [fourier_lerayProjL2_apply_ae d (ψC.toLp 2 volume),
      (SchwartzMap.toLp_fourier_eq ψC).symm ▸ (𝓕 ψC).coeFn_toLp 2 volume] with ξ hL hF
    have hψF (k : Fin d) :
        (𝓕 (ψC : Euc d → CVec d) ξ) k =
          (if k = i₀ then (2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * 𝓕 (gC : Euc d → ℂ) ξ else 0) -
            (if k = i₁ then (2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) *
              𝓕 (gC : Euc d → ℂ) ξ else 0) := by
      have hsub : 𝓕 (ψC : Euc d → CVec d) ξ =
          𝓕 ((∂_{e₁} gC).postcompCLM (toE_d d i₀) : Euc d → CVec d) ξ -
            𝓕 ((∂_{e₀} gC).postcompCLM (toE_d d i₁) : Euc d → CVec d) ξ := by
        rw [← SchwartzMap.fourier_coe, hψC_eq, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
          SchwartzMap.fourierTransformCLM_apply ℂ, SchwartzMap.fourierTransformCLM_apply ℂ,
          sub_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      rw [hsub, PiLp.sub_apply, fourier_postcompCLM_apply', fourier_postcompCLM_apply',
        ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
        SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp [toE_d, smul_eq_mul, mul_one, mul_assoc, SchwartzMap.fourier_coe]
    have hdiv_zero : ∑ k : Fin d, (ξ k : ℂ) * (𝓕 (ψC : Euc d → CVec d) ξ) k = 0 := by
      simp_rw [hψF, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_ite_eq' Finset.univ i₁,
        Finset.mem_univ, ite_true]
      ring
    ext j
    change (𝓕 (lerayProjL2 d (ψC.toLp 2 volume)) ξ) j = (𝓕 (ψC.toLp 2 volume) ξ) j
    rw [hL j, hF, SchwartzMap.fourier_coe]
    simp_rw [lerayMatrixSymbol_eq_ofReal, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]
    have hrest : ∑ k : Fin d,
        ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 (ψC : Euc d → CVec d) ξ) k = 0 := by
      have hfactor (k : Fin d) :
          ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 (ψC : Euc d → CVec d) ξ) k =
            ((ξ j : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * ((ξ k : ℂ) * (𝓕 (ψC : Euc d → CVec d) ξ) k) := by ring
      simp_rw [hfactor, ← Finset.mul_sum, hdiv_zero, mul_zero]
    rw [hrest, sub_zero]
  have hP0 : helmholtzGradProjL2 d v = 0 := by
    apply eucRealToCVecLp_injective
    rw [map_zero, eucRealToCVecLp_helmholtzGradProjL2, gradProjComplex, sub_apply, id_apply, hL2,
      sub_self]
  have hg_fderiv : fderiv ℝ (g : Euc d → ℝ) e₁ e₁ = (-2 : ℝ) * Real.exp (-1) := by
    have hfn : (g : Euc d → ℝ) = fun x : Euc d ↦ Real.exp (-‖x‖ ^ 2) := funext hg_eq
    have hd_exp : HasFDerivAt (fun x : Euc d ↦ Real.exp (-‖x‖ ^ 2))
        ((Real.exp (-‖e₁‖ ^ 2)) • (-((2 : ℕ) • innerSL ℝ e₁))) e₁ :=
      ((hasStrictFDerivAt_norm_sq e₁).hasFDerivAt.neg).exp
    rw [hfn, hd_exp.fderiv]
    have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
    simp [he1_norm, smul_eq_mul]
    ring
  have hψ_ne : ψ e₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x : Euc d ↦ x i₀) h0
    simp only [ψ, sub_apply, PiLp.sub_apply, SchwartzMap.postcompCLM_apply,
      s₀, s₁, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_true, hi01, ite_false, mul_zero, mul_one, sub_zero, PiLp.zero_apply, e₀, e₁] at hcoord
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hg_fderiv] at hcoord
    exact absurd hcoord (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (Real.exp_ne_zero _))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hae : ∀ᵐ x ∂(volume : Measure (Euc d)), ψ x = 0 := by
      filter_upwards [ψ.coeFn_toLp 2 volume, h0 ▸ Lp.coeFn_zero (Euc d) 2 volume]
        with x hx1 hx2
      rw [← hx1, hx2, Pi.zero_apply]
    have hmeas0 : volume {x : Euc d | ψ x ≠ 0} = 0 := by simpa [ae_iff] using hae
    have hpos : 0 < volume {x : Euc d | ψ x ≠ 0} :=
      (isOpen_ne.preimage ψ.continuous).measure_pos volume ⟨e₁, hψ_ne⟩
    exact hpos.ne' hmeas0
  exact ⟨v, hv_ne, hP0⟩

/-- **Dimensional sharpness (`d = 1`):** in dimension `1`, `helmholtzGradProjL2 1` is the
identity operator on `L²(ℝ; ℝ¹)`. -/
theorem helmholtzGradProjL2_one_eq_id :
    helmholtzGradProjL2 1 = ContinuousLinearMap.id ℝ (Lp (Euc 1) 2 (volume : Measure (Euc 1))) := by
  ext1 u
  apply eucRealToCVecLp_injective
  rw [eucRealToCVecLp_helmholtzGradProjL2, gradProjComplex, sub_apply, id_apply]
  have hL0 : lerayProjL2 1 (eucRealToCVecLp 1 u) = 0 := by
    apply (Lp.fourierTransformₗᵢ (Euc 1) (CVec 1)).injective
    rw [map_zero]
    apply Lp.ext
    have hne0 : ∀ᵐ ξ : Euc 1 ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [fourier_lerayProjL2_apply_ae 1 (eucRealToCVecLp 1 u),
      Lp.coeFn_zero (CVec 1) 2 volume, hne0] with ξ hL h0 hξ
    rw [h0, Pi.zero_apply]
    ext j
    fin_cases j
    change (𝓕 (lerayProjL2 1 (eucRealToCVecLp 1 u)) ξ) 0 = (0 : CVec 1) 0
    rw [hL 0, Fin.sum_univ_one, PiLp.zero_apply, lerayMatrixSymbol_eq_ofReal]
    have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hnz : ξ 0 ^ 2 ≠ 0 := by
      intro hz
      exact hξ (by ext i; fin_cases i; exact sq_eq_zero_iff.mp hz)
    rw [hnorm, ← sq, div_self hnz]
    simp
  rw [hL0, sub_zero, id_apply]

end Witnesses

end MeasureTheory
