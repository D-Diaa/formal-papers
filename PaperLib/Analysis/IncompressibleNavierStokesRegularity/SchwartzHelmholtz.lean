module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz
public import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.HessianMultiplier
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Schwartz Helmholtz Decomposition and Resolvent $L^2$ Limits

Provides the Schwartz-space vector-calculus operators `schwartzDiv`, `schwartzGrad`, and
`schwartzCurl`, the classical identity $\mathrm{div}(\mathrm{curl}\, F) = 0$, the regularized
Helmholtz decomposition $A = c W_c + \nabla q_c + \mathrm{curl}\, B_c$ built from the
Laplacian resolvent $W_c = (c - \Delta)^{-1} A$, and the $L^2(\mathbb{R}^3)$ limits as
$c \to 0^+$ connecting $\partial_j \partial_i q_c$ to the Calderón–Zygmund Hessian multiplier
`hessianRealCLM`.

## Main declarations
* `sh_sDiv_vecCurl_zero`: $\mathrm{div}(\mathrm{curl}\, F) = 0$ for $C^2$ fields on
  $\mathbb{R}^3$.
* `schwartzDiv`, `schwartzGrad`, `schwartzCurl`: continuous linear divergence, gradient, and curl
  operators on $\mathcal{S}(\mathbb{R}^3)$.
* `schwartz_helmholtz`: regularized Helmholtz decomposition on $\mathcal{S}(\mathbb{R}^3;
  \mathbb{R}^3)$.
* `tendsto_c_mul_laplacianResolvent_toLp`: $c_n (c_n - \Delta)^{-1} f \to 0$ in $L^2(\mathbb{R}^3)$.
* `tendsto_neg_hessian_laplacianResolvent_toLp`:
  $-\partial_j \partial_i (c_n - \Delta)^{-1} f \to \mathrm{hessianRealCLM}_{i,j} f$ in
  $L^2(\mathbb{R}^3)$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open FourierTransform
open scoped ContDiff ENNReal FourierTransform Gradient Laplacian LineDeriv NNReal Real
  RealInnerProductSpace SchwartzMap Topology

/-! ### Classical `div (curl F) = 0` and Schwartz vector-calculus operators -/

/-- Classical three-dimensional vector-calculus identity $\mathrm{div}(\mathrm{curl}\, F)(x) = 0$
for every twice continuously differentiable vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem sh_sDiv_vecCurl_zero {F : Vec3 → Vec3} (hF : ContDiff ℝ 2 F) (x : Vec3) :
    spatialDiv (vecCurl F) x = 0 := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, single j (1 : ℝ) = b j := fun j ↦ by simp [b]
  have hFi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hd_inner : ∀ k j : Fin 3, Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b j)) :=
    fun k j ↦ (((hFi k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      |>.differentiable one_ne_zero
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b j)) x (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b i)) x (b j) := by
    intro k i j
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ F z k)) x :=
      ((hFi k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hs := ((hFi k).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (b i) (b j)
    rw [fderiv_clm_apply hf' (differentiableAt_const _),
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simpa using hs
  simp only [spatialDiv_apply, Fin.sum_univ_three, vecCurl_apply, curlIndexPair_zero,
    curlIndexPair_one, curlIndexPair_two, hb]
  rw [fderiv_fun_sub (hd_inner 2 1 x) (hd_inner 1 2 x),
    fderiv_fun_sub (hd_inner 0 2 x) (hd_inner 2 0 x),
    fderiv_fun_sub (hd_inner 1 0 x) (hd_inner 0 1 x)]
  simp only [sub_apply]
  linarith [hsymm 0 1 2, hsymm 1 2 0, hsymm 2 0 1]

/-- Spatial divergence as a continuous linear map $\mathcal{S}(\mathbb{R}^3; \mathbb{R}^3) \to
\mathcal{S}(\mathbb{R}^3; \mathbb{R})$. -/
def schwartzDiv : 𝓢(Vec3, Vec3) →L[ℝ] 𝓢(Vec3, ℝ) :=
  ∑ i : Fin 3,
    (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single i (1 : ℝ))).comp
      (SchwartzMap.postcompCLM (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ))

/-- Spatial gradient as a continuous linear map $\mathcal{S}(\mathbb{R}^3; \mathbb{R}) \to
\mathcal{S}(\mathbb{R}^3; \mathbb{R}^3)$. -/
def schwartzGrad : 𝓢(Vec3, ℝ) →L[ℝ] 𝓢(Vec3, Vec3) :=
  ∑ i : Fin 3,
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (single i (1 : ℝ)))).comp
      (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single i (1 : ℝ)))

/-- Spatial curl as a continuous linear map $\mathcal{S}(\mathbb{R}^3; \mathbb{R}^3) \to
\mathcal{S}(\mathbb{R}^3; \mathbb{R}^3)$. -/
def schwartzCurl : 𝓢(Vec3, Vec3) →L[ℝ] 𝓢(Vec3, Vec3) :=
  ∑ m : Fin 3,
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (single m (1 : ℝ)))).comp
      ((LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single (curlIndexPair m).1 (1 : ℝ))).comp
          (SchwartzMap.postcompCLM (EuclideanSpace.proj (curlIndexPair m).2 : Vec3 →L[ℝ] ℝ)) -
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single (curlIndexPair m).2 (1 : ℝ))).comp
          (SchwartzMap.postcompCLM (EuclideanSpace.proj (curlIndexPair m).1 : Vec3 →L[ℝ] ℝ)))

/-- Pointwise evaluation of `schwartzDiv`. -/
@[simp] lemma schwartzDiv_apply (F : 𝓢(Vec3, Vec3)) (x : Vec3) :
    schwartzDiv F x = spatialDiv F x := by
  simp only [schwartzDiv, sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : ⇑(F.postcompCLM (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) = fun y ↦ F y i :=
    funext fun y ↦ SchwartzMap.postcompCLM_apply (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) F y
  rw [hfun]

/-- Pointwise evaluation of `schwartzGrad`. -/
@[simp] lemma schwartzGrad_apply (q : 𝓢(Vec3, ℝ)) (x : Vec3) :
    schwartzGrad q x = ∇ (q : Vec3 → ℝ) x := by
  ext j
  simp only [schwartzGrad, sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, SchwartzMap.postcompCLM_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hsum : ∀ (g : Fin 3 → Vec3), (∑ i : Fin 3, g i) j = ∑ i : Fin 3, g i j :=
    fun g ↦ by simp [Fin.sum_univ_three]
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    have hj : ∇ (q : Vec3 → ℝ) x j = ⟪∇ (q : Vec3 → ℝ) x, single j (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [hj, inner_gradient_left]
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Pointwise evaluation of `schwartzCurl`. -/
@[simp] lemma schwartzCurl_apply (F : 𝓢(Vec3, Vec3)) (x : Vec3) :
    schwartzCurl F x = vecCurl F x := by
  ext j
  simp only [schwartzCurl, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    LineDeriv.lineDerivOpCLM_apply, SchwartzMap.postcompCLM_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, vecCurl_apply]
  have hsum : ∀ (g : Fin 3 → Vec3), (∑ m : Fin 3, g m) j = ∑ m : Fin 3, g m j :=
    fun g ↦ by simp [Fin.sum_univ_three]
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    have h1 : ⇑(F.postcompCLM (EuclideanSpace.proj (curlIndexPair j).2 : Vec3 →L[ℝ] ℝ)) =
        fun y ↦ F y (curlIndexPair j).2 :=
      funext fun y ↦ SchwartzMap.postcompCLM_apply _ F y
    have h2 : ⇑(F.postcompCLM (EuclideanSpace.proj (curlIndexPair j).1 : Vec3 →L[ℝ] ℝ)) =
        fun y ↦ F y (curlIndexPair j).1 :=
      funext fun y ↦ SchwartzMap.postcompCLM_apply _ F y
    rw [h1, h2]
  · intro m _ hmj; simp [hmj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Coordinate projection of `schwartzGrad q` is the directional derivative along `e_i`. -/
lemma schwartzGrad_coord (q : 𝓢(Vec3, ℝ)) (i : Fin 3) :
    (schwartzGrad q).postcompCLM (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) =
      ∂_{single i (1 : ℝ)} q := by
  ext x
  rw [SchwartzMap.postcompCLM_apply, schwartzGrad_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change ∇ (q : Vec3 → ℝ) x i = _
  have hi : ∇ (q : Vec3 → ℝ) x i = ⟪∇ (q : Vec3 → ℝ) x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

/-- `schwartzCurl` preserves compact support. -/
lemma hasCompactSupport_schwartzCurl {B : 𝓢(Vec3, Vec3)}
    (hB : HasCompactSupport (B : Vec3 → Vec3)) :
    HasCompactSupport (schwartzCurl B : Vec3 → Vec3) := by
  refine HasCompactSupport.of_support_subset_isCompact hB.isCompact fun x hx ↦ ?_
  by_contra hnot
  have h0 : (B : Vec3 → Vec3) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦
      image_eq_zero_of_notMem_tsupport hy
  have hcur : schwartzCurl B x = 0 := by
    rw [schwartzCurl_apply]
    ext m
    rw [vecCurl_apply, PiLp.zero_apply]
    have h1 : (fun y ↦ B y (curlIndexPair m).2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      h0.mono fun y hy ↦ by simp [hy]
    have h2 : (fun y ↦ B y (curlIndexPair m).1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      h0.mono fun y hy ↦ by simp [hy]
    rw [h1.fderiv_eq, h2.fderiv_eq]
    simp
  exact hx hcur

/-- The Schwartz Laplacian preserves compact support. -/
lemma hasCompactSupport_laplacian_schwartz {φ : 𝓢(Vec3, ℝ)}
    (hφ : HasCompactSupport (φ : Vec3 → ℝ)) :
    HasCompactSupport ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) := by
  let b := basisFun (Fin 3) ℝ
  have hfun : ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) =
      ∑ i : Fin 3, ((∂_{b i} (∂_{b i} φ) : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) := by
    ext x
    rw [SchwartzMap.laplacian_eq_sum b, sum_apply, Finset.sum_apply]
  rw [hfun]
  refine HasCompactSupport.finset_sum fun i _ ↦ ?_
  have h1 : tsupport (∂_{b i} (∂_{b i} φ) : 𝓢(Vec3, ℝ)) ⊆ tsupport (∂_{b i} φ : 𝓢(Vec3, ℝ)) :=
    SchwartzMap.tsupport_lineDerivOp_subset (b i) (∂_{b i} φ)
  have h2 : tsupport (∂_{b i} φ : 𝓢(Vec3, ℝ)) ⊆ tsupport (φ : 𝓢(Vec3, ℝ)) :=
    SchwartzMap.tsupport_lineDerivOp_subset (b i) φ
  exact HasCompactSupport.of_support_subset_isCompact hφ.isCompact
    ((subset_tsupport _).trans (h1.trans h2))

/-- Regularized Helmholtz decomposition of a Schwartz vector field $A \in \mathcal{S}(\mathbb{R}^3;
\mathbb{R}^3)$ via the Laplacian resolvent $(c - \Delta)^{-1}$ for any $c > 0$. -/
theorem schwartz_helmholtz {c : ℝ} (hc : 0 < c) (A : 𝓢(Vec3, Vec3)) :
    A = c • SchwartzMap.laplacianResolvent c A +
      schwartzGrad (-schwartzDiv (SchwartzMap.laplacianResolvent c A)) +
      schwartzCurl (schwartzCurl (SchwartzMap.laplacianResolvent c A)) := by
  set W := SchwartzMap.laplacianResolvent c A
  have hres := SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hc A
  refine SchwartzMap.ext fun x ↦ ?_
  have hres_x := congrArg (fun f : 𝓢(Vec3, Vec3) ↦ f x) hres
  simp only [add_apply, neg_apply, smul_apply, SchwartzMap.laplacian_apply] at hres_x
  have hlap := laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl (W.smooth 2) x
  have hdiv : ⇑(schwartzDiv W) = spatialDiv (W : Vec3 → Vec3) := funext (schwartzDiv_apply W)
  have hcurl : ⇑(schwartzCurl W) = vecCurl (W : Vec3 → Vec3) := funext (schwartzCurl_apply W)
  have hgrad_neg : schwartzGrad (-schwartzDiv W) x = -∇ (spatialDiv (W : Vec3 → Vec3)) x := by
    rw [map_neg, neg_apply, schwartzGrad_apply, hdiv]
  simp only [add_apply, smul_apply, hgrad_neg, schwartzCurl_apply, hcurl]
  rw [← hres_x, hlap]
  abel

/-! ### Resolvent commutation and Fourier $L^2$ limits as $c \to 0^+$ -/

private lemma laplacian_lineDerivOp_schwartz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : Vec3) (f : 𝓢(Vec3, F)) :
    Δ (∂_{v} f) = ∂_{v} (Δ f) := by
  let b := basisFun (Fin 3) ℝ
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b]
  have hsum : ∂_{v} (∑ i : Fin 3, ∂_{b i} (∂_{b i} f)) =
      ∑ i : Fin 3, ∂_{v} (∂_{b i} (∂_{b i} f)) := by
    rw [← LineDeriv.lineDerivOpCLM_apply (R := ℝ), map_sum]
    simp only [LineDeriv.lineDerivOpCLM_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SchwartzMap.lineDerivOp_comm f (b i) v, SchwartzMap.lineDerivOp_comm (∂_{b i} f) (b i) v]

/-- Postcomposition by a continuous linear map commutes with `SchwartzMap.laplacianResolvent`. -/
lemma laplacianResolvent_postcompCLM {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {c : ℝ} (hc : 0 < c) (L : F →L[ℝ] G) (f : 𝓢(Vec3, F)) :
    (SchwartzMap.laplacianResolvent c f).postcompCLM L =
      SchwartzMap.laplacianResolvent c (f.postcompCLM L) := by
  have h : -Δ ((SchwartzMap.laplacianResolvent c f).postcompCLM L) +
      c • ((SchwartzMap.laplacianResolvent c f).postcompCLM L) = f.postcompCLM L := by
    rw [TauCeti.laplacian_postcompCLM, ← map_neg, ← map_smul, ← map_add,
      SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hc f]
  have h2 := congrArg (SchwartzMap.laplacianResolvent c) h
  rw [SchwartzMap.laplacianResolvent_neg_laplacian_add_smul hc] at h2
  exact h2

/-- Directional differentiation commutes with `SchwartzMap.laplacianResolvent`. -/
lemma laplacianResolvent_lineDerivOp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {c : ℝ} (hc : 0 < c) (v : Vec3) (f : 𝓢(Vec3, F)) :
    ∂_{v} (SchwartzMap.laplacianResolvent c f) = SchwartzMap.laplacianResolvent c (∂_{v} f) := by
  have h : -Δ (∂_{v} (SchwartzMap.laplacianResolvent c f)) +
      c • (∂_{v} (SchwartzMap.laplacianResolvent c f)) = ∂_{v} f := by
    rw [laplacian_lineDerivOp_schwartz, ← LineDeriv.lineDerivOpCLM_apply (R := ℝ),
      ← LineDeriv.lineDerivOpCLM_apply (R := ℝ), ← LineDeriv.lineDerivOpCLM_apply (R := ℝ),
      ← map_neg, ← map_smul, ← map_add,
      SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hc f]
  have h2 := congrArg (SchwartzMap.laplacianResolvent c) h
  rw [SchwartzMap.laplacianResolvent_neg_laplacian_add_smul hc] at h2
  exact h2

/-- `schwartzDiv` commutes with `SchwartzMap.laplacianResolvent`. -/
lemma schwartzDiv_laplacianResolvent {c : ℝ} (hc : 0 < c) (A : 𝓢(Vec3, Vec3)) :
    schwartzDiv (SchwartzMap.laplacianResolvent c A) =
      SchwartzMap.laplacianResolvent c (schwartzDiv A) := by
  simp only [schwartzDiv, sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laplacianResolvent_postcompCLM hc, laplacianResolvent_lineDerivOp hc]

private lemma fourier_ofReal_laplacianResolvent {c : ℝ} (hc : 0 < c) (f : 𝓢(Vec3, ℝ)) (ξ : Vec3) :
    𝓕 ((SchwartzMap.laplacianResolvent c f).postcompCLM Complex.ofRealCLM) ξ =
      ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) : ℂ) •
        𝓕 (f.postcompCLM Complex.ofRealCLM) ξ := by
  rw [laplacianResolvent_postcompCLM hc Complex.ofRealCLM f,
    SchwartzMap.laplacianResolvent_eq_fourierMultiplierCLM hc,
    SchwartzMap.fourierMultiplierCLM_apply]
  have htg : (fun ζ : Vec3 ↦ ((2 * π) ^ 2 * ‖ζ‖ ^ 2 + c)⁻¹).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (by positivity) hc
  simp [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul]

private lemma ae_ne_zero_vec3 : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
  rw [ae_iff]
  simp

private lemma reCLM_compLpL_ofReal_schwartz (g : 𝓢(Vec3, ℝ)) :
    Complex.reCLM.compLpL 2 (volume : Measure Vec3)
        ((g.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure Vec3)) =
      g.toLp 2 (volume : Measure Vec3) := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL
      ((g.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure Vec3)),
    (g.postcompCLM Complex.ofRealCLM).coeFn_toLp 2 (volume : Measure Vec3),
    g.coeFn_toLp 2 (volume : Measure Vec3)] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.postcompCLM_apply]
  simp

private lemma ofRealCLM_compLpL_schwartz (g : 𝓢(Vec3, ℝ)) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) (g.toLp 2 (volume : Measure Vec3)) =
      (g.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure Vec3) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (g.toLp 2 (volume : Measure Vec3)),
    g.coeFn_toLp 2 (volume : Measure Vec3),
    (g.postcompCLM Complex.ofRealCLM).coeFn_toLp 2 (volume : Measure Vec3)] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.postcompCLM_apply]

/-- As $c_n = (n + 1)^{-1} \to 0$, $c_n (c_n - \Delta)^{-1} f \to 0$ in $L^2(\mathbb{R}^3)$. -/
theorem tendsto_c_mul_laplacianResolvent_toLp (f : 𝓢(Vec3, ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ • SchwartzMap.laplacianResolvent ((n + 1 : ℝ)⁻¹) f).toLp 2
          (volume : Measure Vec3)))
      atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.mpr (by positivity)
  let mFun : ℕ → Vec3 → ℂ := fun n ξ ↦ ((c n / ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n) : ℝ) : ℂ)
  have hm_cont : ∀ n, Continuous (mFun n) := fun n ↦
    Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) fun ξ ↦ by have := hc_pos n; positivity)
  have hm_bound : ∀ n ξ, ‖mFun n ξ‖ ≤ 1 := fun n ξ ↦ by
    have hden : 0 < (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n := by have := hc_pos n; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hc_pos n).le hden.le),
      div_le_one hden]
    linarith [mul_nonneg (sq_nonneg (2 * π)) (sq_nonneg ‖ξ‖)]
  have hm_mem : ∀ n, MemLp (mFun n) (∞ : ℝ≥0∞) (volume : Measure Vec3) := fun n ↦
    memLp_top_of_bound (hm_cont n).aestronglyMeasurable 1 (Eventually.of_forall (hm_bound n))
  let m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Vec3) := fun n ↦ (hm_mem n).toLp (mFun n)
  have hnorm_m : ∀ n, ‖m n‖ ≤ 1 := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(hm_mem n).coeFn_toLp] with ξ hξ
    rw [hξ]; exact hm_bound n ξ
  have hm_tend : ∀ᵐ ξ : Vec3 ∂volume,
      Tendsto (fun n ↦ m n ξ) atTop (𝓝 ((0 : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Vec3)) ξ)) := by
    have hae_m : ∀ᵐ ξ : Vec3 ∂volume, ∀ n, m n ξ = mFun n ξ :=
      ae_all_iff.mpr fun n ↦ (hm_mem n).coeFn_toLp
    filter_upwards [ae_ne_zero_vec3, hae_m, Lp.coeFn_zero ℂ (∞ : ℝ≥0∞) (volume : Measure Vec3)]
      with ξ hξ hmn h0
    rw [h0, Pi.zero_apply]
    simp_rw [hmn]
    have hc_tend : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpos : (2 * π) ^ 2 * ‖ξ‖ ^ 2 ≠ 0 := by
      have h1 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      positivity
    have hreal : Tendsto (fun n ↦ c n / ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n ↦ (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n) atTop
          (𝓝 ((2 * π) ^ 2 * ‖ξ‖ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := (2 * π) ^ 2 * ‖ξ‖ ^ 2)).add hc_tend
      simpa [Pi.div_def] using hc_tend.div hden hpos
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hmult := Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (m := m) (m₀ := 0) (C := 1)
    (Eventually.of_forall hnorm_m) hm_tend ((f.postcompCLM Complex.ofRealCLM).toLp 2 volume)
  rw [Lp.fourierMultiplierCLM_zero, zero_apply] at hmult
  have hre := ((Complex.reCLM.compLpL 2 (volume : Measure Vec3)).continuous.tendsto 0).comp hmult
  rw [map_zero] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hEq : ((c n • SchwartzMap.laplacianResolvent (c n) f).postcompCLM Complex.ofRealCLM).toLp 2
        (volume : Measure Vec3) =
      Lp.fourierMultiplierCLM ℂ (m n) ((f.postcompCLM Complex.ofRealCLM).toLp 2 volume) := by
    refine SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _
      (hm_mem n).coeFn_toLp fun ξ ↦ ?_
    rw [map_smul, FourierTransform.fourier_smul, smul_apply,
      fourier_ofReal_laplacianResolvent (hc_pos n) f ξ]
    simp only [mFun, Complex.real_smul, smul_eq_mul, div_eq_mul_inv]
    push_cast
    ring
  rw [← hEq, reCLM_compLpL_ofReal_schwartz]

/-- As $c_n = (n + 1)^{-1} \to 0$, $-\partial_j \partial_i (c_n - \Delta)^{-1} f$ converges in
$L^2(\mathbb{R}^3)$ to `hessianRealCLM i j f`. -/
theorem tendsto_neg_hessian_laplacianResolvent_toLp (i j : Fin 3) (f : 𝓢(Vec3, ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (∂_{single j (1 : ℝ)}
          (∂_{single i (1 : ℝ)}
            (-SchwartzMap.laplacianResolvent ((n + 1 : ℝ)⁻¹) f))).toLp 2
          (volume : Measure Vec3))
      atTop (𝓝 (hessianRealCLM i j (f.toLp 2 (volume : Measure Vec3)))) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.mpr (by positivity)
  let ei : Vec3 := single i (1 : ℝ)
  let ej : Vec3 := single j (1 : ℝ)
  let mFun : ℕ → Vec3 → ℂ := fun n ξ ↦
    (((2 * π) ^ 2 * (⟪ξ, ei⟫ * ⟪ξ, ej⟫) / ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n) : ℝ) : ℂ)
  have hm_cont : ∀ n, Continuous (mFun n) := fun n ↦
    Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun ξ : Vec3 ↦ (2 * π) ^ 2 * (⟪ξ, ei⟫ * ⟪ξ, ej⟫)).div
        (by fun_prop) fun ξ ↦ by have := hc_pos n; positivity)
  have hm_bound : ∀ n ξ, ‖mFun n ξ‖ ≤ 1 := fun n ξ ↦ by
    have hden : 0 < (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n := by have := hc_pos n; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_one hden, abs_mul,
      abs_of_nonneg (sq_nonneg (2 * π)), abs_mul]
    have hi : |⟪ξ, ei⟫| ≤ ‖ξ‖ := by
      simpa [ei] using abs_real_inner_le_norm ξ ei
    have hj : |⟪ξ, ej⟫| ≤ ‖ξ‖ := by
      simpa [ej] using abs_real_inner_le_norm ξ ej
    have hmul : |⟪ξ, ei⟫| * |⟪ξ, ej⟫| ≤ ‖ξ‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    have h1 : (2 * π) ^ 2 * (|⟪ξ, ei⟫| * |⟪ξ, ej⟫|) ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
    linarith [hc_pos n]
  have hm_mem : ∀ n, MemLp (mFun n) (∞ : ℝ≥0∞) (volume : Measure Vec3) := fun n ↦
    memLp_top_of_bound (hm_cont n).aestronglyMeasurable 1 (Eventually.of_forall (hm_bound n))
  let m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure Vec3) := fun n ↦ (hm_mem n).toLp (mFun n)
  have hnorm_m : ∀ n, ‖m n‖ ≤ 1 := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(hm_mem n).coeFn_toLp] with ξ hξ
    rw [hξ]; exact hm_bound n ξ
  have hm_tend : ∀ᵐ ξ : Vec3 ∂volume,
      Tendsto (fun n ↦ m n ξ) atTop (𝓝 (TauCeti.hessianSymbolLp ei ej ξ)) := by
    have hae_m : ∀ᵐ ξ : Vec3 ∂volume, ∀ n, m n ξ = mFun n ξ :=
      ae_all_iff.mpr fun n ↦ (hm_mem n).coeFn_toLp
    filter_upwards [ae_ne_zero_vec3, hae_m, TauCeti.coeFn_hessianSymbolLp ei ej]
      with ξ hξ hmn hhess
    rw [hhess, TauCeti.hessianSymbol_apply]
    simp_rw [hmn]
    have hc_tend : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpi : (2 * π) ^ 2 ≠ 0 := by positivity
    have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hden_ne : (2 * π) ^ 2 * ‖ξ‖ ^ 2 ≠ 0 := mul_ne_zero hpi hnorm_ne
    have hreal : Tendsto
        (fun n ↦ (2 * π) ^ 2 * (⟪ξ, ei⟫ * ⟪ξ, ej⟫) / ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n))
        atTop (𝓝 (⟪ξ, ei⟫ * ⟪ξ, ej⟫ / ‖ξ‖ ^ 2)) := by
      have hden : Tendsto (fun n ↦ (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c n) atTop
          (𝓝 ((2 * π) ^ 2 * ‖ξ‖ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := (2 * π) ^ 2 * ‖ξ‖ ^ 2)).add hc_tend
      have hdiv := (tendsto_const_nhds (x := (2 * π) ^ 2 * (⟪ξ, ei⟫ * ⟪ξ, ej⟫))).div hden hden_ne
      simpa [Pi.div_def, mul_div_mul_left _ _ hpi] using hdiv
    simpa only [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (⟪ξ, ei⟫ * ⟪ξ, ej⟫ / ‖ξ‖ ^ 2)).comp hreal
  have hmult := Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (m := m)
    (m₀ := TauCeti.hessianSymbolLp ei ej) (C := 1) (Eventually.of_forall hnorm_m) hm_tend
    ((f.postcompCLM Complex.ofRealCLM).toLp 2 volume)
  have hre := ((Complex.reCLM.compLpL 2 (volume : Measure Vec3)).continuous.tendsto _).comp hmult
  have hlim : Complex.reCLM.compLpL 2 (volume : Measure Vec3)
        (Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp ei ej)
          ((f.postcompCLM Complex.ofRealCLM).toLp 2 volume)) =
      hessianRealCLM i j (f.toLp 2 (volume : Measure Vec3)) := by
    rw [hessianRealCLM_def]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ofRealCLM_compLpL_schwartz]
    rfl
  rw [hlim] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hEq : ((∂_{ej} (∂_{ei} (-SchwartzMap.laplacianResolvent (c n) f))).postcompCLM
        Complex.ofRealCLM).toLp 2 (volume : Measure Vec3) =
      Lp.fourierMultiplierCLM ℂ (m n) ((f.postcompCLM Complex.ofRealCLM).toLp 2 volume) := by
    refine SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _
      (hm_mem n).coeFn_toLp fun ξ ↦ ?_
    rw [← TauCeti.lineDerivOp_postcompCLM, ← TauCeti.lineDerivOp_postcompCLM, map_neg,
      SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, FourierTransform.fourier_neg,
      neg_apply, fourier_ofReal_laplacianResolvent (hc_pos n) f ξ]
    simp only [mFun, Complex.real_smul, smul_eq_mul, div_eq_mul_inv]
    push_cast
    ring
  rw [← hEq, reCLM_compLpL_ofReal_schwartz]

end IncompressibleNavierStokes

end
