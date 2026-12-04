/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Smooth Gauss–Green Divergence Theorem and Uniform Radial Trace Bounds

This module proves the Gauss–Green divergence theorem on general bounded `C²` domains
`Ω₀ ⊆ WithLp 2 (ℝ × E)` via local boundary graph flattening and shear cancellation, derives a
quantitative uniform radial trace inequality on star-shaped bounded `C²` Lipschitz domains, and
specializes both results to smooth bounded convex domains `Ω₀ = {x | ψ x < 0}` satisfying
`B(0, r) ⊆ Ω₀ ⊆ B(0, R)`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.HasC2BoundaryNormal`: a bounded open set `Ω₀ ⊆ WithLp 2 (ℝ × E)` equipped with a
  measurable outward unit normal field `ν` admitting local `C²` Lipschitz boundary graph charts
  around every boundary point.

## Main results

* `PaperLib.setIntegral_normalHalfSpace_trace_fderiv`: divergence theorem on the open right
  half-space `normalHalfSpace a` for compactly supported `C¹` vector fields.
* `PaperLib.setIntegral_trace_fderiv_eq_zero_of_tsupport_subset`: vanishing of the integral of the
  divergence for compactly supported `C¹` vector fields supported inside an open set.
* `PaperLib.trace_fderiv_shear_eq`: pointwise shear cancellation `div Wtilde z = div U (Φ⁻¹ z)` in
  graph-flattened coordinates.
* `PaperLib.setIntegral_trace_fderiv_eq_frontier_chart`: single-chart Gauss–Green divergence
  identity on an open set for a `C¹` vector field supported inside a `C²` boundary graph cylinder.
* `PaperLib.HasC2BoundaryNormal.norm_normal_eq_one`,
  `PaperLib.HasC2BoundaryNormal.frontier_euclideanHausdorffMeasure_lt_top`: unit-norm and finite
  boundary Hausdorff measure properties for `HasC2BoundaryNormal`.
* `PaperLib.HasC2BoundaryNormal.integral_trace_fderiv_eq_frontier_on`,
  `PaperLib.HasC2BoundaryNormal.integral_trace_fderiv_eq_frontier`: smooth Gauss–Green divergence
  theorem on general bounded `C²` domains for `C¹` vector fields on a neighborhood of `closure Ω₀`
  (without convexity or ball-inclusion hypotheses).
* `PaperLib.HasC2BoundaryNormal.norm_frontierTrace_sq_le`: uniform radial trace inequality on
  star-shaped bounded `C²` Lipschitz domains.
* `PaperLib.HasC2BoundaryNormal.of_isSmoothConvexDomain`,
  `PaperLib.integral_trace_fderiv_eq_frontier_of_isSmoothConvexDomain`,
  `PaperLib.norm_frontierTrace_sq_le_of_isSmoothConvexDomain`: specializations to smooth bounded
  convex domains `IsSmoothConvexDomain Ω₀ ψ r R`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, Vol. 19,
  American Mathematical Society, 2010, Appendix C.1–C.2. DOI: `10.1090/gsm/019`.
* H. Federer, *Geometric Measure Theory*, Springer, 1996. DOI: `10.1007/978-3-642-62010-2`.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011, Ch. 1.
  DOI: `10.1137/1.9781611972030`.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013. DOI: `10.1017/cbo9781139003858`.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter TopologicalSpace ContinuousLinearMap
open TauCeti
open scoped ENNReal NNReal Topology Gradient ContDiff Manifold Distributions
open scoped InnerProductSpace

namespace PaperLib

/-- A measurable function bounded in norm on a measurable set of finite measure is integrable on
that set. -/
private lemma integrableOn_of_bound_of_measure_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} {M : ℝ}
    (hs : MeasurableSet s) (hfin : μ s < (∞ : ℝ≥0∞)) (hf : Measurable f)
    (hbd : ∀ x ∈ s, ‖f x‖ ≤ M) :
    IntegrableOn f s μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ ∫⁻ _ in s, ENNReal.ofReal (max M 0) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hbd x hx).trans (le_max_left _ _))
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-! ### Half-space divergence and pointwise shear cancellation -/

section GaussGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Trace of the Fréchet derivative of a differentiable vector field in an orthonormal basis. -/
private lemma trace_fderiv_eq_sum_orthonormalBasis
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X) {V : X → X} {x : X}
    (hV : DifferentiableAt ℝ V x) :
    LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) =
      ∑ i, fderiv ℝ (fun y ↦ ⟪V y, b i⟫_ℝ) x (b i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : HasFDerivAt (fun y ↦ ⟪V y, b i⟫_ℝ) ((innerSL ℝ (b i)).comp (fderiv ℝ V x)) x := by
    have hfn : (fun y ↦ ⟪V y, b i⟫_ℝ) = (innerSL ℝ (b i)) ∘ V := by
      funext y; simp [real_inner_comm]
    rw [hfn]
    exact (innerSL ℝ (b i)).hasFDerivAt.comp x hV.hasFDerivAt
  rw [hd.fderiv]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Decomposition of the divergence of a differentiable vector field on `WithLp 2 (ℝ × E)` into its
first coordinate and tangential orthonormal basis derivatives. -/
private lemma trace_fderiv_withLp_prod
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {w₀ : WithLp 2 (ℝ × E)}
    (hF : DifferentiableAt ℝ F w₀) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ F w₀ : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      fderiv ℝ (fun w ↦ (F w).fst) w₀ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) +
        ∑ m : Fin (finrank ℝ E),
          fderiv ℝ (fun w ↦ ⟪(F w).snd, stdOrthonormalBasis ℝ E m⟫_ℝ) w₀
            (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E m)) := by
  set bE := stdOrthonormalBasis ℝ E
  let b0 : OrthonormalBasis (Unit ⊕ Fin (finrank ℝ E)) ℝ (WithLp 2 (ℝ × E)) :=
    (OrthonormalBasis.singleton Unit ℝ).prod bE
  rw [trace_fderiv_eq_sum_orthonormalBasis b0 hF, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton]
  congr 1
  · have hb0 : b0 (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
      simp [b0, OrthonormalBasis.prod_apply]
    rw [hb0]
    have hfn : (fun w ↦ ⟪F w, WithLp.toLp 2 ((1 : ℝ), (0 : E))⟫_ℝ) = (fun w ↦ (F w).fst) := by
      funext w
      rw [WithLp.prod_inner_apply]
      simp [RCLike.inner_apply]
    rw [hfn]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbm : b0 (Sum.inr m) = WithLp.toLp 2 ((0 : ℝ), bE m) := by
      simp [b0, OrthonormalBasis.prod_apply]
    rw [hbm]
    have hfn : (fun w ↦ ⟪F w, WithLp.toLp 2 ((0 : ℝ), bE m)⟫_ℝ) =
        (fun w ↦ ⟪(F w).snd, bE m⟫_ℝ) := by
      funext w
      rw [WithLp.prod_inner_apply]
      simp [RCLike.inner_apply]
    rw [hfn]

/-- **Half-space divergence theorem** on `normalHalfSpace a = {(t, y) | a < t}` for a compactly
supported `C¹` vector field. -/
theorem setIntegral_normalHalfSpace_trace_fderiv (a : ℝ)
    {W : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hW_cd : ContDiff ℝ 1 W) (hW_cpt : HasCompactSupport W) :
    ∫ z in (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ W z : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      -(∫ y : E, (W (WithLp.toLp 2 (a, y))).fst) := by
  let X := WithLp 2 (ℝ × E)
  set bE := stdOrthonormalBasis ℝ E
  let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hfst_cd : ContDiff ℝ 1 (fun w ↦ (W w).fst) := fstL.contDiff.comp hW_cd
  have hfst_cpt : HasCompactSupport (fun w ↦ (W w).fst) :=
    hW_cpt.comp_left (g := fun w : X ↦ w.fst) rfl
  have hfst_int : IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (W w).fst) z (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
      (normalHalfSpace (E := E) a : Set X) volume :=
    ((((hfst_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hfst_cpt.fderiv_apply (𝕜 := ℝ) _)).integrableOn)
  have htan_cd : ∀ m : Fin (finrank ℝ E), ContDiff ℝ 1 (fun w ↦ ⟪(W w).snd, bE m⟫_ℝ) := fun m ↦ by
    let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
    exact (sndL.contDiff.comp hW_cd).inner ℝ contDiff_const
  have htan_cpt : ∀ m : Fin (finrank ℝ E), HasCompactSupport (fun w ↦ ⟪(W w).snd, bE m⟫_ℝ) :=
    fun m ↦ hW_cpt.comp_left (g := fun w : X ↦ ⟪w.snd, bE m⟫_ℝ) (by simp)
  have htan_int : ∀ m : Fin (finrank ℝ E), IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ ⟪(W w).snd, bE m⟫_ℝ) z (WithLp.toLp 2 ((0 : ℝ), bE m)))
      (normalHalfSpace (E := E) a : Set X) volume := fun m ↦
    ((((htan_cd m).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((htan_cpt m).fderiv_apply (𝕜 := ℝ) _)).integrableOn
  simp_rw [fun z ↦ trace_fderiv_withLp_prod (hW_cd.differentiable one_ne_zero z)]
  rw [integral_add hfst_int (integrable_finsetSum _ fun m _ ↦ htan_int m),
    integral_finsetSum _ fun m _ ↦ htan_int m]
  have hzero_tan : ∀ m : Fin (finrank ℝ E),
      ∫ z in (normalHalfSpace (E := E) a : Set X),
        fderiv ℝ (fun w ↦ ⟪(W w).snd, bE m⟫_ℝ) z (WithLp.toLp 2 ((0 : ℝ), bE m)) = 0 := fun m ↦ by
    rw [setIntegral_normalHalfSpace_fderiv_apply (htan_cd m) (htan_cpt m) a
      (WithLp.toLp 2 ((0 : ℝ), bE m))]
    simp
  rw [Finset.sum_eq_zero fun m _ ↦ hzero_tan m, add_zero,
    setIntegral_normalHalfSpace_fderiv_apply hfst_cd hfst_cpt a (WithLp.toLp 2 ((1 : ℝ), (0 : E)))]
  simp

/-- Divergence of a compactly supported `C¹` vector field supported inside an open set `Ω₀`
integrates to `0`. -/
theorem setIntegral_trace_fderiv_eq_zero_of_tsupport_subset
    {Ω₀ : Set (WithLp 2 (ℝ × E))} {V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hV_cd : ContDiff ℝ 1 V) (hV_cpt : HasCompactSupport V) (hV_sub : tsupport V ⊆ Ω₀) :
    ∫ x in Ω₀,
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ V x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) = 0 := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨R, hR⟩ := hV_cpt.isCompact.isBounded.subset_ball (0 : X)
  let a : ℝ := -max R 0 - 1
  have hsub_half : tsupport V ⊆ (normalHalfSpace (E := E) a : Set X) := by
    intro z hz
    have hzn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
    have hfst_le : |z.fst| ≤ ‖z‖ := by
      have hsq : z.fst ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have : ‖z.fst‖ ^ 2 = z.fst ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ‖z.snd‖]
      have h1 : |z.fst| ^ 2 ≤ ‖z‖ ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg z.fst, norm_nonneg z]
    rw [SetLike.mem_coe, mem_normalHalfSpace]
    have hneg : -‖z‖ ≤ z.fst := (abs_le.1 hfst_le).1
    linarith [le_max_left R 0]
  have hzero_out : ∀ z ∉ tsupport V,
      LinearMap.trace ℝ X (fderiv ℝ V z : X →ₗ[ℝ] X) = 0 := by
    intro z hz
    have hV0 : V =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport V).isOpen_compl.mem_nhds hz)
        fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
    have hfd0 : fderiv ℝ (0 : X → X) z = 0 := fderiv_const_apply 0
    rw [hV0.fderiv_eq, hfd0]; simp
  have h1 : ∫ x in Ω₀, LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) =
      ∫ x, LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hzero_out x fun hm ↦ hx (hV_sub hm)
  have h2 : ∫ z in (normalHalfSpace (E := E) a : Set X),
        LinearMap.trace ℝ X (fderiv ℝ V z : X →ₗ[ℝ] X) =
      ∫ z, LinearMap.trace ℝ X (fderiv ℝ V z : X →ₗ[ℝ] X) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      hzero_out z fun hm ↦ hz (hsub_half hm)
  rw [h1, ← h2, setIntegral_normalHalfSpace_trace_fderiv a hV_cd hV_cpt]
  have hbdry0 : ∀ y : E, (V (WithLp.toLp 2 (a, y))).fst = 0 := by
    intro y
    have hnot : WithLp.toLp 2 (a, y) ∉ tsupport V := fun hm ↦ by
      have hlt : a < (WithLp.toLp 2 (a, y)).fst := (mem_normalHalfSpace a _).1 (hsub_half hm)
      simp at hlt
    rw [image_eq_zero_of_notMem_tsupport hnot]
    rfl
  simp [hbdry0]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pointwise shear cancellation**: for the sheared vector field `Wtilde`,
`div Wtilde z = div U (Φ_inv z)` at every point `z`. -/
theorem trace_fderiv_shear_eq
    {φ : E → ℝ} {b : ℝ} (hφ_cont : Continuous φ) (hφ_cd : ContDiffOn ℝ 1 φ (Metric.ball 0 b))
    {U : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hU_cd : ContDiff ℝ 1 U)
    (hK_snd : IsCompact ((fun z : WithLp 2 (ℝ × E) ↦ z.snd) '' tsupport U))
    (hK_snd_sub : (fun z : WithLp 2 (ℝ × E) ↦ z.snd) '' tsupport U ⊆ Metric.ball 0 b)
    (Wtilde : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (hW_def : ∀ z, Wtilde z = WithLp.toLp 2
      ((U ((graphFlattening φ hφ_cont).symm z)).fst -
        ⟪(U ((graphFlattening φ hφ_cont).symm z)).snd, gradient φ z.snd⟫_ℝ,
        (U ((graphFlattening φ hφ_cont).symm z)).snd))
    (hW_cd : ContDiff ℝ 1 Wtilde) (z : WithLp 2 (ℝ × E)) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ Wtilde z : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ U ((graphFlattening φ hφ_cont).symm z) :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := by
  let X := WithLp 2 (ℝ × E)
  let Φ_inv : X → X := (graphFlattening φ hφ_cont).symm
  have hΦ_inv_eq : ∀ w : X, Φ_inv w = WithLp.toLp 2 (w.fst + φ w.snd, w.snd) :=
    fun w ↦ graphFlattening_symm_apply φ hφ_cont w
  by_cases hz : z.snd ∈ (fun w : X ↦ w.snd) '' tsupport U
  · have hball : Metric.ball (0 : E) b ∈ 𝓝 z.snd := Metric.isOpen_ball.mem_nhds (hK_snd_sub hz)
    have hφ_diff : DifferentiableAt ℝ φ z.snd :=
      (hφ_cd.contDiffAt hball).differentiableAt one_ne_zero
    set bE := stdOrthonormalBasis ℝ E
    let e₀ : X := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    rw [trace_fderiv_withLp_prod (hW_cd.differentiable one_ne_zero z),
      trace_fderiv_withLp_prod (hU_cd.differentiable one_ne_zero (Φ_inv z))]
    have hfst_deriv : fderiv ℝ (fun w ↦ (Wtilde w).fst) z e₀ =
        fderiv ℝ (fun w ↦ (U w).fst) (Φ_inv z) e₀ -
          ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, gradient φ z.snd⟫_ℝ := by
      have hline : ∀ t : ℝ, (Wtilde (z + t • e₀)).fst =
          (U (Φ_inv z + t • e₀)).fst - ⟪(U (Φ_inv z + t • e₀)).snd, gradient φ z.snd⟫_ℝ := by
        intro t
        have hadd_fst : (z + t • e₀).fst = z.fst + t := by
          change z.fst + t * (1 : ℝ) = z.fst + t; ring
        have hadd_snd : (z + t • e₀).snd = z.snd := by
          change z.snd + t • (0 : E) = z.snd; simp
        have hpt : Φ_inv (z + t • e₀) = Φ_inv z + t • e₀ := by
          rw [hΦ_inv_eq, hΦ_inv_eq]
          apply WithLp.ofLp_injective; apply Prod.ext
          · change (z + t • e₀).fst + φ (z + t • e₀).snd = (z.fst + φ z.snd) + t * 1
            rw [hadd_fst, hadd_snd]; ring
          · change (z + t • e₀).snd = z.snd + t • (0 : E)
            rw [hadd_snd]; simp
        rw [hW_def]
        change (U (Φ_inv (z + t • e₀))).fst -
            ⟪(U (Φ_inv (z + t • e₀))).snd, gradient φ (z + t • e₀).snd⟫_ℝ = _
        rw [hpt, hadd_snd]
      let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
      let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
      have hd1 : HasDerivAt (fun t : ℝ ↦ (Wtilde (z + t • e₀)).fst)
          (fderiv ℝ (fun w ↦ (Wtilde w).fst) z e₀) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + t • e₀) e₀ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
        have hf1 : DifferentiableAt ℝ (fun w ↦ (Wtilde w).fst) z :=
          fstL.differentiableAt.comp z (hW_cd.differentiable one_ne_zero z)
        have h2 : HasFDerivAt (fun w ↦ (Wtilde w).fst)
            (fderiv ℝ (fun w ↦ (Wtilde w).fst) z) (z + (0 : ℝ) • e₀) := by
          simpa using hf1.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have hd2 : HasDerivAt (fun t : ℝ ↦
          (U (Φ_inv z + t • e₀)).fst - ⟪(U (Φ_inv z + t • e₀)).snd, gradient φ z.snd⟫_ℝ)
          (fderiv ℝ (fun w ↦ (U w).fst) (Φ_inv z) e₀ -
            ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, gradient φ z.snd⟫_ℝ) 0 := by
        have hray : HasDerivAt (fun t : ℝ ↦ Φ_inv z + t • e₀) e₀ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add (Φ_inv z)
        have hUray : HasDerivAt (fun t : ℝ ↦ U (Φ_inv z + t • e₀))
            (fderiv ℝ U (Φ_inv z) e₀) 0 := by
          have h2 : HasFDerivAt U (fderiv ℝ U (Φ_inv z)) (Φ_inv z + (0 : ℝ) • e₀) := by
            simpa using (hU_cd.differentiable one_ne_zero (Φ_inv z)).hasFDerivAt
          exact h2.comp_hasDerivAt 0 hray
        have hfst_U : HasFDerivAt (fun w ↦ (U w).fst)
            (fstL.comp (fderiv ℝ U (Φ_inv z))) (Φ_inv z) :=
          fstL.hasFDerivAt.comp (Φ_inv z)
            (hU_cd.differentiable one_ne_zero (Φ_inv z)).hasFDerivAt
        have ha1 : HasDerivAt (fun t : ℝ ↦ (U (Φ_inv z + t • e₀)).fst)
            (fderiv ℝ (fun w ↦ (U w).fst) (Φ_inv z) e₀) 0 := by
          rw [hfst_U.fderiv]
          exact fstL.hasFDerivAt.comp_hasDerivAt 0 hUray
        have ha2 : HasDerivAt (fun t : ℝ ↦ ⟪(U (Φ_inv z + t • e₀)).snd, gradient φ z.snd⟫_ℝ)
            ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, gradient φ z.snd⟫_ℝ 0 := by
          let L : X →L[ℝ] ℝ := (innerSL ℝ (gradient φ z.snd)).comp sndL
          have h3 := (L.hasFDerivAt (x := U (Φ_inv z + (0 : ℝ) • e₀))).comp_hasDerivAt 0 hUray
          exact (h3.congr_of_eventuallyEq (.of_forall fun t ↦ real_inner_comm _ _)).congr_deriv
            (real_inner_comm _ _)
        exact ha1.sub ha2
      exact hd1.unique (hd2.congr_of_eventuallyEq (.of_forall hline))
    have hsnd_deriv : ∀ m : Fin (finrank ℝ E),
        fderiv ℝ (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ) z (WithLp.toLp 2 ((0 : ℝ), bE m)) =
          fderiv ℝ (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) (Φ_inv z) (WithLp.toLp 2 ((0 : ℝ), bE m)) +
            ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, bE m⟫_ℝ * ⟪gradient φ z.snd, bE m⟫_ℝ := by
      intro m
      let vm : X := WithLp.toLp 2 ((0 : ℝ), bE m)
      let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
      have hline : ∀ t : ℝ, ⟪(Wtilde (z + t • vm)).snd, bE m⟫_ℝ =
          ⟪(U (Φ_inv (z + t • vm))).snd, bE m⟫_ℝ := fun t ↦ by rw [hW_def]; rfl
      have hΦ_line : HasDerivAt (fun t : ℝ ↦ Φ_inv (z + t • vm))
          (vm + ⟪gradient φ z.snd, bE m⟫_ℝ • e₀) 0 := by
        have hφ_line : HasDerivAt (fun t : ℝ ↦ φ (z.snd + t • bE m))
            ⟪gradient φ z.snd, bE m⟫_ℝ 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ z.snd + t • bE m) (bE m) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bE m)).const_add z.snd
          have h2 : HasFDerivAt φ (fderiv ℝ φ z.snd) (z.snd + (0 : ℝ) • bE m) := by
            simpa using hφ_diff.hasFDerivAt
          have h3 := h2.comp_hasDerivAt 0 h1
          have hfg : fderiv ℝ φ z.snd (bE m) = ⟪gradient φ z.snd, bE m⟫_ℝ :=
            (inner_gradient_left (f := φ) (x := z.snd) (y := bE m)).symm
          rwa [hfg] at h3
        have hfeq : (fun t : ℝ ↦ Φ_inv (z + t • vm)) =
            fun t ↦ (WithLp.toLp 2 ((0 : ℝ), z.snd) + t • vm) +
              (z.fst + φ (z.snd + t • bE m)) • e₀ := by
          funext t
          rw [hΦ_inv_eq]
          have hf1 : (z + t • vm).fst = z.fst := by
            change z.fst + t * (0 : ℝ) = z.fst; ring
          have hf2 : (z + t • vm).snd = z.snd + t • bE m := rfl
          apply WithLp.ofLp_injective; apply Prod.ext
          · change (z + t • vm).fst + φ (z + t • vm).snd =
              (0 + t * 0) + (z.fst + φ (z.snd + t • bE m)) * 1
            rw [hf1, hf2]; ring
          · change (z + t • vm).snd = (z.snd + t • bE m) + (z.fst + φ (z.snd + t • bE m)) • (0 : E)
            rw [hf2]; simp
        rw [hfeq]
        have hpart1 : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), z.snd) + t • vm) vm 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vm).const_add
            (WithLp.toLp 2 ((0 : ℝ), z.snd))
        have hpart2 : HasDerivAt (fun t : ℝ ↦ (z.fst + φ (z.snd + t • bE m)) • e₀)
            (⟪gradient φ z.snd, bE m⟫_ℝ • e₀) 0 :=
          (hφ_line.const_add z.fst).smul_const e₀
        exact hpart1.add hpart2
      have hcomp_Um : HasDerivAt (fun t : ℝ ↦ ⟪(U (Φ_inv (z + t • vm))).snd, bE m⟫_ℝ)
          (fderiv ℝ (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) (Φ_inv z)
            (vm + ⟪gradient φ z.snd, bE m⟫_ℝ • e₀)) 0 := by
        have hfU : DifferentiableAt ℝ (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) (Φ_inv z) := by
          have hlin : (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) =
              fun w ↦ ((innerSL ℝ (bE m)).comp sndL) (U w) := by
            funext w; exact real_inner_comm _ _
          rw [hlin]
          exact ((innerSL ℝ (bE m)).comp sndL).differentiableAt.comp _
            (hU_cd.differentiable one_ne_zero (Φ_inv z))
        have h2 : HasFDerivAt (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ)
            (fderiv ℝ (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) (Φ_inv z)) (Φ_inv (z + (0 : ℝ) • vm)) := by
          simpa using hfU.hasFDerivAt
        exact h2.comp_hasDerivAt 0 hΦ_line
      have hd_lhs : HasDerivAt (fun t : ℝ ↦ ⟪(Wtilde (z + t • vm)).snd, bE m⟫_ℝ)
          (fderiv ℝ (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ) z vm) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + t • vm) vm 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vm).const_add z
        have hfW : DifferentiableAt ℝ (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ) z := by
          have hlin : (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ) =
              fun w ↦ ((innerSL ℝ (bE m)).comp sndL) (Wtilde w) := by
            funext w; exact real_inner_comm _ _
          rw [hlin]
          exact ((innerSL ℝ (bE m)).comp sndL).differentiableAt.comp _
            (hW_cd.differentiable one_ne_zero z)
        have h2 : HasFDerivAt (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ)
            (fderiv ℝ (fun w ↦ ⟪(Wtilde w).snd, bE m⟫_ℝ) z) (z + (0 : ℝ) • vm) := by
          simpa using hfW.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have heq := hd_lhs.unique (hcomp_Um.congr_of_eventuallyEq (.of_forall hline))
      rw [heq, map_add, map_smul, smul_eq_mul]
      congr 1
      have hfd : fderiv ℝ (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) (Φ_inv z) e₀ =
          ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, bE m⟫_ℝ := by
        have hlin : HasFDerivAt (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ)
            (((innerSL ℝ (bE m)).comp sndL).comp (fderiv ℝ U (Φ_inv z))) (Φ_inv z) := by
          have heqf : (fun w ↦ ⟪(U w).snd, bE m⟫_ℝ) =
              ((innerSL ℝ (bE m)).comp sndL) ∘ U := by
            funext w; exact real_inner_comm _ _
          rw [heqf]
          exact ((innerSL ℝ (bE m)).comp sndL).hasFDerivAt.comp (Φ_inv z)
            (hU_cd.differentiable one_ne_zero (Φ_inv z)).hasFDerivAt
        rw [hlin.fderiv]
        exact real_inner_comm _ _
      rw [hfd, mul_comm]
    rw [hfst_deriv]
    have hsum_snd : ∑ m : Fin (finrank ℝ E),
        fderiv ℝ (fun w ↦ ⟪(Wtilde w).snd, stdOrthonormalBasis ℝ E m⟫_ℝ) z
          (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E m)) =
        ∑ m : Fin (finrank ℝ E),
          (fderiv ℝ (fun w ↦ ⟪(U w).snd, stdOrthonormalBasis ℝ E m⟫_ℝ) (Φ_inv z)
            (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E m)) +
            ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, bE m⟫_ℝ * ⟪gradient φ z.snd, bE m⟫_ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ hsnd_deriv m
    rw [hsum_snd, Finset.sum_add_distrib]
    have hparseval : ∑ m : Fin (finrank ℝ E),
        ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, bE m⟫_ℝ * ⟪gradient φ z.snd, bE m⟫_ℝ =
        ⟪(fderiv ℝ U (Φ_inv z) e₀).snd, gradient φ z.snd⟫_ℝ := by
      conv_rhs => rw [← bE.sum_repr' (gradient φ z.snd), inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (bE m),
        real_inner_comm (gradient φ z.snd) (bE m)]
      ring
    rw [hparseval]
    ring
  · have hopen : IsOpen (((fun w : X ↦ w.snd) '' tsupport U)ᶜ) := hK_snd.isClosed.isOpen_compl
    have hW0 : Wtilde =ᶠ[𝓝 z] 0 := by
      filter_upwards [(hopen.preimage (by fun_prop : Continuous fun w : X ↦ w.snd)).mem_nhds hz]
        with w hw
      have hU0 : U (Φ_inv w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hw ⟨Φ_inv w, hmem, by simp [hΦ_inv_eq]⟩
      rw [hW_def]
      change WithLp.toLp 2 ((U (Φ_inv w)).fst - ⟪(U (Φ_inv w)).snd, gradient φ w.snd⟫_ℝ,
        (U (Φ_inv w)).snd) = 0
      rw [hU0]
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp
    have hU0 : U =ᶠ[𝓝 (Φ_inv z)] 0 := by
      filter_upwards [(hopen.preimage (by fun_prop : Continuous fun w : X ↦ w.snd)).mem_nhds
        (by simpa [hΦ_inv_eq] using hz)] with w hw
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hw ⟨w, hmem, rfl⟩
    have hfd0 : fderiv ℝ (0 : X → X) z = 0 := fderiv_const_apply 0
    have hfd0' : fderiv ℝ (0 : X → X) (Φ_inv z) = 0 := fderiv_const_apply 0
    rw [hW0.fderiv_eq, hU0.fderiv_eq, hfd0, hfd0']

/-! ### Local chart and global smooth Gauss–Green divergence theorem -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On an open set `Ω₀`, any frontier point inside a Lipschitz boundary graph cylinder lies on
the graph `z.fst = φ z.snd`. -/
private lemma eq_normalGraphEmbedding_of_mem_frontier_inter
    {Ω₀ : Set (WithLp 2 (ℝ × E))} (hΩ₀ : IsOpen Ω₀) {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : Ω₀.IsLipschitzChartWith L e φ a b)
    {x : WithLp 2 (ℝ × E)} (hxf : x ∈ frontier Ω₀) (hxC : x ∈ e ⁻¹' normalCylinder a b) :
    e x = normalGraphEmbedding φ (e x).snd := by
  have hφ_cont : Continuous φ := hchart.toIsLipschitzChart.lipschitzWith.continuous
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (e x).fst = (normalGraphEmbedding φ (e x).snd).fst
    rw [normalGraphEmbedding_fst]
    rcases lt_trichotomy (e x).fst (φ (e x).snd) with hlt | heq | hgt
    · exfalso
      let S : Set (WithLp 2 (ℝ × E)) :=
        e ⁻¹' (normalCylinder a b ∩ {w | w.fst < φ w.snd})
      have hS_open : IsOpen S :=
        ((isOpen_normalCylinder a b).inter
          (isOpen_lt (by fun_prop) (hφ_cont.comp (by fun_prop)))).preimage e.continuous
      have hxS : x ∈ S := ⟨hxC, hlt⟩
      obtain ⟨y, hyS, hyΩ⟩ := mem_closure_iff.1 hxf.1 S hS_open hxS
      have hgt_y : φ (e y).snd < (e y).fst :=
        (hchart.toIsLipschitzChart.mem_iff hyS.1).1 hyΩ
      exact (lt_asymm hyS.2 hgt_y).elim
    · exact heq
    · exfalso
      have hxΩ : x ∈ Ω₀ := (hchart.toIsLipschitzChart.mem_iff hxC).2 hgt
      exact hxf.2 (by rwa [hΩ₀.interior_eq])
  · change (e x).snd = (normalGraphEmbedding φ (e x).snd).snd
    rw [normalGraphEmbedding_snd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normalized graph normal `(1 + ‖∇φ y‖²)⁻¹/² (-1, ∇φ y)` has Euclidean norm `1`. -/
private lemma norm_graphNormal_eq_one (v : E) :
    ‖(√(1 + ‖v‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), v)‖ = 1 := by
  have hpos : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hvec : ‖WithLp.toLp 2 ((-1 : ℝ), v)‖ = √(1 + ‖v‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), hvec, inv_mul_cancel₀ hpos.ne']

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every frontier point inside a `C²` chart cylinder where `ν` matches the graph normal has
`‖ν x‖ = 1`. -/
private lemma norm_eq_one_of_mem_frontier_inter
    {Ω₀ : Set (WithLp 2 (ℝ × E))} (hΩ₀ : IsOpen Ω₀) {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : Ω₀.IsLipschitzChartWith L e φ a b)
    {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hφ_normal : ∀ y ∈ Metric.ball 0 b,
      e.linearIsometryEquiv (ν (e.symm (normalGraphEmbedding φ y))) =
        (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y))
    {x : WithLp 2 (ℝ × E)} (hxf : x ∈ frontier Ω₀) (hxC : x ∈ e ⁻¹' normalCylinder a b) :
    ‖ν x‖ = 1 := by
  have hge := eq_normalGraphEmbedding_of_mem_frontier_inter hΩ₀ hchart hxf hxC
  have hyb : (e x).snd ∈ Metric.ball (0 : E) b := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_normalCylinder.1 hxC).2.2
  have hx_eq : x = e.symm (normalGraphEmbedding φ (e x).snd) := by
    rw [← hge, e.symm_apply_apply]
  rw [← e.linearIsometryEquiv.norm_map (ν x), hx_eq, hφ_normal _ hyb]
  exact norm_graphNormal_eq_one (gradient φ (e x).snd)

/-- **Single-chart Gauss–Green divergence identity** on an arbitrary open set `Ω₀`: for any `C²`
Lipschitz boundary graph chart `(e, φ, a, b)` matching a measurable outward normal field `ν`, and
any compactly supported `C¹` vector field `V` supported inside the chart cylinder
`e ⁻¹' normalCylinder a b`, the volume integral of `div V` over `Ω₀` equals the frontier surface
integral of `⟪V, ν⟫`. -/
theorem setIntegral_trace_fderiv_eq_frontier_chart
    {Ω₀ : Set (WithLp 2 (ℝ × E))} (hΩ₀ : IsOpen Ω₀)
    {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hν_meas : Measurable ν)
    {L : ℝ≥0} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : Ω₀.IsLipschitzChartWith L e φ a b)
    (hφ_cd : ContDiffOn ℝ 2 φ (Metric.ball 0 b))
    (hφ_normal : ∀ y ∈ Metric.ball 0 b,
      e.linearIsometryEquiv (ν (e.symm (normalGraphEmbedding φ y))) =
        (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y))
    {V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hV_cd : ContDiff ℝ 1 V) (hV_cpt : HasCompactSupport V)
    (hV_sub : tsupport V ⊆ e ⁻¹' normalCylinder a b) :
    ∫ x in Ω₀,
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ V x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x in frontier Ω₀, ⟪V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] := by
  let X := WithLp 2 (ℝ × E)
  let R_lin : X ≃ₗᵢ[ℝ] X := e.linearIsometryEquiv
  let U : X → X := fun z ↦ R_lin (V (e.symm z))
  have he_symm_cd : ContDiff ℝ 1 (e.symm : X → X) := by
    have hfun : (e.symm : X → X) = fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearMap z +
        e.symm 0 := by
      funext z
      have hm := e.symm.map_vadd (0 : X) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
      exact hm
    rw [hfun]
    exact e.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  have hU_cd : ContDiff ℝ 1 U := R_lin.toContinuousLinearMap.contDiff.comp (hV_cd.comp he_symm_cd)
  have hU_sub : tsupport U ⊆ normalCylinder a b := by
    refine (tsupport_comp_subset (map_zero R_lin) _).trans ?_
    have hts : tsupport (fun z ↦ V (e.symm z)) = e '' tsupport V := by
      have h1 : tsupport (fun z ↦ V (e.symm z)) = e.symm ⁻¹' tsupport V :=
        tsupport_comp_eq_preimage V e.symm.toHomeomorph
      rw [h1]
      ext z
      exact ⟨fun hx ↦ ⟨e.symm z, hx, e.apply_symm_apply z⟩,
        fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx⟩
    rw [hts]
    intro z ⟨x, hx, hzx⟩
    subst hzx
    exact hV_sub hx
  have hU_cpt : HasCompactSupport U := by
    have hK : IsCompact (e '' tsupport V) := hV_cpt.isCompact.image e.continuous
    refine HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ ?_
    have hv : V (e.symm z) ≠ 0 := fun h0 ↦ hz (by simp [U, h0])
    exact ⟨e.symm z, subset_tsupport V hv, e.apply_symm_apply z⟩
  have hφ_cont : Continuous φ := hchart.toIsLipschitzChart.lipschitzWith.continuous
  let Φ_inv : X → X := (graphFlattening φ hφ_cont).symm
  have hΦ_inv_eq : ∀ z : X, Φ_inv z = WithLp.toLp 2 (z.fst + φ z.snd, z.snd) :=
    fun z ↦ graphFlattening_symm_apply φ hφ_cont z
  let Wtilde : X → X := fun z ↦
    WithLp.toLp 2 ((U (Φ_inv z)).fst - ⟪(U (Φ_inv z)).snd, gradient φ z.snd⟫_ℝ, (U (Φ_inv z)).snd)
  have hK_snd : IsCompact ((fun z : X ↦ z.snd) '' tsupport U) :=
    hU_cpt.isCompact.image (by fun_prop)
  have hK_snd_sub : (fun z : X ↦ z.snd) '' tsupport U ⊆ Metric.ball 0 b := by
    rintro y ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]; exact (mem_normalCylinder.1 (hU_sub hz)).2.2
  have hW_cd : ContDiff ℝ 1 Wtilde := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.snd ∈ (fun w : X ↦ w.snd) '' tsupport U
    · have hball : Metric.ball (0 : E) b ∈ 𝓝 z.snd := Metric.isOpen_ball.mem_nhds (hK_snd_sub hz)
      have hφ_at : ContDiffAt ℝ 2 φ z.snd := hφ_cd.contDiffAt hball
      have hgrad_at : ContDiffAt ℝ 1 (gradient φ) z.snd := by
        have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) z.snd :=
          hφ_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
          _ h1
      let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
      let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
      let embL : (ℝ × E) ≃L[ℝ] X := (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv
      have hΦ_at : ContDiffAt ℝ 1 Φ_inv z := by
        have hΦ_eq : Φ_inv = fun w ↦ embL (fstL w + φ (sndL w), sndL w) := by
          funext w; exact hΦ_inv_eq w
        rw [hΦ_eq]
        exact embL.contDiff.contDiffAt.comp _
          ((fstL.contDiff.contDiffAt.add
            ((hφ_at.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp z
              sndL.contDiff.contDiffAt)).prodMk sndL.contDiff.contDiffAt)
      have hUΦ : ContDiffAt ℝ 1 (fun w ↦ U (Φ_inv w)) z := hU_cd.contDiffAt.comp z hΦ_at
      have h1 : ContDiffAt ℝ 1 (fun w ↦ (U (Φ_inv w)).fst) z :=
        fstL.contDiff.contDiffAt.comp _ hUΦ
      have h2 : ContDiffAt ℝ 1 (fun w ↦ (U (Φ_inv w)).snd) z :=
        sndL.contDiff.contDiffAt.comp _ hUΦ
      have h3 : ContDiffAt ℝ 1 (fun w ↦ ⟪(U (Φ_inv w)).snd, gradient φ w.snd⟫_ℝ) z :=
        h2.inner ℝ (hgrad_at.comp z sndL.contDiff.contDiffAt)
      exact embL.contDiff.contDiffAt.comp _ ((h1.sub h3).prodMk h2)
    · have hopen : IsOpen (((fun w : X ↦ w.snd) '' tsupport U)ᶜ) := hK_snd.isClosed.isOpen_compl
      have hnhds : {w : X | w.snd ∉ (fun u : X ↦ u.snd) '' tsupport U} ∈ 𝓝 z :=
        (hopen.preimage (by fun_prop : Continuous fun w : X ↦ w.snd)).mem_nhds hz
      have h0 : Wtilde =ᶠ[𝓝 z] 0 := by
        filter_upwards [hnhds] with w hw
        have hnot : Φ_inv w ∉ tsupport U :=
          fun hmem ↦ hw ⟨Φ_inv w, hmem, by simp [hΦ_inv_eq]⟩
        have hU0 : U (Φ_inv w) = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [Wtilde, hU0]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hW_cpt : HasCompactSupport Wtilde := by
    have hKc : IsCompact ((graphFlattening φ hφ_cont) '' tsupport U) :=
      hU_cpt.isCompact.image (graphFlattening φ hφ_cont).continuous
    refine HasCompactSupport.of_support_subset_isCompact hKc fun z hz ↦ ?_
    have hU_ne : U (Φ_inv z) ≠ 0 := by
      intro h0; apply hz
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp [Wtilde, h0]
    exact ⟨Φ_inv z, subset_tsupport U hU_ne, (graphFlattening φ hφ_cont).apply_symm_apply z⟩
  have hdiv_eq : ∀ z : X,
      LinearMap.trace ℝ X (fderiv ℝ Wtilde z : X →ₗ[ℝ] X) =
        LinearMap.trace ℝ X (fderiv ℝ U (Φ_inv z) : X →ₗ[ℝ] X) :=
    trace_fderiv_shear_eq hφ_cont (hφ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      hU_cd hK_snd hK_snd_sub Wtilde (fun _ ↦ rfl) hW_cd
  -- Divergence of `U` equals divergence of `V ∘ e.symm`.
  have hdiv_UV : ∀ z : X,
      LinearMap.trace ℝ X (fderiv ℝ U z : X →ₗ[ℝ] X) =
        LinearMap.trace ℝ X (fderiv ℝ V (e.symm z) : X →ₗ[ℝ] X) := by
    intro z
    have hfd_U : fderiv ℝ U z =
        R_lin.toContinuousLinearMap.comp
          ((fderiv ℝ V (e.symm z)).comp e.symm.linearIsometryEquiv.toContinuousLinearMap) := by
      have he_fd : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap z := by
        have hfun : (e.symm : X → X) = fun w ↦ e.symm.linearIsometryEquiv.toContinuousLinearMap w +
            e.symm 0 := by
          funext w
          have hm := e.symm.map_vadd (0 : X) w
          rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
          exact hm
        rw [hfun]
        exact e.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (e.symm 0)
      exact (R_lin.toContinuousLinearMap.hasFDerivAt.comp z
        ((hV_cd.differentiable one_ne_zero (e.symm z)).hasFDerivAt.comp z he_fd)).fderiv
    rw [hfd_U]
    have hinv : e.symm.linearIsometryEquiv.toLinearMap ∘ₗ R_lin.toLinearMap = LinearMap.id := by
      ext w
      change e.symm.linearIsometryEquiv (e.linearIsometryEquiv w) = w
      have h1 := e.map_vadd (0 : X) w
      have h2 := e.symm.map_vadd (e 0) (e.linearIsometryEquiv w)
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
      rw [vadd_eq_add, vadd_eq_add, ← h1, e.symm_apply_apply, e.symm_apply_apply, add_zero] at h2
      exact h2.symm
    change LinearMap.trace ℝ X
      (R_lin.toLinearMap.comp ((fderiv ℝ V (e.symm z) : X →ₗ[ℝ] X).comp
        e.symm.linearIsometryEquiv.toLinearMap)) = _
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      hinv, LinearMap.id_comp]
  -- Change variables from `Ω₀` to `normalHalfSpace 0`.
  have hbulk_eq : ∫ x in Ω₀,
        LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) =
      ∫ z in (normalHalfSpace (E := E) 0 : Set X),
        LinearMap.trace ℝ X (fderiv ℝ Wtilde z : X →ₗ[ℝ] X) := by
    let φc : C(E, ℝ) := ⟨φ, hφ_cont⟩
    have hpre_e : e.symm ⁻¹' Ω₀ ∩ normalCylinder a b =
        ((normalEpigraph φc : Opens X) : Set X) ∩ normalCylinder a b := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        have hmem := (hchart.toIsLipschitzChart.mem_iff (x := e.symm z)
          (by simpa [e.apply_symm_apply] using h2)).1 h1
        rw [e.apply_symm_apply] at hmem
        exact ⟨(mem_normalEpigraph φc z).2 hmem, h2⟩
      · rintro ⟨h1, h2⟩
        have hmem : φ (e (e.symm z)).snd < (e (e.symm z)).fst := by
          rw [e.apply_symm_apply]; exact (mem_normalEpigraph φc z).1 h1
        exact ⟨(hchart.toIsLipschitzChart.mem_iff (x := e.symm z)
          (by simpa [e.apply_symm_apply] using h2)).2 hmem, h2⟩
    have h1 : ∫ x in Ω₀, LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) =
        ∫ z in ((normalEpigraph φc : Opens X) : Set X),
          LinearMap.trace ℝ X (fderiv ℝ U z : X →ₗ[ℝ] X) := by
      have hmp : MeasurePreserving e.symm volume volume := by
        have hfun : (e.symm : X → X) = fun w ↦ e.symm.linearIsometryEquiv w + e.symm 0 := by
          funext w
          have hm := e.symm.map_vadd (0 : X) w
          rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
          exact hm
        rw [hfun]
        exact (measurePreserving_add_right volume (e.symm 0)).comp
          e.symm.linearIsometryEquiv.measurePreserving
      rw [← hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding]
      have hcongr : ∀ z : X,
          (e.symm ⁻¹' Ω₀).indicator
            (fun z ↦ LinearMap.trace ℝ X (fderiv ℝ V (e.symm z) : X →ₗ[ℝ] X)) z =
          (((normalEpigraph φc : Opens X) : Set X)).indicator
            (fun z ↦ LinearMap.trace ℝ X (fderiv ℝ U z : X →ₗ[ℝ] X)) z := by
        intro z
        by_cases hz : z ∈ normalCylinder a b
        · have hiff : z ∈ e.symm ⁻¹' Ω₀ ↔
              z ∈ ((normalEpigraph φc : Opens X) : Set X) := by
            have hz_eq := Set.ext_iff.1 hpre_e z
            simp only [Set.mem_inter_iff, hz, and_true] at hz_eq
            exact hz_eq
          by_cases hmem : z ∈ ((normalEpigraph φc : Opens X) : Set X)
          · rw [Set.indicator_of_mem (hiff.2 hmem), Set.indicator_of_mem hmem, hdiv_UV]
          · rw [Set.indicator_of_notMem (mt hiff.1 hmem), Set.indicator_of_notMem hmem]
        · have hnot : z ∉ tsupport U := fun hm ↦ hz (hU_sub hm)
          have hU0 : U =ᶠ[𝓝 z] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport U).isOpen_compl.mem_nhds hnot)
              fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
          have hdiv0 : LinearMap.trace ℝ X (fderiv ℝ U z : X →ₗ[ℝ] X) = 0 := by
            have hfd0 : fderiv ℝ (0 : X → X) z = 0 := fderiv_const_apply 0
            rw [hU0.fderiv_eq, hfd0]; simp
          by_cases h1 : z ∈ e.symm ⁻¹' Ω₀ <;>
            by_cases h2 : z ∈ ((normalEpigraph φc : Opens X) : Set X)
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, ← hdiv_UV z, hdiv0]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, ← hdiv_UV z, hdiv0]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, hdiv0]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [← integral_indicator (hΩ₀.preimage e.symm.continuous).measurableSet,
        ← integral_indicator (normalEpigraph φc).isOpen.measurableSet]
      exact integral_congr_ae (.of_forall hcongr)
    rw [h1]
    have hmpΦ := measurePreserving_graphFlattening_symm φ hφ_cont
    have hpreΦ : Φ_inv ⁻¹' ((normalEpigraph φc : Opens X) : Set X) =
        (normalHalfSpace (E := E) 0 : Set X) := by
      ext z
      simp only [Set.mem_preimage, SetLike.mem_coe, hΦ_inv_eq]
      rw [mem_normalEpigraph, mem_normalHalfSpace]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      change φ z.snd < z.fst + φ z.snd ↔ 0 < z.fst
      exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
    rw [← hmpΦ.setIntegral_preimage_emb (graphFlattening φ hφ_cont).symm.measurableEmbedding
        (fun z ↦ LinearMap.trace ℝ X (fderiv ℝ U z : X →ₗ[ℝ] X))
        ((normalEpigraph φc : Opens X) : Set X),
      show ((graphFlattening φ hφ_cont).symm ⁻¹' ((normalEpigraph φc : Opens X) : Set X)) =
        (normalHalfSpace (E := E) 0 : Set X) from hpreΦ]
    exact setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet
      fun z _ ↦ (hdiv_eq z).symm
  have hhalf : ∫ z in (normalHalfSpace (E := E) 0 : Set X),
        LinearMap.trace ℝ X (fderiv ℝ Wtilde z : X →ₗ[ℝ] X) =
      -(∫ y : E, (Wtilde (WithLp.toLp 2 ((0 : ℝ), y))).fst) :=
    setIntegral_normalHalfSpace_trace_fderiv 0 hW_cd hW_cpt
  -- Match `-∫ Wtilde.fst(0, y)` with the frontier surface integral.
  rw [hbulk_eq, hhalf]
  let g_bdry : X → ℝ := fun x ↦ ⟪V x, ν x⟫_ℝ
  have hg_meas : Measurable g_bdry :=
    continuous_inner.measurable.comp (hV_cd.continuous.measurable.prodMk hν_meas)
  have hS_eq : ∫ x in frontier Ω₀, g_bdry x ∂μHE[finrank ℝ E] =
      ∫ x in frontier Ω₀ ∩ e ⁻¹' normalCylinder a b, g_bdry x ∂μHE[finrank ℝ E] := by
    rw [← integral_indicator isClosed_frontier.measurableSet,
      ← integral_indicator (isClosed_frontier.measurableSet.inter
        ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxf : x ∈ frontier Ω₀
    · by_cases hxC : x ∈ e ⁻¹' normalCylinder a b
      · rw [Set.indicator_of_mem hxf, Set.indicator_of_mem (Set.mem_inter hxf hxC)]
      · have hV0 : V x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxC (hV_sub hm)
        have hnot : x ∉ frontier Ω₀ ∩ e ⁻¹' normalCylinder a b := fun hm ↦ hxC hm.2
        rw [Set.indicator_of_mem hxf, Set.indicator_of_notMem hnot]
        simp [g_bdry, hV0]
    · have hnot : x ∉ frontier Ω₀ ∩ e ⁻¹' normalCylinder a b := fun hm ↦ hxf hm.1
      rw [Set.indicator_of_notMem hxf, Set.indicator_of_notMem hnot]
  have hfin_front : (μHE[finrank ℝ E] : Measure X)
      (frontier Ω₀ ∩ e ⁻¹' normalCylinder a b) < (∞ : ℝ≥0∞) := by
    refine hchart.euclideanHausdorffMeasure_frontier_inter_le.trans_lt ?_
    have hball : normalGraphEmbedding φ ⁻¹' normalCylinder a b ⊆ Metric.ball (0 : E) b :=
      fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using (mem_normalCylinder.1 hz).2.2
    exact ENNReal.mul_lt_top (by finiteness)
      ((measure_mono hball).trans_lt (measure_ball_lt_top (μ := (volume : Measure E))))
  obtain ⟨M, hM⟩ := hV_cpt.exists_bound_of_continuous hV_cd.continuous
  have hg_int : Integrable g_bdry ((μHE[finrank ℝ E] : Measure X).restrict
      (frontier Ω₀ ∩ e ⁻¹' normalCylinder a b)) := by
    refine integrableOn_of_bound_of_measure_lt_top (M := max M 0)
      (isClosed_frontier.measurableSet.inter
        ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet)
      hfin_front hg_meas fun x hx ↦ ?_
    rw [Real.norm_eq_abs]
    calc |⟪V x, ν x⟫_ℝ|
        ≤ ‖V x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
      _ = ‖V x‖ := by
          rw [norm_eq_one_of_mem_frontier_inter hΩ₀ hchart hφ_normal hx.1 hx.2, mul_one]
      _ ≤ M := hM x
      _ ≤ max M 0 := le_max_left _ _
  rw [hS_eq, integral_frontier_inter_eq hchart hg_meas hg_int]
  rw [← integral_neg]
  have hP_sub : normalGraphEmbedding φ ⁻¹' normalCylinder a b ⊆ Metric.ball 0 b := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [normalGraphEmbedding_snd] using (mem_normalCylinder.1 hy).2.2
  have hzero_out : ∀ y ∉ normalGraphEmbedding φ ⁻¹' normalCylinder a b,
      -(Wtilde (WithLp.toLp 2 ((0 : ℝ), y))).fst = 0 := by
    intro y hy
    have hnot : Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)) ∉ tsupport U := by
      intro hm
      have hc : Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)) ∈ normalCylinder a b := hU_sub hm
      apply hy
      have hpt : Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)) = normalGraphEmbedding φ y := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · simp [hΦ_inv_eq]
        · simp [hΦ_inv_eq]
      rwa [hpt] at hc
    have hU0 : U (Φ_inv (WithLp.toLp 2 ((0 : ℝ), y))) = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    simp [Wtilde, hU0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  refine setIntegral_congr_fun
    ((isOpen_normalCylinder a b).preimage
      hchart.toIsLipschitzChart.lipschitzWith.normalGraphEmbedding.continuous).measurableSet
    fun y hy ↦ ?_
  have hyb : y ∈ Metric.ball 0 b := hP_sub hy
  have hpt : Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)) = normalGraphEmbedding φ y := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [hΦ_inv_eq]
    · simp [hΦ_inv_eq]
  have hφ_diff : DifferentiableAt ℝ φ y :=
    (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by norm_num)
  have hφ_jac : chartBoundaryJacobian e φ y = √(1 + ‖gradient φ y‖ ^ 2) := by
    rw [chartBoundaryJacobian_eq_sqrt_of_differentiableAt e hφ_diff]
    have hgn : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ :=
      (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ φ y)
    rw [hgn]
  rw [hφ_jac]
  have hpos : 0 < √(1 + ‖gradient φ y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hnorm_in : ⟪V (e.symm (normalGraphEmbedding φ y)),
      ν (e.symm (normalGraphEmbedding φ y))⟫_ℝ =
      (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ *
        (-(U (normalGraphEmbedding φ y)).fst +
          ⟪(U (normalGraphEmbedding φ y)).snd, gradient φ y⟫_ℝ) := by
    rw [← R_lin.inner_map_map, hφ_normal y hyb, real_inner_smul_right,
      WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ *
      ((-1 : ℝ) * (U (normalGraphEmbedding φ y)).fst +
        ⟪(U (normalGraphEmbedding φ y)).snd, gradient φ y⟫_ℝ) = _
    ring
  rw [show g_bdry (e.symm (normalGraphEmbedding φ y)) =
      ⟪V (e.symm (normalGraphEmbedding φ y)),
        ν (e.symm (normalGraphEmbedding φ y))⟫_ℝ from rfl,
    hnorm_in, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  change -((U (Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)))).fst -
    ⟪(U (Φ_inv (WithLp.toLp 2 ((0 : ℝ), y)))).snd, gradient φ y⟫_ℝ) = _
  rw [hpt]
  ring

/-- A bounded open set `Ω₀ ⊆ WithLp 2 (ℝ × E)` equipped with a measurable outward unit normal
field `ν` admitting local `C²` Lipschitz boundary graph charts around every boundary point. -/
structure HasC2BoundaryNormal (Ω₀ : Set (WithLp 2 (ℝ × E)))
    (ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) : Prop where
  /-- `Ω₀` is open. -/
  isOpen : IsOpen Ω₀
  /-- `Ω₀` is bounded. -/
  isBounded : Bornology.IsBounded Ω₀
  /-- The outward normal vector field `ν` is measurable. -/
  measurable_normal : Measurable ν
  /-- Every boundary point admits a local `C²` Lipschitz boundary graph chart matching `ν`. -/
  exists_chart : ∀ x₀ ∈ frontier Ω₀,
    ∃ (L : ℝ≥0) (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
      e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧
      Ω₀.IsLipschitzChartWith L e φ a b ∧
      ContDiffOn ℝ 2 φ (Metric.ball 0 b) ∧
      (∀ y ∈ Metric.ball 0 b,
        e.linearIsometryEquiv (ν (e.symm (normalGraphEmbedding φ y))) =
          (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y))

omit [BorelSpace E] in
/-- Every frontier point of a bounded `C²` domain with outward normal `ν` satisfies `‖ν x‖ = 1`. -/
theorem HasC2BoundaryNormal.norm_normal_eq_one
    {Ω₀ : Set (WithLp 2 (ℝ × E))} {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (h : HasC2BoundaryNormal Ω₀ ν) {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω₀) :
    ‖ν x‖ = 1 := by
  obtain ⟨L, e, φ, a, b, hex, ha, hb, hchart, -, hφ_normal⟩ := h.exists_chart x hx
  have hxC : x ∈ e ⁻¹' normalCylinder a b := by
    rw [Set.mem_preimage, hex, mem_normalCylinder]
    exact ⟨by simpa using neg_lt_zero.2 ha, by simpa using ha, by simpa using hb⟩
  exact norm_eq_one_of_mem_frontier_inter h.isOpen hchart hφ_normal hx hxC

/-- The frontier of a bounded `C²` domain has finite `μHE[finrank ℝ E]` surface measure. -/
theorem HasC2BoundaryNormal.frontier_euclideanHausdorffMeasure_lt_top
    {Ω₀ : Set (WithLp 2 (ℝ × E))} {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (h : HasC2BoundaryNormal Ω₀ ν) :
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) (frontier Ω₀) < (∞ : ℝ≥0∞) := by
  let X := WithLp 2 (ℝ × E)
  have hchart_ex : ∀ x : frontier Ω₀,
      ∃ (L : ℝ≥0) (e : X ≃ᵃⁱ[ℝ] X) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ Ω₀.IsLipschitzChartWith L e φ a b := by
    intro ⟨x, hx⟩
    obtain ⟨L, e, φ, a, b, hex, ha, hb, hchart, -, -⟩ := h.exists_chart x hx
    exact ⟨L, e, φ, a, b, hex, ha, hb, hchart⟩
  choose L e φ a b hex ha hb hchart using hchart_ex
  have hopen_cyl : ∀ x : frontier Ω₀, IsOpen (e x ⁻¹' normalCylinder (a x) (b x)) :=
    fun x ↦ (isOpen_normalCylinder _ _).preimage (e x).continuous
  have hcov_front : frontier Ω₀ ⊆ ⋃ x : frontier Ω₀,
      e x ⁻¹' normalCylinder (a x) (b x) := fun y hy ↦ by
    refine Set.mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    rw [Set.mem_preimage, hex ⟨y, hy⟩, mem_normalCylinder]
    exact ⟨by simpa using neg_lt_zero.2 (ha ⟨y, hy⟩), by simpa using ha ⟨y, hy⟩,
      by simpa using hb ⟨y, hy⟩⟩
  have hcomp_front : IsCompact (frontier Ω₀) :=
    h.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht_cov⟩ := hcomp_front.elim_finite_subcover
    (fun x : frontier Ω₀ ↦ e x ⁻¹' normalCylinder (a x) (b x)) hopen_cyl hcov_front
  have hsub : frontier Ω₀ ⊆
      ⋃ x ∈ t, frontier Ω₀ ∩ e x ⁻¹' normalCylinder (a x) (b x) := fun y hy ↦ by
    obtain ⟨x, hxt, hyC⟩ := Set.mem_iUnion₂.1 (ht_cov hy)
    exact Set.mem_iUnion₂.2 ⟨x, hxt, hy, hyC⟩
  refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le t _).trans_lt ?_)
  refine ENNReal.sum_lt_top.2 fun x _ ↦
    (hchart x).euclideanHausdorffMeasure_frontier_inter_le.trans_lt ?_
  have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆
      Metric.ball (0 : E) (b x) := fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using (mem_normalCylinder.1 hz).2.2
  exact ENNReal.mul_lt_top (by finiteness)
    ((measure_mono hball).trans_lt (measure_ball_lt_top (μ := (volume : Measure E))))

/-- **Smooth Gauss–Green divergence theorem** on any bounded `C²` domain `(Ω₀, ν)` for a vector
field `V` that is `C¹` on an open neighborhood `U` of `closure Ω₀`. -/
theorem HasC2BoundaryNormal.integral_trace_fderiv_eq_frontier_on
    {Ω₀ : Set (WithLp 2 (ℝ × E))} {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (h : HasC2BoundaryNormal Ω₀ ν)
    {U : Set (WithLp 2 (ℝ × E))} (hU : IsOpen U) (hΩU : closure Ω₀ ⊆ U)
    {V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hV_cd : ContDiffOn ℝ 1 V U) :
    ∫ x in Ω₀,
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ V x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x in frontier Ω₀, ⟪V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] := by
  let X := WithLp 2 (ℝ × E)
  have hchart_ex : ∀ x : frontier Ω₀,
      ∃ (L : ℝ≥0) (e : X ≃ᵃⁱ[ℝ] X) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧
        Ω₀.IsLipschitzChartWith L e φ a b ∧
        ContDiffOn ℝ 2 φ (Metric.ball 0 b) ∧
        (∀ y ∈ Metric.ball 0 b,
          e.linearIsometryEquiv (ν (e.symm (normalGraphEmbedding φ y))) =
            (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y)) := by
    intro ⟨x, hx⟩
    exact h.exists_chart x hx
  choose L e φ a b hex ha hb hchart hφ_cd hφ_norm using hchart_ex
  have hopen_cyl : ∀ x : frontier Ω₀, IsOpen (e x ⁻¹' normalCylinder (a x) (b x)) :=
    fun x ↦ (isOpen_normalCylinder _ _).preimage (e x).continuous
  have hcov_front : frontier Ω₀ ⊆ ⋃ x : frontier Ω₀,
      e x ⁻¹' normalCylinder (a x) (b x) := fun y hy ↦ by
    refine Set.mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    rw [Set.mem_preimage, hex ⟨y, hy⟩, mem_normalCylinder]
    exact ⟨by simpa using neg_lt_zero.2 (ha ⟨y, hy⟩), by simpa using ha ⟨y, hy⟩,
      by simpa using hb ⟨y, hy⟩⟩
  have hcomp_closure : IsCompact (closure Ω₀) := h.isBounded.isCompact_closure
  have hcomp_front : IsCompact (frontier Ω₀) :=
    hcomp_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht_cov⟩ := hcomp_front.elim_finite_subcover
    (fun x : frontier Ω₀ ↦ e x ⁻¹' normalCylinder (a x) (b x)) hopen_cyl hcov_front
  -- Build a `C^∞` partition of unity subordinate to `{Ω₀} ∪ {e x ⁻¹' normalCylinder ∩ U}`.
  let W_cov : Option t → Set X := fun i ↦
    i.elim Ω₀ fun x ↦ e x.1 ⁻¹' normalCylinder (a x.1) (b x.1) ∩ U
  have hWo : ∀ i, IsOpen (W_cov i) := by
    rintro (_ | x)
    · exact h.isOpen
    · exact (hopen_cyl x.1).inter hU
  have hWb : ∀ i, Bornology.IsBounded (W_cov i) := by
    rintro (_ | x)
    · exact h.isBounded
    · exact ((e x.1).antilipschitzWith.isBounded_preimage
        (isBounded_normalCylinder _ _)).subset Set.inter_subset_left
  have hW_sub_U : ∀ i, W_cov i ⊆ U := by
    rintro (_ | x)
    · exact subset_closure.trans hΩU
    · exact Set.inter_subset_right
  have hWc : closure Ω₀ ⊆ ⋃ i, W_cov i := by
    intro y hy
    by_cases hyΩ : y ∈ Ω₀
    · exact Set.mem_iUnion.2 ⟨none, hyΩ⟩
    · have hyf : y ∈ frontier Ω₀ := ⟨hy, by rwa [h.isOpen.interior_eq]⟩
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht_cov hyf)
      exact Set.mem_iUnion.2 ⟨some ⟨x, hxt⟩, hyx, hΩU hy⟩
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X) isClosed_closure W_cov hWo hWc
  have hρ_cd : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i ↦ (ρ i).contMDiff.contDiff
  have hρ_cpt : ∀ i, HasCompactSupport (ρ i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hWb i).subset (hρ i))
  have hρV_cd : ∀ i, ContDiff ℝ 1 (fun y ↦ ρ i y • V y) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact (((hρ_cd i).of_le (by simp)).contDiffAt).smul (hV_cd.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport (ρ i) := fun hm ↦ hy (hW_sub_U i (hρ i hm))
      have h0 : (fun z ↦ ρ i z • V z) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hnot] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  -- For each `i`, compute the integral of `div(ρ i • V)` over `Ω₀`.
  have hpiece : ∀ i : Option t,
      ∫ x in Ω₀,
        LinearMap.trace ℝ X (fderiv ℝ (fun y ↦ ρ i y • V y) x : X →ₗ[ℝ] X) =
      ∫ x in frontier Ω₀, ⟪ρ i x • V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] := by
    rintro (_ | x)
    · rw [setIntegral_trace_fderiv_eq_zero_of_tsupport_subset (Ω₀ := Ω₀)
        (hρV_cd none) ((hρ_cpt none).smul_right)
        ((tsupport_smul_subset_left (ρ none : X → ℝ) V).trans (hρ none))]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ tsupport (ρ none) := fun hm ↦ hy.2 (by
        rw [h.isOpen.interior_eq]; exact hρ none hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, inner_zero_left]
    · exact setIntegral_trace_fderiv_eq_frontier_chart h.isOpen h.measurable_normal
        (hchart x.1) (hφ_cd x.1) (hφ_norm x.1)
        (hρV_cd (some x)) ((hρ_cpt (some x)).smul_right)
        ((tsupport_smul_subset_left _ _).trans ((hρ (some x)).trans Set.inter_subset_left))
  -- Sum over `i : Option t`: on `Ω₀`, `∑ ρ i = 1` on a neighborhood, so `∑ div(ρ i • V) = div V`.
  have hsum_V : ∀ y ∈ closure Ω₀, ∑ i : Option t, ρ i y • V y = V y := fun y hy ↦ by
    rw [← Finset.sum_smul]
    have h1 : ∑ i : Option t, ρ i y = 1 := by
      have hs := ρ.sum_eq_one hy
      rwa [finsum_eq_sum_of_fintype] at hs
    rw [h1, one_smul]
  have hsum_div : ∀ y ∈ Ω₀,
      LinearMap.trace ℝ X (fderiv ℝ V y : X →ₗ[ℝ] X) =
        ∑ i : Option t,
          LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ ρ i z • V z) y : X →ₗ[ℝ] X) := by
    intro y hy
    have hev : (fun z ↦ ∑ i : Option t, ρ i z • V z) =ᶠ[𝓝 y] V := by
      filter_upwards [h.isOpen.mem_nhds hy] with z hz
      exact hsum_V z (subset_closure hz)
    have hfd_sum : fderiv ℝ V y =
        ∑ i : Option t, fderiv ℝ (fun z ↦ ρ i z • V z) y := by
      rw [← hev.fderiv_eq]
      exact (HasFDerivAt.fun_sum fun i _ ↦
        ((hρV_cd i).differentiable one_ne_zero y).hasFDerivAt).fderiv
    rw [← traceCLM_apply, hfd_sum, map_sum]
    simp_rw [traceCLM_apply]
  have hint_bulk : ∀ i : Option t, IntegrableOn
      (fun y ↦ LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ ρ i z • V z) y : X →ₗ[ℝ] X))
      Ω₀ volume := fun i ↦ by
    have hcont : Continuous fun y ↦
        LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ ρ i z • V z) y : X →ₗ[ℝ] X) := by
      simp_rw [← traceCLM_apply]
      exact (traceCLM ℝ X).continuous.comp ((hρV_cd i).continuous_fderiv one_ne_zero)
    exact hcont.continuousOn.integrableOn_compact hcomp_closure |>.mono_set subset_closure
  have hint_bdry : ∀ i : Option t, IntegrableOn
      (fun y ↦ ⟪ρ i y • V y, ν y⟫_ℝ) (frontier Ω₀) μHE[finrank ℝ E] := fun i ↦ by
    have hmeas : Measurable fun y ↦ ⟪ρ i y • V y, ν y⟫_ℝ :=
      continuous_inner.measurable.comp ((hρV_cd i).continuous.measurable.prodMk h.measurable_normal)
    obtain ⟨M, hM⟩ := ((hρ_cpt i).smul_right (f' := V)).exists_bound_of_continuous
      (hρV_cd i).continuous
    refine integrableOn_of_bound_of_measure_lt_top (M := M) isClosed_frontier.measurableSet
      h.frontier_euclideanHausdorffMeasure_lt_top hmeas fun y hy ↦ ?_
    rw [Real.norm_eq_abs]
    calc |⟪ρ i y • V y, ν y⟫_ℝ|
        ≤ ‖ρ i y • V y‖ * ‖ν y‖ := abs_real_inner_le_norm _ _
      _ = ‖ρ i y • V y‖ := by rw [h.norm_normal_eq_one hy, mul_one]
      _ ≤ M := hM y
  calc ∫ x in Ω₀, LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X)
      = ∫ x in Ω₀, ∑ i : Option t,
          LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ ρ i z • V z) x : X →ₗ[ℝ] X) :=
        setIntegral_congr_fun h.isOpen.measurableSet hsum_div
    _ = ∑ i : Option t, ∫ x in Ω₀,
          LinearMap.trace ℝ X (fderiv ℝ (fun z ↦ ρ i z • V z) x : X →ₗ[ℝ] X) :=
        integral_finsetSum _ fun i _ ↦ hint_bulk i
    _ = ∑ i : Option t, ∫ x in frontier Ω₀,
          ⟪ρ i x • V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] :=
        Finset.sum_congr rfl fun i _ ↦ hpiece i
    _ = ∫ x in frontier Ω₀, ∑ i : Option t,
          ⟪ρ i x • V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] :=
        (integral_finsetSum _ fun i _ ↦ hint_bdry i).symm
    _ = ∫ x in frontier Ω₀, ⟪V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] := by
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
        rw [← sum_inner, hsum_V x (frontier_subset_closure hx)]

/-- **Smooth Gauss–Green divergence theorem** on any bounded `C²` domain `(Ω₀, ν)` for globally
`C¹` vector fields. -/
theorem HasC2BoundaryNormal.integral_trace_fderiv_eq_frontier
    {Ω₀ : Set (WithLp 2 (ℝ × E))} {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (h : HasC2BoundaryNormal Ω₀ ν)
    {V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hV_cd : ContDiff ℝ 1 V) :
    ∫ x in Ω₀,
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ V x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x in frontier Ω₀, ⟪V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] :=
  h.integral_trace_fderiv_eq_frontier_on isOpen_univ (subset_univ _) hV_cd.contDiffOn

/-! ### Uniform radial trace inequality on star-shaped bounded `C²` Lipschitz domains -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise divergence of the radial vector field `x ↦ (φ x)^2 • x`. -/
private lemma trace_fderiv_sq_smul_id
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (fun y : X ↦ (φ y) ^ 2 • y) x : X →ₗ[ℝ] X) =
      (Module.finrank ℝ X : ℝ) * (φ x) ^ 2 + 2 * φ x * ⟪gradient φ x, x⟫_ℝ := by
  have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hsq : HasFDerivAt (fun y ↦ (φ y) ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
    simpa [pow_one, mul_comm] using hφ_diff.hasFDerivAt.pow 2
  have hV_fd : HasFDerivAt (fun y : X ↦ (φ y) ^ 2 • y)
      ((φ x) ^ 2 • ContinuousLinearMap.id ℝ X +
        ((2 * φ x) • fderiv ℝ φ x).smulRight x) x :=
    hsq.smul (hasFDerivAt_id x)
  rw [hV_fd.fderiv]
  change LinearMap.trace ℝ X
    (((φ x) ^ 2 • LinearMap.id) +
      (((2 * φ x) • fderiv ℝ φ x).smulRight x : X →ₗ[ℝ] X)) = _
  rw [map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr_sr : LinearMap.trace ℝ X
      ((((2 * φ x) • fderiv ℝ φ x).smulRight x : X →ₗ[ℝ] X)) =
      2 * φ x * ⟪gradient φ x, x⟫_ℝ := by
    set bX := stdOrthonormalBasis ℝ X
    rw [LinearMap.trace_eq_matrix_trace ℝ bX.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply]
    have hterm : ∀ i, (LinearMap.toMatrix bX.toBasis bX.toBasis
        ((((2 * φ x) • fderiv ℝ φ x).smulRight x : X →ₗ[ℝ] X))) i i =
        2 * φ x * (⟪gradient φ x, bX i⟫_ℝ * ⟪x, bX i⟫_ℝ) := fun i ↦ by
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, bX.repr_apply_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, real_inner_smul_right,
        real_inner_comm (bX i) x]
      rw [← inner_gradient_left (f := φ) (x := x) (y := bX i)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ i, ⟪gradient φ x, bX i⟫_ℝ * ⟪x, bX i⟫_ℝ
        = ∑ i, ⟪gradient φ x, ⟪bX i, x⟫_ℝ • bX i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (bX i) x, mul_comm]
      _ = ⟪gradient φ x, ∑ i, ⟪bX i, x⟫_ℝ • bX i⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪gradient φ x, x⟫_ℝ := by rw [bX.sum_repr' x]
  rw [htr_sr]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Weighted Young inequality for the radial cross term `2 a ⟪g, x⟫` when `‖x‖ ≤ R`. -/
private lemma two_mul_inner_le_young {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {a R ε : ℝ} (hR0 : 0 ≤ R) (hε : 0 < ε) {g x : X} (hxR : ‖x‖ ≤ R) :
    2 * a * ⟪g, x⟫_ℝ ≤ (R / ε) * a ^ 2 + (R * ε) * ‖g‖ ^ 2 := by
  have h1 : 2 * a * ⟪g, x⟫_ℝ ≤ 2 * |a| * (‖g‖ * R) := by
    calc 2 * a * ⟪g, x⟫_ℝ
        ≤ |2 * a * ⟪g, x⟫_ℝ| := le_abs_self _
      _ = 2 * |a| * |⟪g, x⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * |a| * (‖g‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * |a| * (‖g‖ * R) := by gcongr
  have hsq : 0 ≤ (|a| / √ε - √ε * ‖g‖) ^ 2 := sq_nonneg _
  have hsq_exp : 2 * |a| * ‖g‖ ≤ a ^ 2 / ε + ε * ‖g‖ ^ 2 := by
    have hsqrt_ne : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
    have hsqrt_sq : √ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hexp : (|a| / √ε - √ε * ‖g‖) ^ 2 = a ^ 2 / ε + ε * ‖g‖ ^ 2 - 2 * |a| * ‖g‖ := by
      rw [sub_sq, div_pow, sq_abs, mul_pow, hsqrt_sq]
      have hcross : 2 * (|a| / √ε) * (√ε * ‖g‖) = 2 * |a| * ‖g‖ := by
        field_simp [hsqrt_ne]
      linarith
    linarith
  calc 2 * a * ⟪g, x⟫_ℝ
      ≤ R * (2 * |a| * ‖g‖) := by linarith
    _ ≤ R * (a ^ 2 / ε + ε * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_exp hR0
    _ = (R / ε) * a ^ 2 + (R * ε) * ‖g‖ ^ 2 := by ring

/-- **Uniform radial trace inequality** on a star-shaped bounded `C²` Lipschitz domain `Ω₀`: if
`r ≤ ⟪x, ν x⟫` on `frontier Ω₀` and `‖x‖ ≤ R` on `Ω₀` (`0 ≤ R`), then for every `ε > 0` and
`u ∈ W^{1,2}(Ω₀)`,
`r ‖Tr u‖²_{L²(∂Ω₀)} ≤ (dim X + R / ε) ‖u‖²_{L²(Ω₀)} + R ε ‖∇u‖²_{L²(Ω₀)}`. -/
theorem HasC2BoundaryNormal.norm_frontierTrace_sq_le
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (h : HasC2BoundaryNormal (Ω₀ : Set (WithLp 2 (ℝ × E))) ν)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {r R : ℝ} (hR0 : 0 ≤ R)
    (hr_bdry : ∀ x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))), r ≤ ⟪x, ν x⟫_ℝ)
    (hR_dom : ∀ x ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))), ‖x‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) (u : W1p volume Ω₀ 2) :
    r * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 ≤
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) * ‖W1p.value u‖ ^ 2 +
        (R * ε) * ‖W1p.gradient u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  let Tr := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
  have hcL : Continuous fun w : W1p volume Ω₀ 2 ↦ r * ‖Tr w‖ ^ 2 :=
    continuous_const.mul (Tr.continuous.norm.pow 2)
  have hcR : Continuous fun w : W1p volume Ω₀ 2 ↦
      ((Module.finrank ℝ X : ℝ) + R / ε) * ‖W1p.value w‖ ^ 2 +
        (R * ε) * ‖W1p.gradient w‖ ^ 2 := by
    have hval_c : Continuous fun w : W1p volume Ω₀ 2 ↦ ‖W1p.value w‖ ^ 2 := by
      have h1 := (continuous_pow 2).comp
        (W1p.valueL (mu := volume) (Omega := Ω₀) (p := 2)).continuous.norm
      simpa only [Function.comp_def, W1p.valueL_apply] using h1
    have hgrad_c : Continuous fun w : W1p volume Ω₀ 2 ↦ ‖W1p.gradient w‖ ^ 2 := by
      have h1 := (continuous_pow 2).comp
        (W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous.norm
      simpa only [Function.comp_def, W1p.gradientL_apply] using h1
    exact (continuous_const.mul hval_c).add (continuous_const.mul hgrad_c)
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
    ENNReal.ofNat_ne_top hΩ₀ h.isBounded).induction_on u (isClosed_le hcL hcR) fun φ ↦ ?_
  let w : W1p volume Ω₀ 2 := W1p.restrictL (le_top : Ω₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval_w : (W1p.value w : X → ℝ) =ᵐ[volume.restrict (Ω₀ : Set X)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hgrad_w : (W1p.gradient w : X → X) =ᵐ[volume.restrict (Ω₀ : Set X)]
      fun x ↦ gradient (φ : X → ℝ) x :=
    (W1p.gradient_restrictL_ae (le_top : Ω₀ ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ))
  have htr_w : (Tr w : X → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure X).restrict (frontier (Ω₀ : Set X))]
      φ :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ₀ h.isBounded
      φ.continuous.continuousOn hval_w
  -- Express `‖Tr w‖²`, `‖value w‖²`, `‖gradient w‖²` as integrals of `φ²` and `‖∇φ‖²`.
  have hnorm_tr : ‖Tr w‖ ^ 2 = ∫ x in frontier (Ω₀ : Set X), (φ x) ^ 2 ∂μHE[finrank ℝ E] := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [htr_w] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hnorm_val : ‖W1p.value w‖ ^ 2 = ∫ x in (Ω₀ : Set X), (φ x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hval_w] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hnorm_grad : ‖W1p.gradient w‖ ^ 2 = ∫ x in (Ω₀ : Set X), ‖gradient (φ : X → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_w] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  -- Apply smooth Gauss–Green to `V(x) = (φ x)^2 • x`.
  let V : X → X := fun x ↦ (φ x) ^ 2 • x
  have hV_cd : ContDiff ℝ ∞ V := (φ.contDiff.pow 2).smul contDiff_id
  have hgg := h.integral_trace_fderiv_eq_frontier (hV_cd.of_le (by simp))
  have hcomp_closure : IsCompact (closure (Ω₀ : Set X)) := h.isBounded.isCompact_closure
  have hbdry_ge : r * ∫ x in frontier (Ω₀ : Set X), (φ x) ^ 2 ∂μHE[finrank ℝ E] ≤
      ∫ x in frontier (Ω₀ : Set X), ⟪V x, ν x⟫_ℝ ∂μHE[finrank ℝ E] := by
    rw [← integral_const_mul]
    have hfin := h.frontier_euclideanHausdorffMeasure_lt_top
    have hI1 : IntegrableOn (fun x ↦ r * (φ x) ^ 2) (frontier (Ω₀ : Set X)) μHE[finrank ℝ E] := by
      obtain ⟨M, hM⟩ := hcomp_closure.exists_bound_of_continuousOn
        (continuous_const.mul (φ.continuous.pow 2)).continuousOn
      exact integrableOn_of_bound_of_measure_lt_top isClosed_frontier.measurableSet hfin
        (continuous_const.mul (φ.continuous.pow 2)).measurable
        fun x hx ↦ hM x (frontier_subset_closure hx)
    have hI2 : IntegrableOn (fun x ↦ ⟪V x, ν x⟫_ℝ)
        (frontier (Ω₀ : Set X)) μHE[finrank ℝ E] := by
      obtain ⟨M, hM⟩ := hcomp_closure.exists_bound_of_continuousOn
        hV_cd.continuous.continuousOn
      refine integrableOn_of_bound_of_measure_lt_top (M := M) isClosed_frontier.measurableSet hfin
        (continuous_inner.measurable.comp (hV_cd.continuous.measurable.prodMk h.measurable_normal))
        fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      calc |⟪V x, ν x⟫_ℝ|
          ≤ ‖V x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
        _ = ‖V x‖ := by rw [h.norm_normal_eq_one hx, mul_one]
        _ ≤ M := hM x (frontier_subset_closure hx)
    refine setIntegral_mono_on hI1 hI2 isClosed_frontier.measurableSet fun x hx ↦ ?_
    simp only [V, real_inner_smul_left]
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left (hr_bdry x hx) (sq_nonneg _)
  have hbulk_le : ∫ x in (Ω₀ : Set X),
        LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) ≤
      ((Module.finrank ℝ X : ℝ) + R / ε) * (∫ x in (Ω₀ : Set X), (φ x) ^ 2) +
        (R * ε) * (∫ x in (Ω₀ : Set X), ‖gradient (φ : X → ℝ) x‖ ^ 2) := by
    have hI_val : IntegrableOn (fun x ↦ (φ x) ^ 2) (Ω₀ : Set X) volume :=
      (φ.continuous.pow 2).continuousOn.integrableOn_compact hcomp_closure
        |>.mono_set subset_closure
    have hI_grad : IntegrableOn (fun x ↦ ‖gradient (φ : X → ℝ) x‖ ^ 2) (Ω₀ : Set X) volume := by
      have hgc : Continuous fun x ↦ gradient (φ : X → ℝ) x :=
        (InnerProductSpace.toDual ℝ X).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
      exact (hgc.norm.pow 2).continuousOn.integrableOn_compact hcomp_closure
        |>.mono_set subset_closure
    have hI_lhs : IntegrableOn (fun x ↦ LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X))
        (Ω₀ : Set X) volume := by
      have hcont : Continuous fun x ↦ LinearMap.trace ℝ X (fderiv ℝ V x : X →ₗ[ℝ] X) := by
        simp_rw [← traceCLM_apply]
        exact (traceCLM ℝ X).continuous.comp (hV_cd.continuous_fderiv (by simp))
      exact hcont.continuousOn.integrableOn_compact hcomp_closure |>.mono_set subset_closure
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_val.const_mul _) (hI_grad.const_mul _)]
    refine setIntegral_mono_on hI_lhs ((hI_val.const_mul _).add (hI_grad.const_mul _))
      Ω₀.isOpen.measurableSet fun x hx ↦ ?_
    rw [trace_fderiv_sq_smul_id φ.contDiff x]
    have habs := two_mul_inner_le_young (a := φ x) hR0 hε (g := gradient (φ : X → ℝ) x)
      (hR_dom x hx)
    linarith
  rw [hnorm_tr, hnorm_val, hnorm_grad]
  linarith [hgg, hbdry_ge, hbulk_le]

/-! ### Specialization to smooth bounded convex domains -/

/-- Every smooth bounded convex domain `Ω₀ = {ψ < 0}` with outward normal `smoothOutwardNormal ψ`
satisfies `HasC2BoundaryNormal`. -/
theorem HasC2BoundaryNormal.of_isSmoothConvexDomain
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    HasC2BoundaryNormal (Ω₀ : Set (WithLp 2 (ℝ × E))) (smoothOutwardNormal ψ) where
  isOpen := Ω₀.isOpen
  isBounded := h.isBounded
  measurable_normal :=
    (h.contDiff_gradient.continuous.measurable.norm.inv).smul
      h.contDiff_gradient.continuous.measurable
  exists_chart x₀ hx₀ := by
    obtain ⟨e, φ, a, b, hex, ha, hb, -, -, -, hch, hcd, -, hnorm, -⟩ :=
      h.exists_smoothGraphChart zero_lt_one hx₀
    exact ⟨1, e, φ, a, b, hex, ha, hb, hch, hcd.of_le (by simp), hnorm⟩

/-- **Smooth Gauss–Green divergence theorem** specialized to a smooth bounded convex domain
`Ω₀ = {ψ < 0}` and any globally `C¹` vector field `V`. -/
theorem integral_trace_fderiv_eq_frontier_of_isSmoothConvexDomain
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hV_cd : ContDiff ℝ 1 V) :
    ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
      LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ V x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪V x, smoothOutwardNormal ψ x⟫_ℝ ∂μHE[finrank ℝ E] :=
  (HasC2BoundaryNormal.of_isSmoothConvexDomain h).integral_trace_fderiv_eq_frontier hV_cd

/-- **Uniform radial trace inequality** specialized to a smooth bounded convex domain
`Ω₀ = {ψ < 0}` satisfying `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`. -/
theorem norm_frontierTrace_sq_le_of_isSmoothConvexDomain
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ε : ℝ} (hε : 0 < ε) (u : W1p volume Ω₀ 2) :
    r * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u‖ ^ 2 ≤
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) * ‖W1p.value u‖ ^ 2 +
        (R * ε) * ‖W1p.gradient u‖ ^ 2 :=
  (HasC2BoundaryNormal.of_isSmoothConvexDomain h).norm_frontierTrace_sq_le hΩ₀ h.R_pos.le
    (fun _ hx ↦ h.inner_self_smoothOutwardNormal_ge hx)
    (fun _ hx ↦ h.norm_le_of_mem_closure (subset_closure hx)) hε u

/-- Non-vacuity witness: the open unit ball in `WithLp 2 (ℝ × E)` satisfies `HasC2BoundaryNormal`,
giving an unconditional non-degenerate inhabitant of the Gauss–Green and radial trace hypotheses. -/
example :
    HasC2BoundaryNormal (Metric.ball (0 : WithLp 2 (ℝ × E)) 1)
      (smoothOutwardNormal (fun x : WithLp 2 (ℝ × E) ↦ ‖x‖ ^ 2 - 1)) := by
  let Ω₀ : Opens (WithLp 2 (ℝ × E)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have h : IsSmoothConvexDomain Ω₀ ψ 1 1 :=
    { hr := zero_lt_one
      hR := le_rfl
      contDiff := (contDiff_norm_sq ℝ).sub contDiff_const
      convexOn := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [ψ, smul_eq_mul]
        have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
            _ = a * ‖x‖ + b * ‖y‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
          have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
              a * b * (‖x‖ - ‖y‖) ^ 2 := by
            have ha' : a = 1 - b := by linarith
            rw [ha']; ring
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
        linarith
      mem_iff := fun x ↦ by
        simp only [Ω₀, Opens.mem_mk, Metric.mem_ball, dist_zero_right, ψ, sub_neg]
        exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
      ball_subset := Subset.rfl
      subset_ball := Subset.rfl }
  exact HasC2BoundaryNormal.of_isSmoothConvexDomain h

end GaussGreen

end PaperLib
