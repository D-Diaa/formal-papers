module

public import PaperLib.Geometry.SmoothBoundary.C1DomainCharts

import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gauss–Green Divergence Theorem on `C¹` Bounded Defining Domains

This module proves the Gauss–Green divergence theorem
(`SmoothBoundary.gaussGreen_c1DefiningDomain`)
for `C¹` bounded defining domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) from `SmoothBoundary.C1DomainCharts`,
together with the tangential second fundamental form identity
(`SmoothBoundary.inner_normal_fderiv_tangential`).

## Main declarations

* `SmoothBoundary.gaussGreen_c1DefiningDomain`
* `SmoothBoundary.inner_normal_fderiv_tangential`
* `SmoothBoundary.gaussGreen_c1DefiningDomain_ball_id`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace SmoothBoundary

open TauCeti TauCeti.PDE

section C1GaussGreen

variable {n : ℕ}

private theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private theorem affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private theorem normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    TauCeti.normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

private theorem continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (TauCeti.normalGraphEmbedding g) := by
  have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

private def prodEuclidBasis_orth (m : ℕ) :
    OrthonormalBasis (Option (Fin m)) ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
  let v : Option (Fin m) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := fun
    | none => WithLp.toLp 2 ((1 : ℝ), 0)
    | some j => WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)
  OrthonormalBasis.mkOfOrthogonalEqBot (v := v)
    (by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · simp [v]
      · simp [v]
      · simp [v]
      · simp [v, EuclideanSpace.inner_single_left, PiLp.single_apply])
    (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 : z.fst = 0 := by
        have h := hz (v none) (Submodule.subset_span ⟨none, rfl⟩)
        simpa [v, WithLp.prod_inner_apply] using h
      have h2 : z.snd = 0 := by
        ext j
        have h := hz (v (some j)) (Submodule.subset_span ⟨some j, rfl⟩)
        simpa [v, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left] using h
      exact WithLp.ofLp_injective 2 (Prod.ext h1 h2))

private theorem trace_fderiv_prodEuclid {m : ℕ}
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (hG : DifferentiableAt ℝ G z) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) := by
  let b := prodEuclidBasis_orth m
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Fintype.sum_option]
  have hfst : ⟪b none, fderiv ℝ G z (b none)⟫_ℝ =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) := by
    have hcomp : HasFDerivAt (fun w ↦ (G w).fst)
        ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp (fderiv ℝ G z)) z :=
      (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp z hG.hasFDerivAt
    rw [hcomp.fderiv]; simp [b, prodEuclidBasis_orth, WithLp.prod_inner_apply]
  rw [hfst]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : HasFDerivAt (fun w ↦ (G w).snd j)
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
        (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp (fderiv ℝ G z)) z :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m)))).hasFDerivAt.comp z hG.hasFDerivAt
  rw [hcomp.fderiv]
  simp [b, prodEuclidBasis_orth, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

private theorem setIntegral_epigraph_eq_integral_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Continuous g) {h : WithLp 2 (ℝ × E) → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) :
    ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst}, h z =
      ∫ p : ℝ × E, h (WithLp.toLp 2 (p.1 + g p.2, p.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hInt : Integrable h volume := hh.integrable_of_hasCompactSupport hhc
  have h_emb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
  have hpre : ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst}, h z =
      ∫ p in {p : ℝ × E | g p.2 < p.1}, h (WithLp.toLp 2 p) := by
    rw [← (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb h_emb h]; rfl
  rw [hpre]
  have hopen_p : IsOpen {p : ℝ × E | g p.2 < p.1} :=
    isOpen_lt (hg.comp continuous_snd) continuous_fst
  rw [← integral_indicator hopen_p.measurableSet]
  have hind_int : Integrable
      ({p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)))
      (volume.prod volume) :=
    ((WithLp.volume_preserving_toLp ℝ E).integrable_comp_emb h_emb |>.mpr hInt).indicator
      hopen_p.measurableSet
  rw [Measure.volume_eq_prod, integral_prod_symm _ hind_int]
  have hfiber : ∀ y : E,
      (∫ s : ℝ, {p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y)) =
        ∫ t in Ioi (0 : ℝ), h (WithLp.toLp 2 (t + g y, y)) := fun y ↦ by
    have hset : ∀ s : ℝ,
        {p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y) =
          (Ioi (g y)).indicator (fun s ↦ h (WithLp.toLp 2 (s, y))) s := fun s ↦ by
      by_cases hs : g y < s <;> simp [hs]
    simp_rw [hset]
    rw [← integral_indicator measurableSet_Ioi (f := fun t ↦ h (WithLp.toLp 2 (t + g y, y))),
      ← integral_add_right_eq_self (fun t ↦ (Ioi (0 : ℝ)).indicator
        (fun u ↦ h (WithLp.toLp 2 (u + g y, y))) t) (-g y)]
    congr 1; funext s
    by_cases hs : g y < s
    · simp [hs, show 0 < s + -g y by linarith, add_assoc]
    · simp [hs, show ¬ 0 < s + -g y by linarith]
  simp_rw [hfiber]
  let hshear_homeo : Homeomorph (ℝ × E) (WithLp 2 (ℝ × E)) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.1 + g p.2, p.2)
      invFun := fun z ↦ (z.fst - g z.snd, z.snd)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd)
      continuous_invFun :=
        ((WithLp.continuous_fst 2 ℝ E).sub (hg.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
          (WithLp.continuous_snd 2 ℝ E) }
  have hprod_int : Integrable (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((hh.comp hshear_homeo.continuous).integrable_of_hasCompactSupport
      (hhc.comp_homeomorph hshear_homeo)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod_symm _ hprod_int]

private theorem integral_epigraph_trace_fderiv {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g)
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
          (fderiv ℝ G z).toLinearMap =
      -(∫ y : EuclideanSpace ℝ (Fin m),
        ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (WithLp 2 (ℝ × E)) := {z | g z.snd < z.fst}
  have hGd : ∀ z, DifferentiableAt ℝ G z := hG.differentiable (by simp)
  have hgd : ∀ y, DifferentiableAt ℝ g y := hg.differentiable (by simp)
  let T : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst + g z.snd, z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (z.fst - g z.snd, z.snd)
      left_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).add
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).sub
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E)) }
  have hT_cd : ContDiff ℝ 1 (T : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      ((((WithLp.fstL 2 ℝ ℝ E).contDiff).add
        (hg.comp ((WithLp.sndL 2 ℝ ℝ E).contDiff))).prodMk
        ((WithLp.sndL 2 ℝ ℝ E).contDiff))
  have hG1_cd : ContDiff ℝ 1 (fun w ↦ (G w).fst) :=
    ((WithLp.fstL 2 ℝ ℝ E).contDiff).comp hG
  have hG1_cs : HasCompactSupport (fun w ↦ (G w).fst) :=
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.fst) rfl
  have hG2_cd : ∀ j : Fin m, ContDiff ℝ 1 (fun w ↦ (G w).snd j) := fun j ↦
    (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ E)).contDiff).comp hG
  have hG2_cs : ∀ j : Fin m, HasCompactSupport (fun w ↦ (G w).snd j) := fun j ↦
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.snd j) rfl
  have hT_fd : ∀ p : ℝ × E, HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ T w)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (((WithLp.fstL 2 ℝ ℝ E) +
          (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E)).prod (WithLp.sndL 2 ℝ ℝ E)))
      (WithLp.toLp 2 p) := fun p ↦ by
    have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst + g w.snd)
        ((WithLp.fstL 2 ℝ ℝ E) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E))
        (WithLp.toLp 2 p) :=
      (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.add
        ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp _
      (h1.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
  have hnorm : ∫ z in S, fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) =
      -(∫ y : E, (G (WithLp.toLp 2 (g y, y))).fst) := by
    have hcont : Continuous
        (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      (hG1_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      hG1_cs.fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    let H1 : WithLp 2 (ℝ × E) → ℝ := fun z ↦ (G (T z)).fst
    have hH1_cd : ContDiff ℝ 1 H1 := hG1_cd.comp hT_cd
    have hH1_cs : HasCompactSupport H1 := hG1_cs.comp_homeomorph T
    have hderiv_eq : ∀ p : ℝ × E,
        fderiv ℝ (fun w ↦ (G w).fst) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((1 : ℝ), 0)) =
        fderiv ℝ H1 (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := fun p ↦ by
      have hH1_fd : HasFDerivAt H1 _ (WithLp.toLp 2 p) :=
        ((hG1_cd.differentiable (by simp) _).hasFDerivAt).comp (WithLp.toLp 2 p) (hT_fd p)
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hH1_fd.fderiv]; simp [hTp]
    simp_rw [hderiv_eq]
    rw [TauCeti.integral_prod_fderiv_normal hH1_cd hH1_cs 0]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change (G (WithLp.toLp 2 (0 + g y, y))).fst = (G (WithLp.toLp 2 (g y, y))).fst
    rw [zero_add]
  have htang : ∀ j : Fin m,
      ∫ z in S, fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) =
        ∫ y : E, fderiv ℝ g y (EuclideanSpace.single j 1) *
          (G (WithLp.toLp 2 (g y, y))).snd j := fun j ↦ by
    let vj : E := EuclideanSpace.single j 1
    have hcont : Continuous (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      ((hG2_cd j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      (hG2_cs j).fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    let Hj : WithLp 2 (ℝ × E) → ℝ := fun z ↦ (G (T z)).snd j
    have hHj_cd : ContDiff ℝ 1 Hj := (hG2_cd j).comp hT_cd
    have hHj_cs : HasCompactSupport Hj := (hG2_cs j).comp_homeomorph T
    have hchain : ∀ p : ℝ × E,
        fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj)) =
          fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) +
          fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := fun p ↦ by
      have hHj_fd : HasFDerivAt Hj _ (WithLp.toLp 2 p) :=
        (((hG2_cd j).differentiable (by simp) _).hasFDerivAt).comp (WithLp.toLp 2 p) (hT_fd p)
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hHj_fd.fderiv]
      let L := fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p))
      have hv_split : WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj) =
          WithLp.toLp 2 ((0 : ℝ), vj) +
            fderiv ℝ g p.2 vj • WithLp.toLp 2 ((1 : ℝ), (0 : E)) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      have hL_eq : L (WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj)) =
          L (WithLp.toLp 2 ((0 : ℝ), vj)) +
            fderiv ℝ g p.2 vj * L (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
        rw [hv_split, map_add, map_smul, smul_eq_mul]
      simpa [L, hTp] using hL_eq
    have h0_tang := TauCeti.integral_prod_fderiv_tangent hHj_cd hHj_cs 0 vj
    have hInt1 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((0 : ℝ), vj)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      ((hcont.comp (T.continuous.comp
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous)).integrable_of_hasCompactSupport
        ((hcs.comp_homeomorph T).comp_homeomorph (WithLp.homeomorphProd 2 ℝ E).symm)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hInt2 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hc1 : Continuous (fun p : ℝ × E ↦ fderiv ℝ g p.2 vj) :=
        ((hg.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
      have hc2 : Continuous (fun p : ℝ × E ↦
          fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cd.continuous_fderiv (by simp)).comp
          (WithLp.homeomorphProd 2 ℝ E).symm.continuous).clm_apply continuous_const
      have hcs2 : HasCompactSupport (fun p : ℝ × E ↦
          fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cs.fderiv_apply ℝ _).comp_homeomorph (WithLp.homeomorphProd 2 ℝ E).symm).mul_left
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs2 |>.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hsum_zero :
        (∫ p : ℝ × E, fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) +
        (∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) = 0 := by
      rw [← integral_add hInt1 hInt2]; simpa only [← hchain] using h0_tang
    have h2_val :
        ∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
          -(∫ y : E, fderiv ℝ g y vj * (G (WithLp.toLp 2 (g y, y))).snd j) := by
      rw [integral_prod_symm _ hInt2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [integral_const_mul]
      have he : Topology.IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
          (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
            (continuous_id.prodMk continuous_const) (fun _ _ h ↦ (Prod.mk.inj h).1)
            (fun C hC ↦ by
              have heq : (fun t : ℝ ↦ (t, y)) '' C =
                  {p : ℝ × E | p.2 = y} ∩ Prod.fst ⁻¹' C := by
                ext ⟨s, y'⟩; simp [and_comm, eq_comm]
              rw [heq]
              exact (isClosed_eq continuous_snd continuous_const).inter
                (hC.preimage continuous_fst)))
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ Hj (WithLp.toLp 2 (t, y))) :=
        hHj_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
      have hftc := (hHj_cs.comp_isClosedEmbedding he).integral_Ioi_deriv_eq hline 0
      have hderiv_t : ∀ t : ℝ,
          fderiv ℝ Hj (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 ((1 : ℝ), 0)) =
            deriv (fun s : ℝ ↦ Hj (WithLp.toLp 2 (s, y))) t := fun t ↦
        (TauCeti.hasDerivAt_comp_toLp_fst (hHj_cd.differentiable (by simp) _)).deriv.symm
      simp_rw [hderiv_t]; rw [hftc, mul_neg]; congr 1
      change fderiv ℝ g y vj * (G (WithLp.toLp 2 (0 + g y, y))).snd j = _
      rw [zero_add]
    linarith
  have htr : ∀ z, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) :=
    fun z ↦ trace_fderiv_prodEuclid (hGd z)
  change ∫ z in S, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap = _
  simp_rw [htr]
  have hInt_n : IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) S :=
    (((hG1_cd.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hG1_cs.fderiv_apply ℝ _)).integrableOn
  have hInt_t : ∀ j : Fin m, IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S := fun j ↦
    ((((hG2_cd j).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((hG2_cs j).fderiv_apply ℝ _)).integrableOn
  rw [integral_add hInt_n (integrable_finsetSum _ fun j _ ↦ hInt_t j),
    integral_finsetSum _ fun j _ ↦ hInt_t j, hnorm,
    Finset.sum_congr rfl fun j _ ↦ htang j]
  have hgraph_emb : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (g y, y)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (hg.continuous.prodMk continuous_id) (fun _ _ h ↦ (Prod.mk.inj h).2)
        (fun C hC ↦ by
          have heq : (fun y : E ↦ (g y, y)) '' C =
              {p : ℝ × E | p.1 = g p.2} ∩ Prod.snd ⁻¹' C := by
            ext ⟨s, y⟩
            simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, Prod.mk.injEq]
            exact ⟨fun ⟨y', hy', h1, h2⟩ ↦ ⟨h2 ▸ h1.symm, h2 ▸ hy'⟩,
              fun ⟨h1, h2⟩ ↦ ⟨y, h2, h1.symm, rfl⟩⟩
          rw [heq]
          exact (isClosed_eq continuous_fst (hg.continuous.comp continuous_snd)).inter
            (hC.preimage continuous_snd)))
  have hG_bd_int : Integrable (fun y : E ↦ (G (WithLp.toLp 2 (g y, y))).fst) :=
    (hG1_cd.continuous.comp hgraph_emb.continuous).integrable_of_hasCompactSupport
      (hG1_cs.comp_isClosedEmbedding hgraph_emb)
  have hG_tang_int : ∀ j : Fin m, Integrable
      (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j) := fun j ↦
    (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((hG2_cd j).continuous.comp hgraph_emb.continuous)).integrable_of_hasCompactSupport
      ((hG2_cs j).comp_isClosedEmbedding hgraph_emb).mul_left
  rw [← integral_finsetSum _ fun j _ ↦ hG_tang_int j, neg_add_eq_sub, ← neg_sub,
    ← integral_sub hG_bd_int (integrable_finsetSum _ fun j _ ↦ hG_tang_int j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [WithLp.prod_inner_apply]
  simp only [inner_neg_right, RCLike.inner_apply, conj_trivial]
  have hinner : ⟪(G (WithLp.toLp 2 (g y, y))).snd, gradient g y⟫_ℝ =
      ∑ j : Fin m, fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : gradient g y j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hgd y).hasGradientAt).fderiv
      have h1 : fderiv ℝ g y (EuclideanSpace.single j 1) =
          ⟪gradient g y, EuclideanSpace.single j 1⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hfd
      rw [h1, EuclideanSpace.inner_single_right]; simp
    simp only [star_trivial, hgj, mul_comm]
  change (G (WithLp.toLp 2 (g y, y))).fst -
      ∑ i : Fin m, fderiv ℝ g y (EuclideanSpace.single i 1) *
        (G (WithLp.toLp 2 (g y, y))).snd i =
    1 * (G (WithLp.toLp 2 (g y, y))).fst + -⟪(G (WithLp.toLp 2 (g y, y))).snd, gradient g y⟫_ℝ
  rw [hinner]; ring

private theorem linear_outwardNormal_eq_neg_graphNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1DefiningDomain n Ω)
    {V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hV : IsOpen V) (_hφ_cd : ContDiff ℝ 1 φ) (_hchart : V ∩ Ω = V ∩ {x | φ x < 0})
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 1 g)
    (hcyl_V : e.symm '' normalCylinder a b ⊆ V)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1))
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2))
    {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : TauCeti.normalGraphEmbedding g y ∈ normalCylinder a b) :
    e.linear (-c1DefiningOutwardNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))) =
      (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient g y) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let z₀ : WithLp 2 (ℝ × E) := TauCeti.normalGraphEmbedding g y
  let x₀ : EuclideanSpace ℝ (Fin n) := e.symm z₀
  have hx₀_fr : x₀ ∈ frontier Ω := (hmem_fr z₀ hy).mpr (by simp [z₀])
  have hx₀_V : x₀ ∈ V := hcyl_V ⟨z₀, hy, rfl⟩
  let ν : WithLp 2 (ℝ × E) := e.linear (-c1DefiningOutwardNormal Ω x₀)
  have hν_norm : ‖ν‖ = 1 := by
    change ‖e.linearIsometryEquiv (-c1DefiningOutwardNormal Ω x₀)‖ = 1
    rw [e.linearIsometryEquiv.norm_map, norm_neg, norm_c1DefiningOutwardNormal hn hΩ hx₀_fr]
  have hν_eq : ν = ν.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y) := by
    have hsnd : ν.snd = -(ν.fst • gradient g y) := by
      refine ext_inner_right ℝ fun w ↦ ?_
      have horth : ⟪ν, e.linear
          (e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w)))⟫_ℝ = 0 := by
        -- Let `γ(t) = e.symm (g (y + t w), y + t w) ∈ frontier Ω`.
        let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
          e.symm (TauCeti.normalGraphEmbedding g (y + t • w))
        have hγ0 : γ 0 = x₀ := by simp [γ, x₀, z₀]
        have hγ_deriv :
            HasDerivAt γ (e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
          have hng_fd : HasFDerivAt (TauCeti.normalGraphEmbedding g)
              ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
                ((fderiv ℝ g y).prod (ContinuousLinearMap.id ℝ E))) y := by
            have heq : TauCeti.normalGraphEmbedding g = fun u ↦ WithLp.toLp 2 (g u, u) :=
              funext (normalGraphEmbedding_eq g)
            rw [heq]
            exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp y
              ((hg_cd.differentiable (by simp) y).hasFDerivAt.prodMk (hasFDerivAt_id y))
          have h1 : HasDerivAt (fun t : ℝ ↦ TauCeti.normalGraphEmbedding g (y + t • w))
              (WithLp.toLp 2 (fderiv ℝ g y w, w)) 0 := by
            have hy0 : y + (0 : ℝ) • w = y := by simp
            have hcomp := (hy0 ▸ hng_fd).comp_hasDerivAt 0 hlin
            rw [hy0] at hcomp
            refine hcomp.congr_deriv ?_
            exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by rfl))
          have hz0_eq : TauCeti.normalGraphEmbedding g (y + (0 : ℝ) • w) = z₀ := by
            simp [z₀]
          have he_fd := hz0_eq ▸ affineIsometryEquiv_hasFDerivAt e.symm z₀
          exact he_fd.comp_hasDerivAt 0 h1
        have hng_cont : Continuous (fun t : ℝ ↦ TauCeti.normalGraphEmbedding g (y + t • w)) :=
          (continuous_normalGraphEmbedding hg_cd.continuous).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        have hγfr : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω := by
          filter_upwards [(isOpen_normalCylinder a b).preimage hng_cont |>.mem_nhds
            (by simpa [z₀] using hy)] with t ht
          exact (hmem_fr _ ht).mpr (by simp)
        obtain ⟨V', φ', hV', hx₀V', hφ', hφ'0, hgrad', hchart'⟩ :=
          (isC1DefiningDomain_iff n).mp hΩ |>.2.2 x₀ hx₀_fr
        have hγV' : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V' :=
          hγ_deriv.continuousAt.eventually (hV'.mem_nhds (by rwa [hγ0]))
        have hφ'γ : (fun t ↦ φ' (γ t)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [hγfr, hγV'] with t htfr htV'
          have hnot : ¬ φ' (γ t) < 0 := fun hlt ↦
            htfr.2 (hΩ.isOpen.interior_eq.symm ▸
              (hchart'.symm ▸ ⟨htV', hlt⟩ : γ t ∈ V' ∩ Ω).2)
          have hle : φ' (γ t) ≤ 0 := by
            by_contra hpos; push Not at hpos
            obtain ⟨u, ⟨huV, hupos⟩, huΩ⟩ :=
              mem_closure_iff.mp htfr.1 _ (hV'.inter (isOpen_lt continuous_const hφ'.continuous))
                ⟨htV', hpos⟩
            have hult : φ' u < 0 := (hchart' ▸ ⟨huV, huΩ⟩ : u ∈ V' ∩ {z | φ' z < 0}).2
            change 0 < φ' u at hupos; linarith
          exact le_antisymm hle (not_lt.mp hnot)
        have hd0 : deriv (fun t ↦ φ' (γ t)) 0 = 0 := by rw [hφ'γ.deriv_eq]; simp
        have hφ'_at := hasGradientAt_iff_hasFDerivAt.mp
          (hφ'.differentiable (by simp) x₀).hasGradientAt
        have hcomp := (hγ0 ▸ hφ'_at).comp_hasDerivAt 0 hγ_deriv
        rw [hγ0] at hcomp
        have hval : deriv (fun t ↦ φ' (γ t)) 0 =
            ⟪gradient φ' x₀,
              e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))⟫_ℝ := by
          change deriv (φ' ∘ γ) 0 = _
          rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]
        have hout := c1DefiningOutwardNormal_eq_of_defining hn hΩ.isOpen hx₀_fr hV' hx₀V'
          hφ' hφ'0 hgrad' hchart'
        have hlin_eq : e.linear (e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))) =
            e.linearIsometryEquiv
              (e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))) := rfl
        rw [show ν = e.linearIsometryEquiv (-c1DefiningOutwardNormal Ω x₀) from rfl, hlin_eq,
          e.linearIsometryEquiv.inner_map_map, hout, inner_neg_left, real_inner_smul_left]
        have hinner0 : ⟪gradient φ' x₀,
            e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))⟫_ℝ = 0 := by
          linarith
        simp [hinner0]
      have hlin_id : e.linear (e.symm.linearIsometryEquiv (WithLp.toLp 2 (fderiv ℝ g y w, w))) =
          WithLp.toLp 2 (fderiv ℝ g y w, w) := e.linearIsometryEquiv.apply_symm_apply _
      rw [hlin_id, WithLp.prod_inner_apply] at horth
      have hg_fd : fderiv ℝ g y w = ⟪gradient g y, w⟫_ℝ := by
        have h := (hasGradientAt_iff_hasFDerivAt.mp
          (hg_cd.differentiable (by simp) y).hasGradientAt).fderiv
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h
      rw [hg_fd] at horth
      rw [inner_neg_left, real_inner_smul_left]
      simp only [RCLike.inner_apply, conj_trivial] at horth
      change ⟪gradient g y, w⟫_ℝ * ν.fst + ⟪ν.snd, w⟫_ℝ = 0 at horth
      linarith
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [hsnd, smul_neg]))
  -- Show `ν.fst ≥ 0` because moving in the `+1` coordinate enters `Ω`.
  have hfst_nn : 0 ≤ ν.fst := by
    let p := c1DefiningOutwardNormal Ω x₀
    obtain ⟨V', φ', hV', hx₀V', hφ', hφ'0, hgrad', hchart'⟩ :=
      (isC1DefiningDomain_iff n).mp hΩ |>.2.2 x₀ hx₀_fr
    have hout := c1DefiningOutwardNormal_eq_of_defining hn hΩ.isOpen hx₀_fr hV' hx₀V'
      hφ' hφ'0 hgrad' hchart'
    -- Use `e.symm (g y + t, y) ∈ Ω` for small `t > 0` to check
    -- `⟨∇φ' x₀, e.symm (1, 0)⟩ ≤ 0`.
    have hray_Ω : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        x₀ + t • e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E))) ∈ Ω := by
      have hpt : ∀ t : ℝ,
          x₀ + t • e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
            e.symm (WithLp.toLp 2 (g y + t, y)) := fun t ↦ by
        apply e.injective
        rw [e.apply_symm_apply]
        have hmap :=
          e.map_vadd x₀ (t • e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
        rw [vadd_eq_add, vadd_eq_add] at hmap
        have he_x₀ : e x₀ = z₀ := e.apply_symm_apply z₀
        have h_id : e.linearIsometryEquiv
              (e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) =
            WithLp.toLp 2 ((1 : ℝ), (0 : E)) := e.linearIsometryEquiv.apply_symm_apply _
        rw [he_x₀, map_smul, h_id] at hmap
        rw [add_comm, hmap]
        exact WithLp.ofLp_injective 2
          (Prod.ext (by simp [z₀]; ring)
            (by simp [z₀]))
      have hcont_t : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const)
      have h0_mem : WithLp.toLp 2 (g y + (0 : ℝ), y) ∈ normalCylinder a b := by
        convert hy using 1; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      filter_upwards [nhdsWithin_le_nhds ((isOpen_normalCylinder a b).preimage hcont_t |>.mem_nhds
          h0_mem), self_mem_nhdsWithin] with t htcyl htpos
      rw [hpt t]
      exact (hmem_Ω _ htcyl).mpr (by change g y < g y + t; linarith [mem_Ioi.mp htpos])
    let u₁ : EuclideanSpace ℝ (Fin n) :=
      e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
    have hVev : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • u₁ ∈ V' :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
        (by simpa using hV'.mem_nhds hx₀V')
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ' (x₀ + t • u₁) - 0) / t ≤ 0 := by
      filter_upwards [nhdsWithin_le_nhds hVev, hray_Ω, self_mem_nhdsWithin] with
        t htV' htΩ htpos
      have hlt : φ' (x₀ + t • u₁) < 0 :=
        (hchart' ▸ ⟨htV', htΩ⟩ : _ ∈ V' ∩ {z | φ' z < 0}).2
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (mem_Ioi.mp htpos).le
    have hderiv :
        HasDerivAt (fun t : ℝ ↦ φ' (x₀ + t • u₁))
          ⟪gradient φ' x₀, u₁⟫_ℝ 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • u₁) u₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u₁).const_add x₀
      have hφ_at := hasGradientAt_iff_hasFDerivAt.mp
        (hφ'.differentiable (by simp) x₀).hasGradientAt
      have h0 : x₀ + (0 : ℝ) • u₁ = x₀ := by simp
      have hcomp := (h0 ▸ hφ_at).comp_hasDerivAt 0 hlin
      rw [h0, InnerProductSpace.toDual_apply_apply] at hcomp
      exact hcomp
    have hle : ⟪gradient φ' x₀, u₁⟫_ℝ ≤ 0 := by
      have hlim := hderiv.tendsto_slope_zero_right
      have hlim' : Tendsto (fun t : ℝ ↦ (φ' (x₀ + t • u₁) - 0) / t) (𝓝[>] 0)
          (𝓝 ⟪gradient φ' x₀, u₁⟫_ℝ) := by
        simpa [slope, hφ'0, div_eq_inv_mul] using hlim
      exact le_of_tendsto hlim' hslope
    have hfst_id :
        ν.fst = -(‖gradient φ' x₀‖⁻¹ * ⟪gradient φ' x₀, u₁⟫_ℝ) := by
      have h1 : ν.fst = ⟪WithLp.toLp 2 ((1 : ℝ), (0 : E)), ν⟫_ℝ := by
        rw [WithLp.prod_inner_apply]; simp
      rw [h1, show ν = e.linearIsometryEquiv (-p) from rfl,
        ← e.linearIsometryEquiv.symm.inner_map_map,
        e.linearIsometryEquiv.symm_apply_apply]
      change ⟪u₁, -p⟫_ℝ = _
      dsimp only [p]
      rw [hout, inner_neg_right, real_inner_smul_right, real_inner_comm]
    rw [hfst_id, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hle
  have hnorm_vec : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ =
      Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    have hng : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
      rw [gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map]
    have hsq :
        ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ ^ 2 = 1 + ‖fderiv ℝ g y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hng]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfst_val : ν.fst = (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ := by
    have h1 : 1 = ν.fst * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
      calc 1 = ‖ν‖ := hν_norm.symm
        _ = ‖ν.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ := by rw [← hν_eq]
        _ = |ν.fst| * ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ = ν.fst * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
              rw [abs_of_nonneg hfst_nn, hnorm_vec]
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact eq_inv_of_mul_eq_one_left (by linarith)
  rw [← hfst_val]; exact hν_eq

private theorem gaussGreen_c1_local_chart (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1DefiningDomain n Ω)
    {V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsOpen V) (hφ_cd : ContDiff ℝ 1 φ) (hchart : V ∩ Ω = V ∩ {x | φ x < 0})
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 1 g)
    (hcyl_V : e.symm '' normalCylinder a b ⊆ V)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1))
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hFsupp : tsupport F ⊆ e.symm '' normalCylinder a b) :
    ∫ x in Ω, divVec F x =
      ∫ x, ⟪F x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ E = n - 1 := finrank_euclideanSpace_fin
  let G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦ e.linear (F (e.symm z))
  have hG_cd : ContDiff ℝ 1 G :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hF.comp ((affineIsometryEquiv_contDiff e.symm).of_le (by simp)))
  have hG_cs : HasCompactSupport G :=
    (hFc.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero _)
  have hG_supp : tsupport G ⊆ normalCylinder a b := by
    refine (tsupport_comp_subset (map_zero _) _).trans ?_
    refine (tsupport_comp_subset_preimage F e.symm.continuous).trans fun z hz ↦ ?_
    obtain ⟨w, hw, hwz⟩ := hFsupp hz
    rwa [e.symm.injective hwz] at hw
  have hvol : ∫ x in Ω, divVec F x =
      ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap := by
    have hpre : ∫ x in Ω, divVec F x =
        ∫ z in e.symm ⁻¹' Ω,
          LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap := by
      rw [← e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (divVec F) Ω]
      refine setIntegral_congr_fun (hΩ.isOpen.preimage e.symm.continuous).measurableSet
        fun z _ ↦ ?_
      have h1 := divVec_eq_trace_comp_affineIsometryEquiv e
        (hF.differentiable (by simp) (e.symm z))
      simpa [G, e.apply_symm_apply] using h1
    rw [hpre]
    have hS_open : IsOpen {z : WithLp 2 (ℝ × E) | g z.snd < z.fst} :=
      isOpen_lt (hg_cd.continuous.comp (WithLp.continuous_snd 2 ℝ E))
        (WithLp.continuous_fst 2 ℝ E)
    rw [← integral_indicator (hΩ.isOpen.preimage e.symm.continuous).measurableSet,
      ← integral_indicator hS_open.measurableSet]
    congr 1; funext z
    by_cases hzc : z ∈ normalCylinder a b
    · have hiff := hmem_Ω z hzc
      by_cases hzΩ : z ∈ e.symm ⁻¹' Ω
      · rw [indicator_of_mem hzΩ, indicator_of_mem (hiff.mp hzΩ)]
      · rw [indicator_of_notMem hzΩ, indicator_of_notMem (mt hiff.mpr hzΩ)]
    · have hfd0 : fderiv ℝ G z = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hzc (hG_supp h)
      simp [Set.indicator_apply, hfd0]
  rw [hvol, integral_epigraph_trace_fderiv hg_cd hG_cd hG_cs]
  let s : Set E := TauCeti.normalGraphEmbedding g ⁻¹' normalCylinder a b
  have hng_cont : Continuous (TauCeti.normalGraphEmbedding g) :=
    continuous_normalGraphEmbedding hg_cd.continuous
  have hs_meas : MeasurableSet s := ((isOpen_normalCylinder a b).preimage hng_cont).measurableSet
  have hzero_off_s : ∀ y : E, y ∉ s →
      ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ = 0 :=
    fun y hy ↦ by
      have hnot : TauCeti.normalGraphEmbedding g y ∉ tsupport G := fun h ↦ hy (hG_supp h)
      have hG0 : G (WithLp.toLp 2 (g y, y)) = 0 := by
        rw [← normalGraphEmbedding_eq]; exact image_eq_zero_of_notMem_tsupport hnot
      simp [hG0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off_s]
  have hrew : ∫ y in s,
      ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ =
      ∫ y in s, Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
        ⟪F (e.symm (TauCeti.normalGraphEmbedding g y)),
          -c1DefiningOutwardNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))⟫_ℝ := by
    refine setIntegral_congr_fun hs_meas fun y hy ↦ ?_
    have hν := linear_outwardNormal_eq_neg_graphNormal hn hΩ hV hφ_cd hchart hg_cd
      hcyl_V hmem_Ω hmem_fr hy
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hvec : WithLp.toLp 2 ((1 : ℝ), -gradient g y) =
        Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
          e.linear (-c1DefiningOutwardNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))) := by
      rw [hν, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
    rw [← normalGraphEmbedding_eq g y, hvec, real_inner_smul_right, smul_eq_mul]
    congr 1; exact e.linearIsometryEquiv.inner_map_map _ _
  have hgraph :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hs_meas (fun y _ ↦ hg_cd.differentiable (by simp) y)
      (fun z ↦ ⟪F (e.symm z), -c1DefiningOutwardNormal Ω (e.symm z)⟫_ℝ)
  rw [hrew, ← hgraph]
  have himg : TauCeti.normalGraphEmbedding g '' s =
      e.symm ⁻¹' (frontier Ω ∩ e.symm '' normalCylinder a b) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hmem_fr _ hy).mpr (by simp), ⟨TauCeti.normalGraphEmbedding g y, hy, rfl⟩⟩
    · rintro ⟨hzfr, w, hw, hwz⟩
      have hzw : z = w := e.symm.injective hwz.symm
      subst hzw
      have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hw).mp hzfr
      have hng : TauCeti.normalGraphEmbedding g z.snd = z := by
        rw [normalGraphEmbedding_eq]; exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
      exact ⟨z.snd,
        by change z.snd ∈ TauCeti.normalGraphEmbedding g ⁻¹' normalCylinder a b
           rwa [mem_preimage, hng],
        hng⟩
  rw [himg, hfin]
  have hmp : MeasurePreserving e.symm μHE[n - 1] μHE[n - 1] :=
    e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  rw [hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding
    (fun x ↦ ⟪F x, -c1DefiningOutwardNormal Ω x⟫_ℝ)
    (frontier Ω ∩ e.symm '' normalCylinder a b), surfaceMeasure_def]
  have hmeas_cyl : MeasurableSet (e.symm '' normalCylinder a b) :=
    (e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)).measurableSet
  rw [← integral_indicator (isClosed_frontier.measurableSet.inter hmeas_cyl),
    ← integral_neg, ← integral_indicator isClosed_frontier.measurableSet]
  congr 1; funext x
  by_cases hxc : x ∈ e.symm '' normalCylinder a b
  · by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc]
  · have hF0 : F x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxc (hFsupp h)
    by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc, hF0]

private theorem exists_smooth_cutoff_of_isCompact_subset_isOpen
    {K W : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := W ∩ ball 0 R
  obtain ⟨U, hU_open, hKU, hclU⟩ :=
    normal_exists_closure_subset hK.isClosed (hW.inter isOpen_ball) (subset_inter hKW hR)
  have hclU_cpt : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((isBounded_ball.subset inter_subset_right).subset hclU)
  obtain ⟨f, hf0, hf1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hU_open.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hKU) (n := (⊤ : ℕ∞))
  have htsupp : tsupport (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ closure U := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hnotcl
    exact hx (hf0.self_of_nhdsSet _ fun hxU ↦ hnotcl (subset_closure hxU))
  exact ⟨f, f.contMDiff.contDiff,
    HasCompactSupport.of_support_subset_isCompact hclU_cpt ((subset_tsupport _).trans htsupp),
    htsupp.trans (hclU.trans inter_subset_left), hf1⟩

/-- **Gauss–Green Divergence Theorem on `C¹` Bounded Defining Domains**: for `n ≥ 2`,
any `C¹` bounded defining domain `Ω ⊆ ℝⁿ`, and any vector field `F : ℝⁿ → ℝⁿ` that
is `C¹` on an open neighborhood `W` of `closure Ω`,
`∫ x in Ω, divVec F x =
  ∫ x, ⟪F x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω)`. -/
theorem gaussGreen_c1DefiningDomain (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) {W : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : IsOpen W) (hsub : closure Ω ⊆ W) (hF : ContDiffOn ℝ 1 F W) :
    ∫ x in Ω, divVec F x =
      ∫ x, ⟪F x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) := by
  classical
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_c1DefiningDomain hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) := hΩ.isCompact_frontier
  obtain ⟨χ₀, hχ₀_cd, _, hχ₀_W, hχ₀_eq1⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hΩ.isCompact_closure hW hsub
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ₀ x • F x
  have hF₀_cd : ContDiff ℝ 1 F₀ := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hxW : x ∈ W
    · exact ((hχ₀_cd.of_le (by simp)).contDiffAt).smul (hF.contDiffAt (hW.mem_nhds hxW))
    · have hev : F₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds fun h ↦ hxW (hχ₀_W h)]
          with y hy
        simp [F₀, image_eq_zero_of_notMem_tsupport hy]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq hev
  have hdiv_F₀ : ∀ x ∈ Ω, divVec F x = divVec F₀ x := fun x hx ↦ by
    have hev1 : F =ᶠ[𝓝 x] F₀ := by
      filter_upwards [mem_nhdsSet_iff_forall.mp hχ₀_eq1 x (subset_closure hx)] with y hy
      simp [F₀, hy]
    rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
      divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ), hev1.fderiv_eq]
  have hF₀_eq_fr : ∀ x ∈ frontier Ω, F₀ x = F x := fun x hx ↦ by
    have hx1 : χ₀ x = 1 := hχ₀_eq1.self_of_nhdsSet _ (frontier_subset_closure hx)
    simp [F₀, hx1]
  have hchart_at : ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
        (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
        IsOpen V ∧ ContDiff ℝ 1 φ ∧ V ∩ Ω = V ∩ {x | φ x < 0} ∧
        x₀ ∈ e.symm '' normalCylinder a b ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 1 g ∧
        e.symm '' normalCylinder a b ⊆ V ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isC1DefiningDomain_iff n).mp hΩ |>.2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, hcyl_V, -, hmem_Ω, hmem_fr, -⟩ :=
      exists_c1GraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    exact ⟨V, φ, e, g, a, b, hV, hφ, hchart,
      ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩,
      ha, hb, hg_cd, hcyl_V, hmem_Ω, hmem_fr⟩
  choose V φ e g a b hV hφ hchart hx_cyl ha hb hg_cd hcyl_V hmem_Ω hmem_fr using hchart_at
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier Ω ↦ (e x.1 x.2).symm '' normalCylinder (a x.1 x.2) (b x.1 x.2))
    (fun x ↦ (e x.1 x.2).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_cyl x hx⟩)
  let U : Option t → Set (EuclideanSpace ℝ (Fin n)) := fun
    | none => Ω
    | some i => (e i.1.1 i.1.2).symm '' normalCylinder (a i.1.1 i.1.2) (b i.1.1 i.1.2)
  have hU_open : ∀ i : Option t, IsOpen (U i) := by
    rintro (_ | i)
    · exact hΩ.isOpen
    · exact (e i.1.1 i.1.2).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _)
  have hU_bdd : ∀ i : Option t, Bornology.IsBounded (U i) := by
    rintro (_ | i)
    · exact hΩ.isBounded
    · exact (e i.1.1 i.1.2).symm.lipschitzWith.isBounded_image (isBounded_normalCylinder _ _)
  have hU_cov : closure Ω ⊆ ⋃ i : Option t, U i := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩)
      exact mem_iUnion.mpr ⟨some ⟨i, hit⟩, hxi⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_closure U hU_open hU_cov
  have hχ_cs : ∀ i : Option t, HasCompactSupport (χ i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hU_bdd i).subset (hχ i))
  have hχ_sum : ∀ x ∈ closure Ω, ∑ i : Option t, χ i x = 1 := fun x hx ↦ by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
  let Fi : Option t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i x ↦ χ i x • F₀ x
  have hFi_cd : ∀ i, ContDiff ℝ 1 (Fi i) := fun i ↦
    ((χ i).contMDiff.contDiff.of_le (by simp)).smul hF₀_cd
  have hFi_cs : ∀ i, HasCompactSupport (Fi i) := fun i ↦ (hχ_cs i).smul_right
  have hFi_gg : ∀ i : Option t,
      ∫ x in Ω, divVec (Fi i) x =
        ∫ x, ⟪Fi i x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) := by
    rintro (_ | i)
    · have hsupp : tsupport (Fi none) ⊆ Ω := (tsupport_smul_subset_left _ _).trans (hχ none)
      have hdiv0 : ∀ x ∉ Ω, divVec (Fi none) x = 0 := fun x hx ↦ by
        rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
          fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsupp h)]
        simp
      have hlhs : ∫ x in Ω, divVec (Fi none) x = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv0]
        exact integral_divVec_eq_zero (hFi_cd none) (hFi_cs none)
      have hrhs :
          ∫ x, ⟪Fi none x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) = 0 := by
        rw [surfaceMeasure_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
        have hnot : x ∉ tsupport (Fi none) := fun h ↦
          hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hsupp h)
        change ⟪Fi none x, c1DefiningOutwardNormal Ω x⟫_ℝ = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]
      rw [hlhs, hrhs]
    · exact gaussGreen_c1_local_chart hn hΩ (hV i.1.1 i.1.2) (hφ i.1.1 i.1.2)
        (hchart i.1.1 i.1.2) (hg_cd i.1.1 i.1.2) (hcyl_V i.1.1 i.1.2)
        (hmem_Ω i.1.1 i.1.2) (hmem_fr i.1.1 i.1.2) (hFi_cd (some i)) (hFi_cs (some i))
        ((tsupport_smul_subset_left _ _).trans (hχ (some i)))
  have hdiv_sum : ∀ x ∈ Ω, divVec F₀ x = ∑ i : Option t, divVec (Fi i) x := fun x hx ↦ by
    have hev : F₀ =ᶠ[𝓝 x] (fun y ↦ ∑ i : Option t, Fi i y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      simp only [Fi, ← Finset.sum_smul, hχ_sum y (subset_closure hy), one_smul]
    rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
      hev.fderiv_eq, ← divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
      divVec_sum Finset.univ fun i _ ↦ (hFi_cd i).differentiable (by simp) x]
  have hint_vol : ∀ i : Option t, IntegrableOn (divVec (Fi i)) Ω := fun i ↦
    ((continuous_divVec (hFi_cd i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hFi_cs i) fun x hx ↦ by
        by_contra hnot
        exact hx (by
          rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
            fderiv_of_notMem_tsupport ℝ hnot]
          simp))).integrableOn
  have hsurf_int : ∀ i : Option t,
      Integrable (fun x ↦ ⟪Fi i x, c1DefiningOutwardNormal Ω x⟫_ℝ)
        (surfaceMeasure Ω) := fun i ↦ by
    have hcont_on :
        ContinuousOn (fun x ↦ ⟪Fi i x, c1DefiningOutwardNormal Ω x⟫_ℝ) (frontier Ω) :=
      (hFi_cd i).continuous.continuousOn.inner (continuousOn_c1DefiningOutwardNormal hn hΩ)
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hcont_on
    refine Integrable.of_bound ?_ C ?_
    · rw [surfaceMeasure_def]
      exact hcont_on.aestronglyMeasurable isClosed_frontier.measurableSet
    · rw [surfaceMeasure_def]
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      exact hC x hx
  have hvol_eq : ∫ x in Ω, divVec F x = ∑ i : Option t, ∫ x in Ω, divVec (Fi i) x := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_F₀,
      setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_sum,
      integral_finsetSum _ fun i _ ↦ hint_vol i]
  have hsurf_eq : ∫ x, ⟪F x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) =
      ∑ i : Option t,
        ∫ x, ⟪Fi i x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) := by
    rw [← integral_finsetSum _ fun i _ ↦ hsurf_int i, surfaceMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
    simp only [Fi, ← sum_inner, ← Finset.sum_smul, hχ_sum x (frontier_subset_closure hxfr),
      one_smul, hF₀_eq_fr x hxfr]
  rw [hvol_eq, hsurf_eq]
  exact Finset.sum_congr rfl fun i _ ↦ hFi_gg i

/-- **Second Fundamental Form Tangency Identity**: if `N` is differentiable at
`x₀ ∈ frontier Ω`, `v` is differentiable at `x₀`, `v x₀` is tangential
(`⟪v x₀, ν x₀⟫ = 0`), and `⟪N y, v y⟫ = 0` for all `y ∈ frontier Ω`, then
`⟪N x₀, fderiv ℝ v x₀ (v x₀)⟫_ℝ = -⟪fderiv ℝ N x₀ (v x₀), v x₀⟫_ℝ`.
-/
theorem inner_normal_fderiv_tangential (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω)
    {N v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (hN : DifferentiableAt ℝ N x₀) (hv : DifferentiableAt ℝ v x₀)
    (htan : ⟪v x₀, c1DefiningOutwardNormal Ω x₀⟫_ℝ = 0)
    (horth : ∀ y ∈ frontier Ω, ⟪N y, v y⟫_ℝ = 0) :
    ⟪N x₀, fderiv ℝ v x₀ (v x₀)⟫_ℝ =
      -⟪fderiv ℝ N x₀ (v x₀), v x₀⟫_ℝ := by
  obtain ⟨γ, hγ0, hγd, hγfr⟩ := exists_c1_frontier_curve hn hΩ hx₀ htan
  have hev : (fun t ↦ ⟪N (γ t), v (γ t)⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hγfr] with t ht
    exact horth (γ t) ht
  have hd0 : deriv (fun t ↦ ⟪N (γ t), v (γ t)⟫_ℝ) 0 = 0 := by
    rw [hev.deriv_eq]; simp
  have hNγ : HasDerivAt (fun t ↦ N (γ t)) (fderiv ℝ N x₀ (v x₀)) 0 := by
    have h := (hγ0 ▸ hN.hasFDerivAt).comp_hasDerivAt 0 hγd
    rwa [hγ0] at h
  have hvγ : HasDerivAt (fun t ↦ v (γ t)) (fderiv ℝ v x₀ (v x₀)) 0 := by
    have h := (hγ0 ▸ hv.hasFDerivAt).comp_hasDerivAt 0 hγd
    rwa [hγ0] at h
  have hinner := hNγ.inner ℝ hvγ
  rw [hγ0] at hinner
  have hval := hinner.deriv
  linarith

/-- Concrete geometric witness for `gaussGreen_c1DefiningDomain`: applying Gauss–Green to the
identity field on the unit disk `Metric.ball 0 1 ⊆ ℝ²` relates volume and boundary measure:
`2 * (volume (Metric.ball 0 1)).toReal = (surfaceMeasure (Metric.ball 0 1) univ).toReal`. -/
theorem gaussGreen_c1DefiningDomain_ball_id :
    2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal =
      (surfaceMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) univ).toReal := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hΩ : IsC1DefiningDomain 2 Ω := isC1DefiningDomain_ball 0 one_pos
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_c1DefiningDomain (by norm_num) hΩ
  have hgg := gaussGreen_c1DefiningDomain (n := 2) (by norm_num) hΩ isOpen_univ
    (subset_univ _) (contDiff_id.contDiffOn (s := univ))
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2), divVec id x = 2 := fun x ↦ by
    rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ), fderiv_id]
    simp
  have hlhs : ∫ x in Ω, divVec id x = 2 * (volume Ω).toReal := by
    simp_rw [hdiv]
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  have hfr_norm : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    simpa [Ω, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, dist_zero_right] using hx
  have hnu : ∀ x ∈ frontier Ω, c1DefiningOutwardNormal Ω x = x := by
    intro x hx
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (‖y‖ ^ 2 - 1) / 2
    have hφ_cd : ContDiff ℝ 1 φ :=
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2)
    have hφ_grad : ∀ y, gradient φ y = y := fun y ↦ by
      have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ y) y := by
        have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
            (fderivInnerCLM ℝ (y, y) ∘L (ContinuousLinearMap.id ℝ _).prod
              (ContinuousLinearMap.id ℝ _)) y := by
          have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
          simpa only [id_eq, real_inner_self_eq_norm_sq] using h
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - 1) / 2)
            ((2 : ℝ)⁻¹ •
              (fderivInnerCLM ℝ (y, y) ∘L (ContinuousLinearMap.id ℝ _).prod
                (ContinuousLinearMap.id ℝ _))) y := by
          have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - 1) / 2) =
              ((2 : ℝ)⁻¹ • fun x ↦ ‖x‖ ^ 2 - 1) := by
            funext z; simp [div_eq_inv_mul]
          rw [hfun]
          exact (hsq.sub_const 1).const_smul (2 : ℝ)⁻¹
        refine h1.congr_fderiv ?_
        ext w
        simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
          InnerProductSpace.toDual_apply_apply, real_inner_comm y w]
        ring
      rw [gradient, hfd.fderiv, LinearIsometryEquiv.symm_apply_apply]
    have hx1 : ‖x‖ = 1 := hfr_norm x hx
    have hxne : x ≠ 0 := fun h ↦ by simp [h] at hx1
    have hchart : univ ∩ Ω = univ ∩ {y | φ y < 0} := by
      ext y
      simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, Ω, φ,
        Metric.mem_ball, dist_zero_right]
      constructor
      · intro hy
        have hsq : ‖y‖ ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg y)]
          exact hy
        linarith
      · intro hy
        have hsq : ‖y‖ ^ 2 < 1 := by linarith
        rwa [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg y)] at hsq
    have hout := c1DefiningOutwardNormal_eq_of_defining (by norm_num) hΩ.isOpen hx isOpen_univ
      (mem_univ x) hφ_cd (by simp [φ, hx1]) (by rw [hφ_grad]; exact hxne) hchart
    rw [hout, hφ_grad, hx1, inv_one, one_smul]
  have hrhs : ∫ x, ⟪id x, c1DefiningOutwardNormal Ω x⟫_ℝ ∂(surfaceMeasure Ω) =
      (surfaceMeasure Ω univ).toReal := by
    have hcongr : (fun x ↦ ⟪id x, c1DefiningOutwardNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure Ω]
        (fun _ ↦ (1 : ℝ)) := by
      rw [surfaceMeasure_def]
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [id_eq, hnu x hx, real_inner_self_eq_norm_sq, hfr_norm x hx, one_pow]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hlhs, hrhs] at hgg
  exact hgg

end C1GaussGreen

end SmoothBoundary

