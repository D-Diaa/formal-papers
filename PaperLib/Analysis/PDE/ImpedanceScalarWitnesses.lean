module

public import PaperLib.Analysis.PDE.ImpedanceScalarSpace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth Membership and Unit-Ball Witnesses for $H^1_{\mathrm{imp}}$

Classical $C^\infty(\mathbb{R}^3; \mathbb{C})$ membership in `MeasureTheory.MemImpedanceScalarSpace`
on bounded open Gauss--Green domains together with non-constant positive and discontinuous negative
separation witnesses on the unit $3$-ball $B(0, 1)$.

## Main declarations

* `MeasureTheory.memImpedanceScalarSpace_of_contDiff`: smooth membership
  $\varphi \in H^1_{\mathrm{imp}}(\Omega, D)$ for all $\varphi \in C^\infty(\mathbb{R}^3;
  \mathbb{C})$
  on bounded open Gauss--Green domains $(\Omega, D)$.
* `MeasureTheory.memImpedanceScalarSpace_coord_zero_ball3`: positive witness $x \mapsto x_0$ on
  $B(0, 1)$, demonstrating boundary-nonconstant functions in $H^1_{\mathrm{imp}}$.
* `MeasureTheory.exists_nonzero_mem_impedanceScalarGradSubmodule_ball3`: nonzero witness in
  `MeasureTheory.impedanceScalarGradSubmodule` on $B(0, 1)$ with both nonzero interior field and
  nonzero tangential surface gradient trace.
* `MeasureTheory.not_memImpedanceScalarSpace_indicator_halfSpace_ball3`: negative witness
  showing the half-space step indicator $\mathbf{1}_{\{y \mid 0 < y_0\}}$ fails to belong to
  `MeasureTheory.MemImpedanceScalarSpace` on $B(0, 1)$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Classical $C^\infty$ Membership and Unit-$3$-Ball Witnesses -/

section SmoothBridgeAndWitnesses

private lemma continuous_crossVec3C_scalar :
    Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) := by
  change Continuous fun p : Vec3C × Vec3C ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ crossVec3C p.1 p.2 j)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hc1 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have hc2 (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases j
  · exact ((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))
  · exact ((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))
  · exact ((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))

private lemma measurable_realToVec3C_normal_scalar {D : GaussGreenBundle 3}
    (hmeas : Measurable D.outwardNormal) :
    Measurable fun x ↦ realToVec3C (D.outwardNormal x) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ j))).measurable.comp hmeas

private lemma exists_bound_frontier_scalar {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {V : Type*} [NormedAddCommGroup V]
    {f : Euclid3 → V} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ frontier Ω, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hfr : frontier Ω ⊆ closedBall (0 : Euclid3) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨C, fun x hx ↦ hC x (hfr hx)⟩

private lemma memLp_frontier_scalar {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {D : GaussGreenBundle 3} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {V : Type*} [NormedAddCommGroup V] {f : Euclid3 → V} (hf : Continuous f) :
    MemLp f 2 (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hf
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)

private lemma integral_inner_congr_ae_scalar {μ : Measure Euclid3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f g Ψ : Euclid3 → V}
    (h : f =ᵐ[μ] g) : ∫ x, ⟪f x, Ψ x⟫_ℂ ∂μ = ∫ x, ⟪g x, Ψ x⟫_ℂ ∂μ :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma contDiff_classicalGradScalar3C {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (classicalGradScalar3C ψ) := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  change ContDiff ℝ ∞ (partialDerivComplex j ψ)
  rw [funext (partialDerivComplex_apply j ψ)]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
    (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))

private lemma hasFDerivAt_star_scalar {φ : Euclid3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    HasFDerivAt (fun y ↦ star (φ y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ x)) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (hφ.differentiable (by simp) x).hasFDerivAt

private lemma memLp_frontier_tangentialProj3C_contDiff {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {u : Euclid3 → Vec3C} (hu : ContDiff ℝ ∞ u) :
    MemLp (fun x ↦ tangentialProj3C (D.outwardNormal x) (u x)) 2
      (D.boundaryMeasure.restrict (frontier Ω)) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, hmeas_ν, hunit_ν, _⟩
  obtain ⟨C, hC⟩ := exists_bound_frontier_scalar hbdd hu.continuous
  have hν_m := (measurable_realToVec3C_normal_scalar hmeas_ν).aestronglyMeasurable
    (μ := D.boundaryMeasure.restrict (frontier Ω))
  have hmeas : AEStronglyMeasurable (fun x ↦ tangentialProj3C (D.outwardNormal x) (u x))
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    simpa only [tangentialProj3C_apply] using
      continuous_crossVec3C_scalar.comp_aestronglyMeasurable
        (hν_m.prodMk (continuous_crossVec3C_scalar.comp_aestronglyMeasurable
          (hu.continuous.aestronglyMeasurable.prodMk hν_m)))
  refine MemLp.of_bound hmeas (max C 0) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  calc ‖tangentialProj3C (D.outwardNormal x) (u x)‖
    _ ≤ ‖u x‖ := norm_tangentialProj3C_le (hunit_ν x hx) (u x)
    _ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)

private lemma impedanceScalar_contDiff_spec {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {φ : Euclid3 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    let Dφ : Euclid3 → Vec3C := classicalGradScalar3C φ
    let gradΓ : Euclid3 → Vec3C := fun x ↦ tangentialProj3C (D.outwardNormal x) (Dφ x)
    MemLp φ 2 (volume.restrict Ω) ∧
    MemLp φ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
    MemLp Dφ 2 (volume.restrict Ω) ∧
    MemLp gradΓ 2 (D.boundaryMeasure.restrict (frontier Ω)) ∧
    HasWeakGradScalarOn Ω φ Dφ ∧
    (∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ) +
          (∫ x in Ω, star (φ x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
          ∂D.boundaryMeasure) ∧
    (∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
      ⟪realToVec3C (D.outwardNormal x), gradΓ x⟫_ℂ = 0) ∧
    HasTangentialTraceOn Ω D.boundaryMeasure Dφ 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) := by
  have hφ_lp : MemLp φ 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hφ.continuous
  have hφ_bd : MemLp φ 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
    memLp_frontier_scalar hbdd hGG hφ.continuous
  let Dφ : Euclid3 → Vec3C := classicalGradScalar3C φ
  have hDφ_cd : ContDiff ℝ ∞ Dφ := contDiff_classicalGradScalar3C hφ
  let gradΓ : Euclid3 → Vec3C := fun x ↦ tangentialProj3C (D.outwardNormal x) (Dφ x)
  have hDφ_lp : MemLp Dφ 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hDφ_cd.continuous
  have hgradΓ_lp : MemLp gradΓ 2 (D.boundaryMeasure.restrict (frontier Ω)) :=
    memLp_frontier_tangentialProj3C_contDiff hbdd hGG hDφ_cd
  have hwgrad : HasWeakGradScalarOn Ω φ Dφ := by
    intro k
    have h1 := hasComplexMultiIndexWeakDeriv_of_contDiffOn hΩ (unitMultiIndex k)
      ((hφ.of_le (by simp)).contDiffOn)
    refine h1.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ ?_)
    simp only [Dφ, classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im hφ k x,
      multiIndexPartialDeriv_unitMultiIndex]
  have hbd_id : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      (∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ) + (∫ x in Ω, star (φ x) * classicalDivVec3C Ψ x) =
        ∫ x in frontier Ω,
          star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ ∂D.boundaryMeasure := by
    intro Ψ hΨ
    let F : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦ star (φ x) * Ψ x j
    have hF_cd : ContDiff ℝ ∞ F :=
      contDiff_piLp' 2 fun j ↦
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ).mul
          ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hΨ)
    have hF_re : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).re) :=
      contDiff_piLp' 2 fun j ↦
        Complex.reCLM.contDiff.comp
          ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
            (hF_cd.of_le (by simp)))
    have hF_im : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).im) :=
      contDiff_piLp' 2 fun j ↦
        Complex.imCLM.contDiff.comp
          ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
            (hF_cd.of_le (by simp)))
    rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, _, h_gg⟩
    obtain ⟨_, _, heq_re⟩ := h_gg _ hF_re
    obtain ⟨_, _, heq_im⟩ := h_gg _ hF_im
    have hleib (x : Euclid3) :
        classicalDivVec3C F x = ⟪Dφ x, Ψ x⟫_ℂ + star (φ x) * classicalDivVec3C Ψ x := by
      rw [classicalDivVec3C_apply, PiLp.inner_apply]
      have hterm (j : Fin 3) :
          partialDerivComplex j (fun y ↦ F y j) x =
            star (partialDerivComplex j φ x) * Ψ x j +
              star (φ x) * partialDerivComplex j (fun y ↦ Ψ y j) x := by
        have hdΨ : HasFDerivAt (fun y ↦ Ψ y j) (fderiv ℝ (fun y ↦ Ψ y j) x) x :=
          (((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
            hΨ).differentiable (by simp) x).hasFDerivAt
        change fderiv ℝ (fun y ↦ star (φ y) * Ψ y j) x (EuclideanSpace.single j 1) = _
        rw [((hasFDerivAt_star_scalar hφ x).fun_mul hdΨ).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def,
          smul_eq_mul, partialDerivComplex_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Dφ, classicalGradScalar3C_apply, RCLike.inner_apply, mul_comm]
    have hdiv_split (x : Euclid3) :
        classicalDivVec3C F x =
          (fderivDivergence (fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F y j).re) x : ℂ) +
            Complex.I *
              (fderivDivergence (fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F y j).im) x : ℂ) := by
      rw [classicalDivVec3C_apply, fderivDivergence_apply, fderivDivergence_apply]
      push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
        ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ).mul
          ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
            hΨ)).differentiable (by simp) x
      have hre_f : fderiv ℝ (fun y ↦ (F y j).re) x =
          Complex.reCLM.comp (fderiv ℝ (fun y ↦ F y j) x) :=
        (Complex.reCLM.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv
      have him_f : fderiv ℝ (fun y ↦ (F y j).im) x =
          Complex.imCLM.comp (fderiv ℝ (fun y ↦ F y j) x) :=
        (Complex.imCLM.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv
      apply Complex.ext
      · simpa [partialDerivComplex_apply] using
          (congrArg (· (EuclideanSpace.single j 1)) hre_f).symm
      · simpa [partialDerivComplex_apply] using
          (congrArg (· (EuclideanSpace.single j 1)) him_f).symm
    have hbd_F (x : Euclid3) :
        ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ =
          star (φ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [F, RCLike.inner_apply]; ring
    have hbd_split (x : Euclid3) :
        ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ =
          (⟪WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).re, D.outwardNormal x⟫_ℝ : ℂ) +
            Complex.I * (⟪WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).im, D.outwardNormal x⟫_ℝ : ℂ) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
      push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Complex.ext ?_ ?_ <;>
        simp [RCLike.inner_apply, mul_comm]
    have hint1 : IntegrableOn (fun x ↦ ⟪Dφ x, Ψ x⟫_ℂ) Ω volume :=
      integrableOn_of_continuous_on_bounded hbdd (hDφ_cd.continuous.inner hΨ.continuous)
    have hint2 : IntegrableOn (fun x ↦ star (φ x) * classicalDivVec3C Ψ x) Ω volume :=
      integrableOn_of_continuous_on_bounded hbdd
        ((continuous_star.comp hφ.continuous).mul (contDiff_classicalDivVec3C hΨ).continuous)
    obtain ⟨hd_re0, hb_re0, _⟩ := h_gg _ hF_re
    obtain ⟨hd_im0, hb_im0, _⟩ := h_gg _ hF_im
    have hd_re : Integrable (fun x ↦ ((fderivDivergence
        (fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F y j).re) x : ℝ) : ℂ)) (volume.restrict Ω) :=
      Complex.ofRealCLM.integrable_comp hd_re0
    have hd_im : Integrable (fun x ↦ Complex.I * ((fderivDivergence
        (fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (F y j).im) x : ℝ) : ℂ)) (volume.restrict Ω) :=
      (Complex.ofRealCLM.integrable_comp hd_im0).const_mul Complex.I
    have hb_re : Integrable (fun x ↦ ((⟪WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).re,
        D.outwardNormal x⟫_ℝ : ℝ) : ℂ)) (D.boundaryMeasure.restrict (frontier Ω)) :=
      Complex.ofRealCLM.integrable_comp hb_re0
    have hb_im : Integrable (fun x ↦ Complex.I * ((⟪WithLp.toLp 2 fun j : Fin 3 ↦ (F x j).im,
        D.outwardNormal x⟫_ℝ : ℝ) : ℂ)) (D.boundaryMeasure.restrict (frontier Ω)) :=
      (Complex.ofRealCLM.integrable_comp hb_im0).const_mul Complex.I
    have ho {μ : Measure Euclid3} (g : Euclid3 → ℝ) :
        (∫ x, (g x : ℂ) ∂μ) = ((∫ x, g x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [← integral_add hint1 hint2, ← funext hleib, funext hdiv_split, integral_add hd_re hd_im,
      integral_const_mul, ho, ho, heq_re, heq_im, ← ho, ← ho, ← integral_const_mul,
      ← integral_add hb_re hb_im, ← funext hbd_split, funext hbd_F]
  have htan_gradΓ : ∀ᵐ x ∂D.boundaryMeasure.restrict (frontier Ω),
      ⟪realToVec3C (D.outwardNormal x), gradΓ x⟫_ℂ = 0 := by
    filter_upwards with x
    exact inner_realToVec3C_tangentialProj3C (D.outwardNormal x) (Dφ x)
  have htr_Dφ : HasTangentialTraceOn Ω D.boundaryMeasure Dφ 0
      (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) := by
    have h := hasTangentialTraceOn_of_contDiff hΩ hbdd hGG hDφ_cd
    have hcurl0 : classicalCurlVec3C Dφ = 0 := by
      ext x j
      rw [classicalCurlVec3C_classicalGradScalar3C (hφ.of_le (by simp)) x]; rfl
    rw [hcurl0] at h
    rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, hunit_ν, _⟩
    have hlam_ae : (fun x ↦ crossVec3C (Dφ x) (realToVec3C (D.outwardNormal x)))
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) := by
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      rw [← twistedTangential3C_apply]
      exact (twistedTangential3C_tangentialProj3C (hunit_ν x hx) (Dφ x)).symm
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.congr hlam_ae, fun Φ hΦ ↦ ?_⟩
    rw [h.2.2.2.2 Φ hΦ]
    exact integral_inner_congr_ae_scalar hlam_ae
  exact ⟨hφ_lp, hφ_bd, hDφ_lp, hgradΓ_lp, hwgrad, hbd_id, htan_gradΓ, htr_Dφ⟩

/-- Every globally smooth scalar function $\varphi \in C^\infty(\mathbb{R}^3; \mathbb{C})$ belongs
to `MemImpedanceScalarSpace Ω D` on any bounded open Gauss--Green domain $(\Omega, D)$. -/
theorem memImpedanceScalarSpace_of_contDiff {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {φ : Euclid3 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemImpedanceScalarSpace Ω D φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := impedanceScalar_contDiff_spec hΩ hbdd hGG hφ
  exact (memImpedanceScalarSpace_iff Ω D φ).mpr ⟨h1, h2, _, _, h3, h4, h5, h6, h7, h8⟩

/-- Non-constant positive witness on $B(0, 1)$: the coordinate linear potential
$\varphi(x) = (x_0 : \mathbb{C})$ belongs to `MemImpedanceScalarSpace (ball 0 1)
(ballGaussGreenBundle3 0 1)`, demonstrating that $H^1_{\mathrm{imp}}$ includes non-constant
functions on the boundary $\partial B(0, 1)$. -/
theorem memImpedanceScalarSpace_coord_zero_ball3 :
    MemImpedanceScalarSpace (ball (0 : Euclid3) 1) (ballGaussGreenBundle3 0 1)
      (fun x ↦ (x 0 : ℂ)) :=
  memImpedanceScalarSpace_of_contDiff isOpen_ball isBounded_ball
    (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one)
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff)

/-- Non-vacuity positive witness for the gradient subspace `impedanceScalarGradSubmodule`:
the gradient $\nabla \varphi$ of $\varphi(x) = x_0$ on $B(0, 1)$ yields a nonzero element
of `impedanceScalarGradSubmodule isBounded_ball (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one)`
with both nonzero interior field and nonzero tangential surface gradient trace. -/
theorem exists_nonzero_mem_impedanceScalarGradSubmodule_ball3 :
    ∃ w ∈ impedanceScalarGradSubmodule (Ω := ball (0 : Euclid3) 1) isBounded_ball
        (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one),
      impedanceMaxwellFieldCLM isBounded_ball (ballGaussGreenBundle3 0 1) w ≠ 0 ∧
      impedanceMaxwellTraceCLM isBounded_ball (ballGaussGreenBundle3 0 1) w ≠ 0 := by
  let Ω : Set Euclid3 := ball (0 : Euclid3) 1
  let D : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
  have hGG := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let φ₀ : Euclid3 → ℂ := fun x ↦ (x 0 : ℂ)
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff
  let Dφ : Euclid3 → Vec3C := classicalGradScalar3C φ₀
  let gradΓ : Euclid3 → Vec3C := fun x ↦ tangentialProj3C (D.outwardNormal x) (Dφ x)
  obtain ⟨hφ_lp, hφ_bd, hDφ_lp, hgradΓ_lp, hwgrad, hbd, htan, htr⟩ :=
    impedanceScalar_contDiff_spec isOpen_ball isBounded_ball hGG hφ₀_cd
  let Q : ImpedanceScalarAmbient Ω D :=
    WithLp.toLp 2 (WithLp.toLp 2 (hφ_lp.toLp φ₀, hDφ_lp.toLp Dφ),
      WithLp.toLp 2 (hφ_bd.toLp φ₀, hgradΓ_lp.toLp gradΓ))
  have hQ_mem : Q ∈ impedanceScalarSubmodule isBounded_ball hGG := by
    have hgrad_Q : HasWeakGradScalarOn Ω (Q.ofLp.1.ofLp.1 : Euclid3 → ℂ)
        (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) := fun k ↦
      (hwgrad k).congr_ae hφ_lp.coeFn_toLp.symm
        (hDφ_lp.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v k) hx)
    have hbd_Q : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
        (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) +
            (∫ x in Ω, star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x) =
          ∫ x in frontier Ω,
            star (Q.ofLp.2.ofLp.1 x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ
            ∂D.boundaryMeasure := by
      intro Ψ hΨ
      have h1 : (∫ x in Ω, ⟪Q.ofLp.1.ofLp.2 x, Ψ x⟫_ℂ) = ∫ x in Ω, ⟪Dφ x, Ψ x⟫_ℂ :=
        integral_inner_congr_ae_scalar hDφ_lp.coeFn_toLp
      have h2_ae : (fun x ↦ star (Q.ofLp.1.ofLp.1 x) * classicalDivVec3C Ψ x)
          =ᵐ[volume.restrict Ω] (fun x ↦ star (φ₀ x) * classicalDivVec3C Ψ x) :=
        hφ_lp.coeFn_toLp.mono fun x hx ↦ by
          change star ((hφ_lp.toLp φ₀) x) * classicalDivVec3C Ψ x = _
          rw [hx]
      have h3_ae : (fun x ↦ star (Q.ofLp.2.ofLp.1 x) *
            ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ)
          =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
          (fun x ↦ star (φ₀ x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ) :=
        hφ_bd.coeFn_toLp.mono fun x hx ↦ by
          change star ((hφ_bd.toLp φ₀) x) * ⟪realToVec3C (D.outwardNormal x), Ψ x⟫_ℂ = _
          rw [hx]
      rw [h1, integral_congr_ae h2_ae, integral_congr_ae h3_ae, hbd Ψ hΨ]
    have htan_Q : Q.ofLp.2.ofLp.2 ∈ tangentialBoundaryL2Submodule Ω D := by
      rw [mem_tangentialBoundaryL2Submodule_iff]
      filter_upwards [hgradΓ_lp.coeFn_toLp, htan] with x hx h0
      change ⟪realToVec3C (D.outwardNormal x), (hgradΓ_lp.toLp gradΓ) x⟫_ℂ = 0
      rw [hx, h0]
    have hlam_ae : (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x))
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)]
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (gradΓ x)) :=
      hgradΓ_lp.coeFn_toLp.mono fun x hx ↦ by
        change twistedTangential3C (D.outwardNormal x) ((hgradΓ_lp.toLp gradΓ) x) = _
        rw [hx]
    have htr_Q : HasTangentialTraceOn Ω D.boundaryMeasure (Q.ofLp.1.ofLp.2 : Euclid3 → Vec3C) 0
        (fun x ↦ twistedTangential3C (D.outwardNormal x) (Q.ofLp.2.ofLp.2 x)) := by
      refine ⟨Lp.memLp _, MemLp.zero,
        ⟨Lp.locallyIntegrableOn _ one_le_two, locallyIntegrableOn_zero, fun Φ hΦ ↦ by
          rw [integral_inner_congr_ae_scalar hDφ_lp.coeFn_toLp]
          exact htr.2.2.1.2.2 Φ hΦ⟩,
        htr.2.2.2.1.congr hlam_ae.symm, fun Φ hΦ ↦ ?_⟩
      rw [integral_inner_congr_ae_scalar hDφ_lp.coeFn_toLp,
        integral_inner_congr_ae_scalar hlam_ae]
      exact htr.2.2.2.2 Φ hΦ
    exact mem_impedanceScalarSubmodule_iff.mpr ⟨hgrad_Q, hbd_Q, htan_Q, htr_Q⟩
  let qSub : impedanceScalarSubmodule isBounded_ball hGG := ⟨Q, hQ_mem⟩
  refine ⟨impedanceScalarGradToXImpCLM isBounded_ball hGG qSub,
    mem_impedanceScalarGradSubmodule_iff.mpr ⟨qSub, rfl⟩, ?_, ?_⟩
  · intro hzero
    rw [impedanceScalarGradToXImpCLM_apply, impedanceMaxwellFieldCLM_apply] at hzero
    have h0 : (hDφ_lp.toLp Dφ : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] 0 := by
      have h1 : hDφ_lp.toLp Dφ = 0 := hzero
      rw [h1]; exact Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
    have hDφ_cont : Continuous Dφ := (contDiff_classicalGradScalar3C hφ₀_cd).continuous
    have heq := Measure.eqOn_open_of_ae_eq (hDφ_lp.coeFn_toLp.symm.trans h0) isOpen_ball
      hDφ_cont.continuousOn continuousOn_const (mem_ball_self zero_lt_one)
    have h00 := congrArg (fun v : Vec3C ↦ v 0) heq
    have hder : Dφ 0 0 = 1 := by
      have hdx : HasFDerivAt φ₀ (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ))
          (0 : Euclid3) :=
        Complex.ofRealCLM.hasFDerivAt.comp (0 : Euclid3)
          (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
      rw [classicalGradScalar3C_apply, partialDerivComplex_apply, hdx.fderiv]
      simp
    rw [hder] at h00
    simp at h00
  · intro hzero
    rw [impedanceScalarGradToXImpCLM_apply, impedanceMaxwellTraceCLM_apply] at hzero
    have h0 : (hgradΓ_lp.toLp gradΓ : Euclid3 → Vec3C)
        =ᵐ[D.boundaryMeasure.restrict (frontier Ω)] 0 := by
      have h1 : hgradΓ_lp.toLp gradΓ = 0 := hzero
      rw [h1]; exact Lp.coeFn_zero Vec3C 2 (D.boundaryMeasure.restrict (frontier Ω))
    have hzero_grad : gradΓ =ᵐ[D.boundaryMeasure.restrict (frontier Ω)] 0 :=
      hgradΓ_lp.coeFn_toLp.symm.trans h0
    let Ψ : Euclid3 → Vec3C := fun x ↦ (x 2 : ℂ) • EuclideanSpace.single 1 (1 : ℂ)
    have hΨ_cd : ContDiff ℝ ∞ Ψ :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)).contDiff.smul
        contDiff_const
    have h_curl_Ψ : classicalCurlVec3C Ψ = fun _ ↦ -(EuclideanSpace.single 0 (1 : ℂ) : Vec3C) := by
      ext x j
      have hdx (k : Fin 3) : HasFDerivAt (fun y ↦ Ψ y k)
          (if k = 1 then Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)
            else 0) x := by
        fin_cases k
        · simpa [Ψ] using hasFDerivAt_const (0 : ℂ) x
        · convert (Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)).hasFDerivAt
            using 1
          · ext y
            simp [Ψ]
          · simp
        · simpa [Ψ] using hasFDerivAt_const (0 : ℂ) x
      fin_cases j
      · change partialDerivComplex 1 (fun y ↦ Ψ y 2) x -
            partialDerivComplex 2 (fun y ↦ Ψ y 1) x = _
        rw [partialDerivComplex_apply, partialDerivComplex_apply, (hdx 2).fderiv, (hdx 1).fderiv]
        simp
      · change partialDerivComplex 2 (fun y ↦ Ψ y 0) x -
            partialDerivComplex 0 (fun y ↦ Ψ y 2) x = _
        rw [partialDerivComplex_apply, partialDerivComplex_apply, (hdx 0).fderiv, (hdx 2).fderiv]
        simp
      · change partialDerivComplex 0 (fun y ↦ Ψ y 1) x -
            partialDerivComplex 1 (fun y ↦ Ψ y 0) x = _
        rw [partialDerivComplex_apply, partialDerivComplex_apply, (hdx 1).fderiv, (hdx 0).fderiv]
        simp
    have h_dφ_e0 : Dφ = fun _ ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C) := by
      ext x j
      have hdx : HasFDerivAt φ₀ (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ))
          x :=
        Complex.ofRealCLM.hasFDerivAt.comp x
          (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
      change partialDerivComplex j φ₀ x = _
      rw [partialDerivComplex_apply, hdx.fderiv]
      fin_cases j <;> simp
    have h_htr_Ψ := htr.2.2.2.2 Ψ hΨ_cd
    change (∫ x in Ω, ⟪Dφ x, classicalCurlVec3C Ψ x⟫_ℂ) -
        (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Ψ x⟫_ℂ) =
      ∫ x in frontier Ω,
        ⟪twistedTangential3C (D.outwardNormal x) (gradΓ x), Ψ x⟫_ℂ ∂D.boundaryMeasure
      at h_htr_Ψ
    rw [h_curl_Ψ, h_dφ_e0] at h_htr_Ψ
    have h_rhs_zero : (∫ x in frontier Ω,
        ⟪twistedTangential3C (D.outwardNormal x) (gradΓ x), Ψ x⟫_ℂ ∂D.boundaryMeasure) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero_grad] with x hx
      rw [hx, Pi.zero_apply, twistedTangential3C_zero, inner_zero_left, Pi.zero_apply]
    have h_lhs_eq : (∫ _x in Ω,
          ⟪(EuclideanSpace.single 0 (1 : ℂ) : Vec3C),
            -(EuclideanSpace.single 0 (1 : ℂ) : Vec3C)⟫_ℂ) =
        -((volume Ω).toReal : ℂ) := by
      have hin : ⟪(EuclideanSpace.single 0 (1 : ℂ) : Vec3C),
          -(EuclideanSpace.single 0 (1 : ℂ) : Vec3C)⟫_ℂ = -1 := by
        rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]
        simp
      rw [hin, setIntegral_const, Complex.real_smul, Measure.real]
      ring
    have h_vol_zero : -((volume Ω).toReal : ℂ) = 0 := by
      have hz : (∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Ψ x⟫_ℂ) = 0 := by simp
      rw [hz, sub_zero, h_lhs_eq, h_rhs_zero] at h_htr_Ψ
      exact h_htr_Ψ
    have hvol : 0 < (volume Ω).toReal :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
        measure_ball_lt_top.ne
    have h_re := congrArg Complex.re h_vol_zero
    simp at h_re
    linarith

/-- Negative separation witness on $B(0, 1)$: the half-space step indicator
$\varphi(x) = \mathbf{1}_{\{y \mid 0 < y_0\}}(x)$ does not belong to
`MemImpedanceScalarSpace (ball 0 1) (ballGaussGreenBundle3 0 1)` because it fails to admit a
weak interior gradient in $H^1(B(0, 1))$. -/
theorem not_memImpedanceScalarSpace_indicator_halfSpace_ball3 :
    ¬ MemImpedanceScalarSpace (ball (0 : Euclid3) 1) (ballGaussGreenBundle3 0 1)
      (Set.indicator {x : Euclid3 | 0 < x 0} fun _ ↦ (1 : ℂ)) := by
  intro hmem
  rcases (memImpedanceScalarSpace_iff _ _ _).mp hmem with ⟨_, _, Dφ, _, _, _, hwgrad, -, -, -⟩
  let Ω : Set Euclid3 := ball (0 : Euclid3) 1
  let H : Set Euclid3 := {x : Euclid3 | 0 < x 0}
  let φ : Euclid3 → ℂ := Set.indicator H fun _ ↦ 1
  have hre0 : HasMultiIndexWeakDeriv Ω (unitMultiIndex 0) (fun x ↦ (φ x).re)
      (fun x ↦ (Dφ x 0).re) := (hwgrad 0).1
  have hpos_open : IsOpen (Ω ∩ H) := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).continuous)
  have hzero_pos : (fun x ↦ (Dφ x 0).re) =ᵐ[volume.restrict (Ω ∩ H)] 0 := by
    have hsub : HasMultiIndexWeakDeriv (Ω ∩ H) (unitMultiIndex 0) (fun x ↦ (φ x).re)
        (fun x ↦ (Dφ x 0).re) := hre0.mono inter_subset_left
    have hone : (fun x ↦ (φ x).re) =ᵐ[volume.restrict (Ω ∩ H)] (fun _ ↦ 1) := by
      refine ae_restrict_of_forall_mem hpos_open.measurableSet fun x hx ↦ ?_
      simp [φ, hx.2]
    have hwd_one : HasMultiIndexWeakDeriv (Ω ∩ H) (unitMultiIndex 0) (fun _ ↦ (1 : ℝ)) 0 := by
      have h := hasMultiIndexWeakDeriv_of_contDiffOn hpos_open (unitMultiIndex 0)
        (contDiff_const (c := (1 : ℝ))).contDiffOn
      refine h.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ ?_)
      simp [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
    exact (hsub.congr_ae hone EventuallyEq.rfl).ae_eq hpos_open hwd_one
  have hneg_open : IsOpen (Ω ∩ {x : Euclid3 | x 0 < 0}) := isOpen_ball.inter
    (isOpen_lt (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).continuous continuous_const)
  have hzero_neg : (fun x ↦ (Dφ x 0).re) =ᵐ[volume.restrict (Ω ∩ {x : Euclid3 | x 0 < 0})] 0 := by
    have hsub : HasMultiIndexWeakDeriv (Ω ∩ {x : Euclid3 | x 0 < 0}) (unitMultiIndex 0)
        (fun x ↦ (φ x).re) (fun x ↦ (Dφ x 0).re) := hre0.mono inter_subset_left
    have hzero_on : (fun x ↦ (φ x).re) =ᵐ[volume.restrict (Ω ∩ {x : Euclid3 | x 0 < 0})] 0 := by
      refine ae_restrict_of_forall_mem hneg_open.measurableSet fun x hx ↦ ?_
      have hx_lt : x 0 < 0 := hx.2
      have hnot : x ∉ H := fun hxH : 0 < x 0 ↦ hx_lt.asymm hxH
      simp [φ, hnot]
    have hwd_zero : HasMultiIndexWeakDeriv (Ω ∩ {x : Euclid3 | x 0 < 0}) (unitMultiIndex 0)
        (0 : Euclid3 → ℝ) 0 := by
      have h := hasMultiIndexWeakDeriv_of_contDiffOn hneg_open (unitMultiIndex 0)
        (contDiff_const (c := (0 : ℝ))).contDiffOn
      refine h.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x ↦ ?_)
      simp [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
    exact (hsub.congr_ae hzero_on EventuallyEq.rfl).ae_eq hneg_open hwd_zero
  have hnull_plane : volume {x : Euclid3 | x 0 = 0} = 0 := by
    let p : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hne : LinearMap.ker p.toLinearMap ≠ ⊤ := by
      intro htop
      have hx : (EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ LinearMap.ker p.toLinearMap :=
        htop ▸ Submodule.mem_top
      simp [p] at hx
    exact Measure.addHaar_submodule volume (LinearMap.ker p.toLinearMap) hne
  have hzero_all : (fun x ↦ (Dφ x 0).re) =ᵐ[volume.restrict Ω] 0 := by
    change ∀ᵐ x ∂volume.restrict (ball (0 : Euclid3) 1), (Dφ x 0).re = 0
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    have h1 : ∀ᵐ x ∂volume, x ∈ Ω ∩ H → (Dφ x 0).re = 0 :=
      (ae_restrict_iff' hpos_open.measurableSet).mp hzero_pos
    have h2 : ∀ᵐ x ∂volume, x ∈ Ω ∩ {x : Euclid3 | x 0 < 0} → (Dφ x 0).re = 0 :=
      (ae_restrict_iff' hneg_open.measurableSet).mp hzero_neg
    have h3 : ∀ᵐ x ∂volume, x ∉ {x : Euclid3 | x 0 = 0} :=
      ae_iff.mpr (by simpa using hnull_plane)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hxΩ
    rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
    · exact hx2 ⟨hxΩ, hlt⟩
    · exact False.elim (hx3 heq)
    · exact hx1 ⟨hxΩ, hgt⟩
  obtain ⟨χ₁, hχ₁_cd, _, hχ₁_one, hχ₁_s, hχ₁_sub⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_singleton (x := (0 : ℝ)))
      (isOpen_Ioo (a := (-1 / 2 : ℝ)) (b := 1 / 2))
      (singleton_subset_iff.mpr (by norm_num))
  obtain ⟨χ₂, hχ₂_cd, hχ₂_range, hχ₂_one, hχ₂_s, hχ₂_sub⟩ :=
    IsCompact.exists_contDiff_cutoff (isCompact_singleton (x := (0 : ℝ)))
      (isOpen_Ioo (a := (-1 / 4 : ℝ)) (b := 1 / 4))
      (singleton_subset_iff.mpr (by norm_num))
  let η : Euclid3 → ℝ := fun x ↦ χ₁ (x 0) * χ₂ (x 1) * χ₂ (x 2)
  have hη_cd : ContDiff ℝ ∞ η :=
    ((hχ₁_cd.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff).mul
      (hχ₂_cd.comp (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff)).mul
      (hχ₂_cd.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).contDiff)
  have hη_sub_box : ∀ x ∈ tsupport η, x 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      x 1 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ x 2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    intro x hx
    have hη_sup : Function.support η ⊆
        {y | y 0 ∈ tsupport χ₁} ∩ ({y | y 1 ∈ tsupport χ₂} ∩ {y | y 2 ∈ tsupport χ₂}) := by
      intro y hy
      rw [Function.mem_support] at hy
      refine ⟨subset_tsupport χ₁ fun h0 ↦ hy (by simp [η, h0]),
        subset_tsupport χ₂ fun h1 ↦ hy (by simp [η, h1]),
        subset_tsupport χ₂ fun h2 ↦ hy (by simp [η, h2])⟩
    have hclosed : IsClosed
        ({y : Euclid3 | y 0 ∈ tsupport χ₁} ∩
          ({y : Euclid3 | y 1 ∈ tsupport χ₂} ∩ {y : Euclid3 | y 2 ∈ tsupport χ₂})) :=
      ((isClosed_tsupport χ₁).preimage
        (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).continuous).inter
        (((isClosed_tsupport χ₂).preimage
          (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).continuous).inter
          ((isClosed_tsupport χ₂).preimage
            (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).continuous))
    have hmem := closure_minimal hη_sup hclosed hx
    exact ⟨hχ₁_sub hmem.1, hχ₂_sub hmem.2.1, hχ₂_sub hmem.2.2⟩
  have hη_sub_Ω : tsupport η ⊆ Ω := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := hη_sub_box x hx
    rw [mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    nlinarith [norm_nonneg x]
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 1)
      ((subset_tsupport η).trans (hη_sub_Ω.trans Metric.ball_subset_closedBall))
  have hη_test : IsSmoothCompactSupportedOn Ω η := ⟨hη_supp, hη_cd, hη_sub_Ω⟩
  have hpair := hre0.2.2 η hη_test
  have hrhs0 : (-1 : ℝ) ^ multiIndexAbs (unitMultiIndex (n := 3) 0) *
      ∫ x in Ω, (Dφ x 0).re * η x = 0 := by
    have hae : (fun x ↦ (Dφ x 0).re * η x) =ᵐ[volume.restrict Ω] 0 :=
      hzero_all.mono fun x hx ↦ by simp [show (Dφ x 0).re = 0 from hx]
    rw [integral_eq_zero_of_ae hae, mul_zero]
  rw [multiIndexPartialDeriv_unitMultiIndex, hrhs0] at hpair
  have h_part0_eq : partialDerivReal 0 η =
      fun x ↦ deriv χ₁ (x 0) * (χ₂ (x 1) * χ₂ (x 2)) := by
    ext x
    let p0 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    have h0 : HasFDerivAt (fun y ↦ χ₁ (y 0)) ((deriv χ₁ (x 0)) • p0) x :=
      ((hχ₁_cd.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x p0.hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ χ₂ (y 1)) ((deriv χ₂ (x 1)) • p1) x :=
      ((hχ₂_cd.differentiable (by simp) (x 1)).hasDerivAt).comp_hasFDerivAt x p1.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ χ₂ (y 2)) ((deriv χ₂ (x 2)) • p2) x :=
      ((hχ₂_cd.differentiable (by simp) (x 2)).hasDerivAt).comp_hasFDerivAt x p2.hasFDerivAt
    have h_eta : HasFDerivAt η _ x := (h0.mul h1).mul h2
    rw [partialDerivReal_apply, h_eta.fderiv]
    simp [p0, p1, p2]
    ring
  have h_int_eq_univ : (∫ x in Ω, (φ x).re * partialDerivReal 0 η x) =
      ∫ x : Euclid3, (φ x).re * (deriv χ₁ (x 0) * (χ₂ (x 1) * χ₂ (x 2))) := by
    have h_eq : (fun x : Euclid3 ↦ (φ x).re * (deriv χ₁ (x 0) * (χ₂ (x 1) * χ₂ (x 2)))) =
        fun x ↦ (φ x).re * partialDerivReal 0 η x := by
      ext x; rw [h_part0_eq]
    rw [h_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have h0 : partialDerivReal 0 η x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := partialDerivReal 0 η) fun hm ↦
        hx (hη_sub_Ω (tsupport_partialDerivReal_subset 0 η hm))
    rw [h0, mul_zero]
  rw [h_int_eq_univ] at hpair
  let e : Euclid3 ≃ᵐ (ℝ × ℝ × ℝ) :=
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ ↦ ℝ))
  have he_mp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
        volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
    have h3 : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ ↦ ℝ))
        (volume.prod (volume : Measure (Fin 2 → ℝ))) (volume.prod (volume.prod volume)) :=
      (MeasurePreserving.id volume).prod (volume_preserving_piFinTwo fun _ ↦ ℝ)
    exact (h3.comp h2).comp h1
  have h_prod_eq : (∫ x : Euclid3, (φ x).re * (deriv χ₁ (x 0) * (χ₂ (x 1) * χ₂ (x 2)))) =
      (∫ x₀ : ℝ, (if 0 < x₀ then (1 : ℝ) else 0) * deriv χ₁ x₀) *
        ((∫ x₁ : ℝ, χ₂ x₁) * (∫ x₂ : ℝ, χ₂ x₂)) := by
    have h_rewrite : (fun x : Euclid3 ↦ (φ x).re * (deriv χ₁ (x 0) * (χ₂ (x 1) * χ₂ (x 2)))) =
        fun x ↦ ((if 0 < (e x).1 then (1 : ℝ) else 0) * deriv χ₁ (e x).1) *
          (χ₂ (e x).2.1 * χ₂ (e x).2.2) := by
      ext x
      have h0 : (e x).1 = x 0 := rfl
      have h1 : (e x).2.1 = x 1 := rfl
      have h2 : (e x).2.2 = x 2 := rfl
      rw [h0, h1, h2]
      by_cases hx : 0 < x 0 <;> simp [φ, H, hx]
    rw [h_rewrite, he_mp.integral_comp e.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ ↦
        ((if 0 < p.1 then (1 : ℝ) else 0) * deriv χ₁ p.1) * (χ₂ p.2.1 * χ₂ p.2.2)),
      integral_prod_mul (f := fun t : ℝ ↦ (if 0 < t then (1 : ℝ) else 0) * deriv χ₁ t)
        (g := fun q : ℝ × ℝ ↦ χ₂ q.1 * χ₂ q.2),
      integral_prod_mul (f := χ₂) (g := χ₂)]
  rw [h_prod_eq] at hpair
  have h_pos_χ₂ : 0 < ∫ x₁ : ℝ, χ₂ x₁ := by
    have hnn : ∀ x₁ : ℝ, 0 ≤ χ₂ x₁ := fun x₁ ↦ (hχ₂_range (mem_range_self x₁)).1
    have hint : Integrable χ₂ volume := hχ₂_cd.continuous.integrable_of_hasCompactSupport hχ₂_s
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnn) hint]
    have hχ₂_0 : χ₂ 0 = 1 := interior_subset (hχ₂_one rfl)
    exact hχ₂_cd.continuous.isOpen_support.measure_pos volume
      ⟨0, by simp [Function.mem_support, hχ₂_0]⟩
  have h_int_f₀ : (∫ x₀ : ℝ, (if 0 < x₀ then (1 : ℝ) else 0) * deriv χ₁ x₀) = -1 := by
    have h_eq : (∫ x₀ : ℝ, (if 0 < x₀ then (1 : ℝ) else 0) * deriv χ₁ x₀) =
        ∫ x₀ in Ioi (0 : ℝ), deriv χ₁ x₀ := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
      by_cases hx : 0 < x₀ <;> simp [hx]
    have h_ftc : (∫ x₀ in (0 : ℝ)..1, deriv χ₁ x₀) = χ₁ 1 - χ₁ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hχ₁_cd.differentiable (by simp) x).hasDerivAt) ?_
      exact (hχ₁_cd.continuous_deriv (by simp)).intervalIntegrable 0 1
    have h_ioi_eq : (∫ x₀ in Ioi (0 : ℝ), deriv χ₁ x₀) = ∫ x₀ in (0 : ℝ)..1, deriv χ₁ x₀ := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext x₀
      by_cases hx0 : 0 < x₀
      · by_cases hx1 : x₀ ≤ 1
        · simp [hx0, hx1]
        · have hnot : x₀ ∉ tsupport χ₁ := fun hm ↦ by linarith [(hχ₁_sub hm).2]
          have hdz : deriv χ₁ x₀ = 0 :=
            image_eq_zero_of_notMem_tsupport (f := deriv χ₁) fun hm ↦
              hnot (tsupport_deriv_subset hm)
          simp [hx0, hx1, hdz]
      · simp [hx0]
    have hχ₁_1 : χ₁ 1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hχ₁_sub hm).2]
    have hχ₁_0 : χ₁ 0 = 1 := interior_subset (hχ₁_one rfl)
    rw [h_eq, h_ioi_eq, h_ftc, hχ₁_1, hχ₁_0]
    norm_num
  rw [h_int_f₀] at hpair
  nlinarith [mul_pos h_pos_χ₂ h_pos_χ₂]

end SmoothBridgeAndWitnesses

end MeasureTheory
