module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicInverseSource.InverseSourceStability

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth-Boundary Outward Normals and `hnorm`-Free Parabolic Carleman Estimates

This module bridges smooth Euclidean domain geometry (`IsSmoothBoundedDomain`) with Gauss--Green
boundary bundles (`IsGaussGreenBoundaryDomain`) and eliminates manual boundary-gradient alignment
hypotheses from parabolic Carleman and Bukhgeim--Klibanov inverse source estimates:

1. **Smooth outward-normal identification (`smoothNormalBundle`)**: on any smooth bounded domain
   $\Omega \subset \mathbb{R}^n$ carrying a Gauss--Green bundle $D$, testing the divergence theorem
   against exponentially decaying boundary-layer fields $e^{k \varphi} W$ identifies
   `D.outwardNormal` $D.\mathrm{boundaryMeasure}$-almost everywhere on each boundary flattening
   chart with the normalized level-set gradient $\|\nabla\varphi\|^{-1} \nabla\varphi$. Gluing a
   finite chart cover of the compact boundary $\partial\Omega$ produces `smoothNormalBundle hΩ D`,
   which preserves `D.boundaryMeasure`, agrees $D.\mathrm{boundaryMeasure}$-almost everywhere with
   `D.outwardNormal`, satisfies `IsGaussGreenBoundaryDomain`, aligns $C^1$ Dirichlet boundary
   gradients with its outward normal everywhere on $\partial\Omega$, and satisfies
   $\langle \nabla d, \nu \rangle \le 0$ wherever $d \ge 0$ in $\Omega$ vanishes on
   $\partial\Omega$.
2. **`hnorm`-free Carleman and Bukhgeim--Klibanov inverse source estimates**:
   `parabolic_carleman_estimate_of_smoothDomain`,
   `parabolic_carleman_estimate_perturbed_of_smoothDomain`,
   `parabolic_inverse_source_holder_stability_of_smoothDomain`,
   `parabolic_inverse_source_holder_stability_of_le_of_smoothDomain`,
   `parabolic_inverse_source_uniqueness_of_smoothDomain`, and
   `parabolic_inverse_source_holder_stability_auto` eliminate the boundary normal-alignment
   hypothesis and construct $(\beta, \lambda, \Phi_{\mathrm{end}}, \Phi_0, \Phi_{\max})$
   automatically on smooth bounded domains.

## Main declarations

* `TauCeti.PDE.smoothNormalBundle`,
  `TauCeti.PDE.smoothNormalBundle_boundaryMeasure`,
  `TauCeti.PDE.smoothNormalBundle_outwardNormal_ae_eq`,
  `TauCeti.PDE.isGaussGreenBoundaryDomain_smoothNormalBundle`,
  `TauCeti.PDE.gradient_eq_inner_smoothNormalBundle_of_eq_zero`,
  `TauCeti.PDE.inner_gradient_smoothNormalBundle_nonpos_of_eq_zero`
* `TauCeti.PDE.parabolic_carleman_estimate_of_smoothDomain`,
  `TauCeti.PDE.parabolic_carleman_estimate_perturbed_of_smoothDomain`,
  `TauCeti.PDE.parabolic_inverse_source_holder_stability_of_smoothDomain`,
  `TauCeti.PDE.parabolic_inverse_source_holder_stability_of_le_of_smoothDomain`,
  `TauCeti.PDE.parabolic_inverse_source_uniqueness_of_smoothDomain`,
  `TauCeti.PDE.parabolic_inverse_source_holder_stability_auto`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Smooth Outward-Normal Identification and `smoothNormalBundle` -/

section SmoothNormal

variable {n : ℕ}

private lemma contDiff_grad_one {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private structure SmoothBoundaryChart (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  U : Set (EuclideanSpace ℝ (Fin n))
  φ : EuclideanSpace ℝ (Fin n) → ℝ
  isOpen_U : IsOpen U
  contDiff_φ : ContDiff ℝ ∞ φ
  grad_ne_zero : ∀ y ∈ U, gradient φ y ≠ 0
  inter_eq : U ∩ Ω = U ∩ {y | φ y < 0}

private def chartUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖gradient C.φ y‖⁻¹ • gradient C.φ y

private lemma measurable_chartUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) : Measurable (chartUnitNormal C) := by
  have h2 : ContDiff ℝ 2 C.φ := C.contDiff_φ.of_le (by simp)
  have hgrad_cont : Continuous (gradient C.φ) := (contDiff_grad_one h2).continuous
  exact hgrad_cont.norm.measurable.inv.smul hgrad_cont.measurable

private lemma norm_chartUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C.U) :
    ‖chartUnitNormal C y‖ = 1 := by
  have hne : ‖gradient C.φ y‖ ≠ 0 := norm_ne_zero_iff.mpr (C.grad_ne_zero y hy)
  rw [chartUnitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]

private lemma norm_chartUnitNormal_le_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) (y : EuclideanSpace ℝ (Fin n)) :
    ‖chartUnitNormal C y‖ ≤ 1 := by
  rw [chartUnitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h : ‖gradient C.φ y‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

private lemma chart_phi_eq_zero_of_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (C : SmoothBoundaryChart Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hyU : y ∈ C.U) (hy_fr : y ∈ frontier Ω) :
    C.φ y = 0 := by
  have hy_not_Ω : y ∉ Ω := by rw [frontier, hΩ_open.interior_eq] at hy_fr; exact hy_fr.2
  have hge : 0 ≤ C.φ y := by
    by_contra hlt; push Not at hlt
    have hmem : y ∈ C.U ∩ {z | C.φ z < 0} := ⟨hyU, hlt⟩
    rw [← C.inter_eq] at hmem; exact hy_not_Ω hmem.2
  have hle : C.φ y ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hopen_pos : IsOpen (C.U ∩ {z | 0 < C.φ z}) :=
      C.isOpen_U.inter (isOpen_lt continuous_const C.contDiff_φ.continuous)
    obtain ⟨z, hz_pos, hz_Ω⟩ := mem_closure_iff.mp hy_fr.1 _ hopen_pos ⟨hyU, hgt⟩
    have hz_neg : z ∈ C.U ∩ {w | C.φ w < 0} := by rw [← C.inter_eq]; exact ⟨hz_pos.1, hz_Ω⟩
    have h1 : 0 < C.φ z := hz_pos.2
    have h2 : C.φ z < 0 := hz_neg.2
    linarith
  exact le_antisymm hle hge

private lemma chart_inward_ray_eventually_mem_of_phi_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (C : SmoothBoundaryChart Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ C.U) (hφ0 : C.φ x = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • gradient C.φ x ∈ Ω := by
  let v := gradient C.φ x
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (C.grad_ne_zero x hxU))
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x - t • v
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivAt γ (-v) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x
  have hφ_diff : DifferentiableAt ℝ C.φ x := C.contDiff_φ.differentiable (by simp) x
  have hcomp_deriv : HasDerivAt (C.φ ∘ γ) (-‖v‖ ^ 2) 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt 0 (hγ0.symm ▸ hφ_diff.hasGradientAt.hasFDerivAt) hγ_deriv
    refine h1.congr_deriv ?_
    rw [hγ0, InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hγ_in_U : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ C.U :=
    (hγ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hγ0.symm ▸ C.isOpen_U.mem_nhds hxU)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (C.φ (γ t) - C.φ (γ 0))) (𝓝[>] 0) (𝓝 (-‖v‖ ^ 2)) := by
    simpa [Function.comp_def, zero_add, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp_deriv).mono_left (nhdsGT_le_nhdsNE 0)
  have hneg_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (C.φ (γ t) - C.φ (γ 0)) < 0 :=
    hslope.eventually (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hγ_in_U, hneg_slope] with t ht_pos htU htslope
  rw [hγ0, hφ0, sub_zero] at htslope
  have hmul := mul_lt_mul_of_pos_left htslope (show (0 : ℝ) < t from ht_pos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul, mul_zero] at hmul
  have hmem : γ t ∈ C.U ∩ {y | C.φ y < 0} := ⟨htU, hmul⟩
  rw [← C.inter_eq] at hmem
  exact hmem.2

private lemma chart_mem_frontier_of_phi_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (C : SmoothBoundaryChart Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hyU : y ∈ C.U) (hy0 : C.φ y = 0) :
    y ∈ frontier Ω := by
  have hy_not_Ω : y ∉ Ω := by
    intro hyΩ
    have hmem : y ∈ C.U ∩ Ω := ⟨hyU, hyΩ⟩
    rw [C.inter_eq] at hmem
    have hlt : C.φ y < 0 := hmem.2
    linarith
  rw [frontier, hΩ_open.interior_eq]
  refine ⟨mem_closure_iff_nhds.mpr fun W hW ↦ ?_, hy_not_Ω⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y - t • gradient C.φ y
  have hγ_cont : ContinuousAt γ 0 :=
    continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  have hW_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ W :=
    (hγ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa [γ] using hW)
  obtain ⟨O, hO_open, h0O, hsub_O⟩ := mem_nhdsWithin.mp
    (hW_ev.and (chart_inward_ray_eventually_mem_of_phi_eq_zero C hyU hy0))
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open 0 h0O
  have hr2_mem : r / 2 ∈ O ∩ Ioi (0 : ℝ) :=
    ⟨hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith),
      half_pos hr_pos⟩
  obtain ⟨htW, htΩ⟩ := hsub_O hr2_mem
  exact ⟨γ (r / 2), htW, htΩ⟩

private lemma contDiffAt_chartUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C.U) :
    ContDiffAt ℝ ∞ (chartUnitNormal C) y := by
  have hgrad : ContDiff ℝ ∞ (gradient C.φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (C.contDiff_φ.fderiv_right (m := ∞) (by simp))
  have hne : gradient C.φ y ≠ 0 := C.grad_ne_zero y hy
  exact ((hgrad.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hgrad.contDiffAt

private lemma contDiff_smul_chartUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ C.U) :
    ContDiff ℝ ∞ (fun y ↦ ψ y • chartUnitNormal C y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ C.U
  · exact hψ.contDiffAt.smul (contDiffAt_chartUnitNormal C hy)
  · have hy_not_supp : y ∉ tsupport ψ := fun h ↦ hy (hsupp h)
    have hev : (fun z ↦ ψ z • chartUnitNormal C z) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy_not_supp] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma fderivDivergence_eq_zero_of_notMem_tsupport
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ tsupport W) :
    fderivDivergence W y = 0 := by
  rw [fderivDivergence_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hev : (fun z ↦ W z j) =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hy] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  simp [hev.fderiv_eq]

private lemma tendsto_exp_chart_div_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (C : SmoothBoundaryChart Ω)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ 1 W) (hW_supp : tsupport W ⊆ C.U) :
    Tendsto (fun k : ℕ ↦ ∫ y in Ω, Real.exp ((k : ℝ) * C.φ y) * fderivDivergence W y)
      atTop (𝓝 0) := by
  have hdiv_cont : Continuous (fderivDivergence W) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv_int : IntegrableOn (fun y ↦ ‖fderivDivergence W y‖) Ω volume :=
    (hdiv_cont.norm.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure
  have hlim : Tendsto (fun k : ℕ ↦ ∫ y in Ω, Real.exp ((k : ℝ) * C.φ y) * fderivDivergence W y)
      atTop (𝓝 (∫ _ in Ω, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ ‖fderivDivergence W y‖)
      (fun k ↦ ((Real.continuous_exp.comp
        (continuous_const.mul C.contDiff_φ.continuous)).mul hdiv_cont).aestronglyMeasurable)
      hdiv_int
      (fun k ↦ (ae_restrict_iff' hΩ_open.measurableSet).mpr <|
        Eventually.of_forall fun y hyΩ ↦ by
          by_cases hyU : y ∈ C.U
          · have hy_neg : C.φ y < 0 := by
              have hmem : y ∈ C.U ∩ Ω := ⟨hyU, hyΩ⟩; rw [C.inter_eq] at hmem; exact hmem.2
            have hexp_le : Real.exp ((k : ℝ) * C.φ y) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hy_neg.le)
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
          · rw [fderivDivergence_eq_zero_of_notMem_tsupport (fun h ↦ hyU (hW_supp h)),
              mul_zero, norm_zero])
      ((ae_restrict_iff' hΩ_open.measurableSet).mpr <|
        Eventually.of_forall fun y hyΩ ↦ by
          by_cases hyU : y ∈ C.U
          · have hy_neg : C.φ y < 0 := by
              have hmem : y ∈ C.U ∩ Ω := ⟨hyU, hyΩ⟩; rw [C.inter_eq] at hmem; exact hmem.2
            have hlim_exp : Tendsto (fun k : ℕ ↦ Real.exp ((k : ℝ) * C.φ y)) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp
                (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hy_neg)
            simpa using hlim_exp.mul_const (fderivDivergence W y)
          · simp [fderivDivergence_eq_zero_of_notMem_tsupport (fun h ↦ hyU (hW_supp h))])
  simpa using hlim

private lemma gradient_exp_const_mul_phi {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (C : SmoothBoundaryChart Ω) (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ Real.exp (a * C.φ z)) y =
      (a * Real.exp (a * C.φ y)) • gradient C.φ y := by
  have hφ_d : DifferentiableAt ℝ C.φ y := C.contDiff_φ.differentiable (by simp) y
  have hcomp : HasFDerivAt (fun z ↦ Real.exp (a * C.φ z))
      ((a * Real.exp (a * C.φ y)) • fderiv ℝ C.φ y) y := by
    have h1 := (Real.hasDerivAt_exp (a * C.φ y)).comp_hasFDerivAt y (hφ_d.hasFDerivAt.const_mul a)
    refine h1.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_smul_left, gradient,
    InnerProductSpace.toDual_symm_apply]
  simp

private lemma chart_tangential_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (C : SmoothBoundaryChart Ω) :
    ∀ᵐ x ∂D.boundaryMeasure, x ∈ C.U →
      D.outwardNormal x =
        ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ • chartUnitNormal C x := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, hmeas_nu, hunit_nu, hdiv_thm⟩
  have hres_fr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
  have hae_fr : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω := ae_iff.mpr hcompl_zero
  let f_tan : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    D.outwardNormal x - ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ • chartUnitNormal C x
  have hf_meas : Measurable f_tan := by
    have h_in : Measurable (fun x ↦ ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
        ((measurable_chartUnitNormal C).prodMk hmeas_nu)
    exact hmeas_nu.sub (h_in.smul (measurable_chartUnitNormal C))
  have hf_int : Integrable f_tan D.boundaryMeasure := by
    refine (integrable_const (2 : ℝ)).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fr] with x hx_fr
    have h1 : ‖D.outwardNormal x‖ = 1 := hunit_nu x hx_fr
    have h2 : ‖chartUnitNormal C x‖ ≤ 1 := norm_chartUnitNormal_le_one C x
    calc ‖f_tan x‖
        ≤ ‖D.outwardNormal x‖ +
            ‖⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ • chartUnitNormal C x‖ := norm_sub_le _ _
      _ ≤ 1 + (‖chartUnitNormal C x‖ * ‖D.outwardNormal x‖) * ‖chartUnitNormal C x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          · exact le_of_eq h1
          · exact abs_real_inner_le_norm (chartUnitNormal C x) (D.outwardNormal x)
      _ ≤ 2 := by rw [h1]; nlinarith [norm_nonneg (chartUnitNormal C x)]
  have hzero_test : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ C.U →
      ∫ x, ψ x • f_tan x ∂D.boundaryMeasure = 0 := by
    intro ψ hψ hψ_cs hsupp
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ ψ y • chartUnitNormal C y
    have hN_cd : ContDiff ℝ ∞ N := contDiff_smul_chartUnitNormal C hψ hsupp
    let ψ_w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪N y, w⟫_ℝ
    have hψw_cd : ContDiff ℝ ∞ ψ_w := hN_cd.inner ℝ contDiff_const
    have hsupp_w : tsupport ψ_w ⊆ C.U :=
      (closure_mono (support_subset_iff'.mpr fun y hy ↦ by
        simp [ψ_w, N, Function.notMem_support.mp hy])).trans hsupp
    let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ ψ y • w - ψ_w y • chartUnitNormal C y
    have hW_cd : ContDiff ℝ ∞ W :=
      (hψ.smul contDiff_const).sub (contDiff_smul_chartUnitNormal C hψw_cd hsupp_w)
    have hW_cd1 : ContDiff ℝ 1 W := hW_cd.of_le (by simp)
    have hW_supp : tsupport W ⊆ C.U :=
      (closure_mono (support_subset_iff'.mpr fun y hy ↦ by
        simp [W, ψ_w, N, Function.notMem_support.mp hy])).trans hsupp
    have hW_orth : ∀ y, ⟪gradient C.φ y, W y⟫_ℝ = 0 := by
      intro y
      by_cases hyU : y ∈ C.U
      · have hnorm1 : ‖chartUnitNormal C y‖ = 1 := norm_chartUnitNormal C hyU
        have hnn : ⟪chartUnitNormal C y, chartUnitNormal C y⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hnorm1, one_pow]
        have hgrad_eq : gradient C.φ y = ‖gradient C.φ y‖ • chartUnitNormal C y := by
          have hne : ‖gradient C.φ y‖ ≠ 0 := norm_ne_zero_iff.mpr (C.grad_ne_zero y hyU)
          rw [chartUnitNormal, smul_smul, mul_inv_cancel₀ hne, one_smul]
        have hWy : W y = ψ y • (w - ⟪chartUnitNormal C y, w⟫_ℝ • chartUnitNormal C y) := by
          simp only [W, ψ_w, N, real_inner_smul_left, smul_sub, smul_smul]
        rw [hgrad_eq, hWy, real_inner_smul_left, inner_smul_right, inner_sub_right,
          inner_smul_right, hnn]
        ring
      · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hyU (hsupp h))
        simp [W, ψ_w, N, hψ0]
    have hconst_k : ∀ k : ℕ,
        ∫ y in Ω, Real.exp ((k : ℝ) * C.φ y) * fderivDivergence W y =
          ∫ x, ⟪ψ x • f_tan x, w⟫_ℝ ∂D.boundaryMeasure := by
      intro k
      let Gk : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y ↦ Real.exp ((k : ℝ) * C.φ y) • W y
      have hexp_cd : ContDiff ℝ 1 (fun z ↦ Real.exp ((k : ℝ) * C.φ z)) :=
        (Real.contDiff_exp.comp (contDiff_const.mul C.contDiff_φ)).of_le (by simp)
      have hGk_cd : ContDiff ℝ 1 Gk := hexp_cd.smul hW_cd1
      have hdiv_Gk : ∀ y, fderivDivergence Gk y =
          Real.exp ((k : ℝ) * C.φ y) * fderivDivergence W y := fun y ↦ by
        rw [fderivDivergence_smul_eq hexp_cd hW_cd1 y,
          gradient_exp_const_mul_phi C (k : ℝ) y, real_inner_smul_left, hW_orth y,
          mul_zero, zero_add]
      have hgg := (hdiv_thm Gk hGk_cd).2.2
      simp_rw [hdiv_Gk] at hgg
      rw [hgg, hres_fr]
      refine integral_congr_ae ?_
      filter_upwards [hae_fr] with x hx_fr
      by_cases hxU : x ∈ C.U
      · have hφ0 : C.φ x = 0 := chart_phi_eq_zero_of_mem_frontier hΩ_open C hxU hx_fr
        simp only [Gk, hφ0, mul_zero, Real.exp_zero, one_smul, W, ψ_w, N, f_tan,
          inner_sub_left, real_inner_smul_left]
        rw [real_inner_comm (D.outwardNormal x) w,
          real_inner_comm (D.outwardNormal x) (chartUnitNormal C x)]
        ring
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hsupp h))
        simp [Gk, W, ψ_w, N, hψ0]
    have hlim0 := tendsto_exp_chart_div_zero hΩ_open hΩ_bdd C hW_cd1 hW_supp
    simp_rw [hconst_k] at hlim0
    have hval0 : ∫ x, ⟪ψ x • f_tan x, w⟫_ℝ ∂D.boundaryMeasure = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim0
    obtain ⟨C_ψ, hC_ψ⟩ := hψ_cs.exists_bound_of_continuous hψ.continuous
    have hψf_int : Integrable (fun x ↦ ψ x • f_tan x) D.boundaryMeasure := by
      refine (hf_int.norm.const_mul C_ψ).mono'
        (hψ.continuous.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC_ψ x) (norm_nonneg _)
    let lw : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) w
    have hpull : ⟪∫ x, ψ x • f_tan x ∂D.boundaryMeasure, w⟫_ℝ =
        ∫ x, ⟪ψ x • f_tan x, w⟫_ℝ ∂D.boundaryMeasure := by
      rw [real_inner_comm]
      change lw (∫ x, ψ x • f_tan x ∂D.boundaryMeasure) = _
      rw [(lw.integral_comp_comm hψf_int).symm]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [lw]
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm])
    exact hpull.trans hval0
  have hae0 := C.isOpen_U.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf_int.locallyIntegrable.locallyIntegrableOn C.U) hzero_test
  filter_upwards [hae0] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

private lemma chart_sign_nonneg_of_bump {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (C : SmoothBoundaryChart Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ C.U) :
    0 ≤ ∫ x, ψ x * ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, _, _, hdiv_thm⟩
  have hres_fr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
  have hae_fr : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω := ae_iff.mpr hcompl_zero
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ψ y • chartUnitNormal C y
  have hN_cd : ContDiff ℝ ∞ N := contDiff_smul_chartUnitNormal C hψ hsupp
  have hN_cd1 : ContDiff ℝ 1 N := hN_cd.of_le (by simp)
  have hN_supp : tsupport N ⊆ C.U :=
    (closure_mono (support_subset_iff'.mpr fun y hy ↦ by
      simp [N, Function.notMem_support.mp hy])).trans hsupp
  have hdiv_N_cont : Continuous (fderivDivergence N) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((pj.contDiff.comp hN_cd1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hle_k : ∀ k : ℕ,
      ∫ y in Ω, Real.exp ((k : ℝ) * C.φ y) * fderivDivergence N y ≤
        ∫ x, ψ x * ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    intro k
    let Hk : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ Real.exp ((k : ℝ) * C.φ y) • N y
    have hexp_cd : ContDiff ℝ 1 (fun z ↦ Real.exp ((k : ℝ) * C.φ z)) :=
      (Real.contDiff_exp.comp (contDiff_const.mul C.contDiff_φ)).of_le (by simp)
    have hHk_cd : ContDiff ℝ 1 Hk := hexp_cd.smul hN_cd1
    have hgg := hdiv_thm Hk hHk_cd
    have hlow_int : IntegrableOn
        (fun y ↦ Real.exp ((k : ℝ) * C.φ y) * fderivDivergence N y) Ω volume :=
      (((Real.continuous_exp.comp (continuous_const.mul C.contDiff_φ.continuous)).mul
        hdiv_N_cont).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
          subset_closure
    have hmono : ∫ y in Ω, Real.exp ((k : ℝ) * C.φ y) * fderivDivergence N y ≤
        ∫ y in Ω, fderivDivergence Hk y := by
      refine setIntegral_mono_on hlow_int hgg.1 hΩ_open.measurableSet fun y _ ↦ ?_
      rw [fderivDivergence_smul_eq hexp_cd hN_cd1 y,
        gradient_exp_const_mul_phi C (k : ℝ) y, real_inner_smul_left]
      have hinner_nn : 0 ≤ ⟪gradient C.φ y, N y⟫_ℝ := by
        dsimp only [N, chartUnitNormal]
        rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_nonneg (hψ_nn y) (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))
      have hterm_nn : 0 ≤ (k : ℝ) * Real.exp ((k : ℝ) * C.φ y) * ⟪gradient C.φ y, N y⟫_ℝ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.exp_pos _).le) hinner_nn
      linarith
    have hrhs_eq : ∫ x in frontier Ω, ⟪Hk x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
        ∫ x, ψ x * ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
      rw [hres_fr]
      refine integral_congr_ae ?_
      filter_upwards [hae_fr] with x hx_fr
      by_cases hxU : x ∈ C.U
      · have hφ0 : C.φ x = 0 := chart_phi_eq_zero_of_mem_frontier hΩ_open C hxU hx_fr
        simp [Hk, N, hφ0, real_inner_smul_left]
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hsupp h))
        simp [Hk, N, hψ0]
    exact hmono.trans (hgg.2.2.trans hrhs_eq).le
  exact le_of_tendsto (tendsto_exp_chart_div_zero hΩ_open hΩ_bdd C hN_cd1 hN_supp)
    (Eventually.of_forall hle_k)

private lemma setIntegral_isCompact_nonneg_of_smooth_bump
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g μ)
    (hbump : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y, 0 ≤ ψ y) →
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U → 0 ≤ ∫ x, ψ x * g x ∂μ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    0 ≤ ∫ x in K, g x ∂μ := by
  obtain ⟨δ₁, hδ₁, hcth_sub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ₂, hδ₂, _⟩ := hK.exists_isCompact_cthickening
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hK₀_sub : cthickening δ K ⊆ U := (cthickening_mono (min_le_left _ _) K).trans hcth_sub
  obtain ⟨u, -, hu_Ioo, hu_lim⟩ := exists_seq_strictAnti_tendsto' hδ_pos
  have hex_ψ : ∀ m : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧ support ψ = thickening (u m) K ∧
        ∀ x ∈ K, ψ x = 1 := fun m ↦ by
    obtain ⟨ψ, hψ_cd, hψ_rng, hψ_supp, hψ_one⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening hK.isClosed
        (self_subset_thickening (hu_Ioo m).1 K)
    exact ⟨ψ, hψ_cd, hψ_rng, hψ_supp, fun x hx ↦ (hψ_one x).1 hx⟩
  choose ψ hψ_cd hψ_rng hψ_supp hψ_one using hex_ψ
  have htsupp_U : ∀ m, tsupport (ψ m) ⊆ U := fun m ↦ by
    rw [tsupport, hψ_supp m]
    exact (closure_thickening_subset_cthickening (u m) K).trans
      ((cthickening_mono (hu_Ioo m).2.le K).trans hK₀_sub)
  have hlim : Tendsto (fun m ↦ ∫ x, ψ m x * g x ∂μ) atTop (𝓝 (∫ x in K, g x ∂μ)) := by
    rw [← integral_indicator hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun m ↦ (hψ_cd m).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      hg.norm (fun m ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · have hrng := hψ_rng m (mem_range_self x)
      rw [norm_mul, Real.norm_of_nonneg hrng.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hrng.2
    · by_cases hxK : x ∈ K
      · simp only [indicator_of_mem hxK]
        simp_rw [fun m ↦ hψ_one m x hxK, one_mul]
        exact tendsto_const_nhds
      · simp_rw [indicator_of_notMem hxK]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨ε, hε_pos, hx_not_th⟩ : ∃ ε > 0, x ∉ thickening ε K := by
          rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening K] at hxK
          simpa using hxK
        filter_upwards [(tendsto_order.1 hu_lim).2 ε hε_pos] with m hm
        have h0 : ψ m x = 0 := by
          rw [← notMem_support, hψ_supp m]
          exact fun hmem ↦ hx_not_th (thickening_mono hm.le K hmem)
        simp [h0]
  exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦
    hbump (ψ m) (fun y ↦ (hψ_rng m (mem_range_self y)).1) (hψ_cd m) (htsupp_U m))

private lemma chart_outwardNormal_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (C : SmoothBoundaryChart Ω) :
    ∀ᵐ x ∂D.boundaryMeasure, x ∈ C.U → D.outwardNormal x = chartUnitNormal C x := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, hmeas_nu, hunit_nu, _⟩
  have hae_tan := chart_tangential_ae_eq hΩ_open hΩ_bdd hGG C
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ
  have hg_meas : Measurable g :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
      ((measurable_chartUnitNormal C).prodMk hmeas_nu)
  have hae_fr : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω := ae_iff.mpr hcompl_zero
  have hg_int : Integrable g D.boundaryMeasure := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fr] with x hx_fr
    rw [Real.norm_eq_abs]
    calc |g x| ≤ ‖chartUnitNormal C x‖ * ‖D.outwardNormal x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [hunit_nu x hx_fr]; gcongr; exact norm_chartUnitNormal_le_one C x
      _ = 1 := one_mul 1
  let S : Set (EuclideanSpace ℝ (Fin n)) := C.U ∩ (frontier Ω ∩ {x | g x = -1})
  have hS_meas : MeasurableSet S :=
    C.isOpen_U.measurableSet.inter
      (isClosed_frontier.measurableSet.inter (hg_meas (measurableSet_singleton (-1))))
  have hS_null : D.boundaryMeasure S = 0 := by
    rw [hS_meas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top D.boundaryMeasure S)]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKS hK_comp
    have hKU : K ⊆ C.U := fun x hx ↦ (hKS hx).1
    have hnn := setIntegral_isCompact_nonneg_of_smooth_bump C.isOpen_U hg_int
      (fun ψ hψ_nn hψ hsupp ↦ chart_sign_nonneg_of_bump hΩ_open hΩ_bdd hGG C hψ_nn hψ hsupp)
      hK_comp hKU
    have heq_neg : ∫ x in K, g x ∂D.boundaryMeasure = -D.boundaryMeasure.real K := by
      have hcongr : ∫ x in K, g x ∂D.boundaryMeasure =
          ∫ _ in K, (-1 : ℝ) ∂D.boundaryMeasure :=
        setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ (hKS hx).2.2
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_neg_one]
    rw [heq_neg] at hnn
    have hreal0 : D.boundaryMeasure.real K = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    exact (measureReal_eq_zero_iff (h := measure_ne_top D.boundaryMeasure K)).mp hreal0
  have hae_not_S : ∀ᵐ x ∂D.boundaryMeasure, x ∉ S := ae_iff.mpr (by simpa using hS_null)
  filter_upwards [hae_fr, hae_tan, hae_not_S] with x hx_fr hx_tan hx_notS hxU
  have heq := hx_tan hxU
  have hnorm_eq : |g x| = 1 := by
    have h1 := congrArg norm heq
    rw [hunit_nu x hx_fr, norm_smul, norm_chartUnitNormal C hxU, mul_one, Real.norm_eq_abs] at h1
    exact h1.symm
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm_eq with hg1 | hg_neg1
  · rw [heq, show ⟪chartUnitNormal C x, D.outwardNormal x⟫_ℝ = 1 from hg1, one_smul]
  · exact (hx_notS ⟨hxU, hx_fr, hg_neg1⟩).elim

private def piecewiseChartNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (charts : List (SmoothBoundaryChart Ω))
    (fallback : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  match charts with
  | [] => fallback
  | C :: rest =>
    @Set.piecewise _ _ C.U (chartUnitNormal C) (piecewiseChartNormal rest fallback)
      (Classical.decPred _)

private lemma measurable_piecewiseChartNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (charts : List (SmoothBoundaryChart Ω))
    {fallback : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfb : Measurable fallback) :
    Measurable (piecewiseChartNormal charts fallback) := by
  classical
  induction charts with
  | nil => exact hfb
  | cons C rest ih =>
    exact Measurable.piecewise C.isOpen_U.measurableSet (measurable_chartUnitNormal C) ih

private lemma piecewiseChartNormal_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (charts : List (SmoothBoundaryChart Ω)) :
    piecewiseChartNormal charts D.outwardNormal =ᵐ[D.boundaryMeasure] D.outwardNormal := by
  classical
  induction charts with
  | nil => exact EventuallyEq.rfl
  | cons C rest ih =>
    filter_upwards [chart_outwardNormal_ae_eq hΩ_open hΩ_bdd hGG C, ih] with x hxC hx_rest
    dsimp only [piecewiseChartNormal]
    by_cases hxU : x ∈ C.U
    · rw [piecewise_eq_of_mem _ _ _ hxU, hxC hxU]
    · rw [piecewise_eq_of_notMem _ _ _ hxU, hx_rest]

private lemma exists_chart_of_piecewiseChartNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (charts : List (SmoothBoundaryChart Ω))
    (fallback : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hcov : ∃ C ∈ charts, x ∈ C.U) :
    ∃ C ∈ charts, x ∈ C.U ∧ piecewiseChartNormal charts fallback x = chartUnitNormal C x := by
  classical
  induction charts with
  | nil => rcases hcov with ⟨_, hmem, _⟩; cases hmem
  | cons C rest ih =>
    dsimp only [piecewiseChartNormal]
    by_cases hxU : x ∈ C.U
    · exact ⟨C, List.mem_cons_self, hxU, piecewise_eq_of_mem _ _ _ hxU⟩
    · rcases hcov with ⟨C', hC'_mem, hxC'⟩
      rcases List.mem_cons.mp hC'_mem with rfl | hC'_rest
      · exact (hxU hxC').elim
      · obtain ⟨C₀, hC₀_mem, hxC₀, heq⟩ := ih ⟨C', hC'_rest, hxC'⟩
        exact ⟨C₀, List.mem_cons_of_mem C hC₀_mem, hxC₀,
          (piecewise_eq_of_notMem _ _ _ hxU).trans heq⟩

private def finiteFrontierCharts {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) :
    {charts : List (SmoothBoundaryChart Ω) // ∀ x ∈ frontier Ω, ∃ C ∈ charts, x ∈ C.U} := by
  classical
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hex : ∀ x : frontier Ω,
      ∃ C : SmoothBoundaryChart Ω, (x : EuclideanSpace ℝ (Fin n)) ∈ C.U := by
    rintro ⟨x, hx⟩
    obtain ⟨V, φ, hV, hxV, hφ, _, hgrad0, hVΩ⟩ := (isSmoothBoundedDomain_iff.mp hΩ).2.2 x hx
    let U' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ {y | gradient φ y ≠ 0}
    have hgrad_cont : Continuous (gradient φ) :=
      (contDiff_grad_one (hφ.of_le (by simp))).continuous
    have hU'_open : IsOpen U' := hV.inter (isOpen_ne_fun hgrad_cont continuous_const)
    have hU'Ω : U' ∩ Ω = U' ∩ {y | φ y < 0} := by
      ext y; constructor
      · rintro ⟨⟨hyV, hy_ne⟩, hyΩ⟩
        have hmem : y ∈ V ∩ Ω := ⟨hyV, hyΩ⟩; rw [hVΩ] at hmem; exact ⟨⟨hyV, hy_ne⟩, hmem.2⟩
      · rintro ⟨⟨hyV, hy_ne⟩, hyφ⟩
        have hmem : y ∈ V ∩ {z | φ z < 0} := ⟨hyV, hyφ⟩
        rw [← hVΩ] at hmem; exact ⟨⟨hyV, hy_ne⟩, hmem.2⟩
    exact ⟨⟨U', φ, hU'_open, hφ, fun _ hy ↦ hy.2, hU'Ω⟩, hxV, hgrad0⟩
  choose chartOf hmem_chartOf using hex
  have hcover : frontier Ω ⊆ ⋃ x : frontier Ω, (chartOf x).U := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hmem_chartOf ⟨x, hx⟩⟩
  have hsub : ∃ s : Finset (frontier Ω), frontier Ω ⊆ ⋃ x ∈ s, (chartOf x).U :=
    hfr_comp.elim_finite_subcover (fun x ↦ (chartOf x).U) (fun x ↦ (chartOf x).isOpen_U) hcover
  let s := Classical.choose hsub
  have hs := Classical.choose_spec hsub
  refine ⟨s.toList.map chartOf, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_mem⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hy_s, hxU⟩ := mem_iUnion.mp hy_mem
  exact ⟨chartOf y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy_s, rfl⟩, hxU⟩

/-- **Smooth-normal Gauss--Green bundle associated to `IsSmoothBoundedDomain Ω`.**
Replaces `D.outwardNormal` on a finite boundary-flattening chart cover of $\partial\Omega$ with the
normalized smooth level-set gradient $\|\nabla\varphi_i\|^{-1} \nabla\varphi_i$, while preserving
`D.interiorSet`, `D.boundarySet`, `D.interiorMeasure`, and `D.boundaryMeasure` identically. -/
def smoothNormalBundle {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) : GaussGreenBundle n where
  interiorSet := D.interiorSet
  boundarySet := D.boundarySet
  interiorMeasure := D.interiorMeasure
  boundaryMeasure := D.boundaryMeasure
  outwardNormal := piecewiseChartNormal (finiteFrontierCharts hΩ).1 D.outwardNormal

@[simp, grind =]
theorem smoothNormalBundle_interiorSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) :
    (smoothNormalBundle hΩ D).interiorSet = D.interiorSet := by rfl

@[simp, grind =]
theorem smoothNormalBundle_boundarySet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) :
    (smoothNormalBundle hΩ D).boundarySet = D.boundarySet := by rfl

@[simp, grind =]
theorem smoothNormalBundle_interiorMeasure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) :
    (smoothNormalBundle hΩ D).interiorMeasure = D.interiorMeasure := by rfl

/-- `smoothNormalBundle` preserves `D.boundaryMeasure` definitionally. -/
@[simp, grind =]
theorem smoothNormalBundle_boundaryMeasure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) :
    (smoothNormalBundle hΩ D).boundaryMeasure = D.boundaryMeasure := by rfl

/-- **Almost-everywhere outward-normal identification.**
For any smooth bounded domain $\Omega$ and Gauss--Green bundle $D$ satisfying
`IsGaussGreenBoundaryDomain Ω D`, the smooth outward normal of `smoothNormalBundle hΩ D` agrees
$D.\mathrm{boundaryMeasure}$-almost everywhere with `D.outwardNormal`. -/
theorem smoothNormalBundle_outwardNormal_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ : IsSmoothBoundedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) :
    (smoothNormalBundle hΩ D).outwardNormal =ᵐ[D.boundaryMeasure] D.outwardNormal :=
  piecewiseChartNormal_ae_eq hΩ.isOpen hΩ.isBounded hGG (finiteFrontierCharts hΩ).1

/-- **`smoothNormalBundle hΩ D` is a valid `IsGaussGreenBoundaryDomain` for $\Omega$.** -/
theorem isGaussGreenBoundaryDomain_smoothNormalBundle {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ : IsSmoothBoundedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) :
    IsGaussGreenBoundaryDomain Ω (smoothNormalBundle hΩ D) := by
  have hae := smoothNormalBundle_outwardNormal_ae_eq hΩ hGG
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨hint, hbd, hvol, hfin, hcompl, hmeas, _, hdiv⟩
  refine isGaussGreenBoundaryDomain_iff.mpr ⟨hint, hbd, hvol, hfin, hcompl,
    measurable_piecewiseChartNormal _ hmeas, fun x hx ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨C, _, hxC, heq⟩ := exists_chart_of_piecewiseChartNormal
      (finiteFrontierCharts hΩ).1 D.outwardNormal ((finiteFrontierCharts hΩ).2 x hx)
    change ‖piecewiseChartNormal (finiteFrontierCharts hΩ).1 D.outwardNormal x‖ = 1
    rw [heq, norm_chartUnitNormal C hxC]
  · obtain ⟨hdiv_int, hbd_int, hgg_eq⟩ := hdiv F hF
    have hae_res : (fun x ↦ ⟪F x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ) =ᵐ[
        D.boundaryMeasure.restrict (frontier Ω)] fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ :=
      (ae_restrict_of_ae hae).mono fun x hx ↦ by dsimp only; rw [hx]
    refine ⟨hdiv_int, hbd_int.congr hae_res.symm, hgg_eq.trans (integral_congr_ae hae_res.symm)⟩

/-- **Pointwise normal alignment of $C^1$ Dirichlet boundary gradients on smooth domains.**
If $u \in C^1(\mathbb{R}^n)$ vanishes on $\partial\Omega$, then at every $x \in \partial\Omega$ its
gradient is collinear with `(smoothNormalBundle hΩ D).outwardNormal x`. -/
theorem gradient_eq_inner_smoothNormalBundle_of_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ y ∈ frontier Ω, u y = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    gradient u x =
      ⟪gradient u x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ •
        (smoothNormalBundle hΩ D).outwardNormal x := by
  obtain ⟨C, _, hxC, heq⟩ := exists_chart_of_piecewiseChartNormal
    (finiteFrontierCharts hΩ).1 D.outwardNormal ((finiteFrontierCharts hΩ).2 x hx)
  change gradient u x =
    ⟪gradient u x, piecewiseChartNormal (finiteFrontierCharts hΩ).1 D.outwardNormal x⟫_ℝ •
      piecewiseChartNormal (finiteFrontierCharts hΩ).1 D.outwardNormal x
  rw [heq]
  have hne : ‖gradient C.φ x‖ ≠ 0 := norm_ne_zero_iff.mpr (C.grad_ne_zero x hxC)
  have hφ1 : ContDiff ℝ 1 C.φ := C.contDiff_φ.of_le (by simp)
  refine gradient_eq_inner_smul_of_eq_zero_on_levelSet C.isOpen_U hxC
    (hu.differentiable one_ne_zero x) hφ1.contDiffAt
    (chart_phi_eq_zero_of_mem_frontier hΩ.isOpen C hxC hx)
    (C.grad_ne_zero x hxC) (norm_chartUnitNormal C hxC)
    (by rw [chartUnitNormal, smul_smul, mul_inv_cancel₀ hne, one_smul])
    fun y hyU hy0 ↦ hu0 y (chart_mem_frontier_of_phi_eq_zero hΩ.isOpen C hyU hy0)

/-- **Pointwise nonpositivity of the outward normal derivative at boundary zeros.**
If $d$ is differentiable at $x \in \partial\Omega$ with $d(x) = 0$ and $d(y) \ge 0$ for all
$y \in \Omega$, then $\langle \nabla d(x), \nu_{\mathrm{smooth}}(x) \rangle \le 0$. -/
theorem inner_gradient_smoothNormalBundle_nonpos_of_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hd : DifferentiableAt ℝ d x) (hd0 : d x = 0)
    (hd_nn : ∀ y ∈ Ω, 0 ≤ d y) :
    ⟪gradient d x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ ≤ 0 := by
  obtain ⟨C, _, hxC, heq⟩ := exists_chart_of_piecewiseChartNormal
    (finiteFrontierCharts hΩ).1 D.outwardNormal ((finiteFrontierCharts hΩ).2 x hx)
  change ⟪gradient d x,
    piecewiseChartNormal (finiteFrontierCharts hΩ).1 D.outwardNormal x⟫_ℝ ≤ 0
  rw [heq, chartUnitNormal, inner_smul_right]
  let v := gradient C.φ x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x - t • v
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivAt γ (-v) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x
  have hcomp : HasDerivAt (d ∘ γ) (-⟪gradient d x, v⟫_ℝ) 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt 0 (hγ0.symm ▸ hd.hasGradientAt.hasFDerivAt) hγ_deriv
    exact h1.congr_deriv (by rw [hγ0, InnerProductSpace.toDual_apply_apply, inner_neg_right])
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (d (γ t) - d (γ 0))) (𝓝[>] 0)
      (𝓝 (-⟪gradient d x, v⟫_ℝ)) := by
    simpa [Function.comp_def, zero_add, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsGT_le_nhdsNE 0)
  have hev_nn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (d (γ t) - d (γ 0)) := by
    filter_upwards [self_mem_nhdsWithin, chart_inward_ray_eventually_mem_of_phi_eq_zero C hxC
      (chart_phi_eq_zero_of_mem_frontier hΩ.isOpen C hxC hx)] with t ht_pos htΩ
    rw [hγ0, hd0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (hd_nn _ htΩ)
  have hneg_nn : 0 ≤ -⟪gradient d x, v⟫_ℝ := ge_of_tendsto hslope hev_nn
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) (by linarith)

end SmoothNormal

/-! ### `hnorm`-Free Parabolic Carleman and Inverse Source Estimates on Smooth Domains -/

section SmoothCarleman

variable {n : ℕ}

private lemma augment_observation_null {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ) (hd : ContDiff ℝ 4 d)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0) :
    ∃ Γ' : Set (EuclideanSpace ℝ (Fin n)),
      Γ ⊆ Γ' ∧ Γ' ⊆ frontier Ω ∧ MeasurableSet Γ' ∧ D.boundaryMeasure (Γ' \ Γ) = 0 ∧
        ∀ x ∈ frontier Ω \ Γ',
          ⟪gradient d x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ ≤ 0 := by
  let D_s := smoothNormalBundle hΩ D
  have hGG_s := isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG
  have hae_nu := smoothNormalBundle_outwardNormal_ae_eq hΩ hGG
  have hmeas_s : Measurable D_s.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hGG_s).2.2.2.2.2.1
  have hgrad_cont : Continuous (gradient d) :=
    (contDiff_grad_one (hd.of_le (by norm_num))).continuous
  let N_bad : Set (EuclideanSpace ℝ (Fin n)) :=
    (frontier Ω \ Γ) ∩ {x | 0 < ⟪gradient d x, D_s.outwardNormal x⟫_ℝ}
  have hN_meas : MeasurableSet N_bad :=
    (isClosed_frontier.measurableSet.diff hΓ_meas).inter
      (measurableSet_lt measurable_const
        ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
          (hgrad_cont.measurable.prodMk hmeas_s)))
  have hN_null : D.boundaryMeasure N_bad = 0 := by
    have hae_not : ∀ᵐ x ∂D.boundaryMeasure, x ∉ N_bad := by
      filter_upwards [hΓ_sign, hae_nu] with x hx_sign hx_nu ⟨hx_diff, hx_pos⟩
      have hle := hx_sign hx_diff
      have hpos : 0 < ⟪gradient d x, D_s.outwardNormal x⟫_ℝ := hx_pos
      rw [hx_nu] at hpos
      linarith
    simpa using ae_iff.mp hae_not
  refine ⟨Γ ∪ N_bad, subset_union_left,
    union_subset hΓ_sub (fun x hx ↦ hx.1.1), hΓ_meas.union hN_meas, ?_, fun x hx ↦ ?_⟩
  · refine measure_mono_null (fun x ⟨hx_un, hx_notΓ⟩ ↦ ?_) hN_null
    rcases hx_un with hxΓ | hxN
    · exact (hx_notΓ hxΓ).elim
    · exact hxN
  · by_contra hgt; push Not at hgt
    exact hx.2 (Or.inr ⟨⟨hx.1, fun hxΓ ↦ hx.2 (Or.inl hxΓ)⟩, hgt⟩)

private lemma dirichlet_normal_align_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (D : GaussGreenBundle n) {a b : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hbc : ∀ t ∈ Icc a b, ∀ x ∈ frontier Ω, z (x, t) = 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ frontier Ω,
      z (x, t) = 0 ∧
        gradient (fun y ↦ z (y, t)) x =
          ⟪gradient (fun y ↦ z (y, t)) x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ •
            (smoothNormalBundle hΩ D).outwardNormal x := by
  intro t ht x hx
  have hzt : ContDiff ℝ 1 (fun y ↦ z (y, t)) :=
    (hz.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  exact ⟨hbc t ht x hx,
    gradient_eq_inner_smoothNormalBundle_of_eq_zero hΩ D hzt (fun y hy ↦ hbc t ht y hy) hx⟩

private lemma boundary_integral_smoothNormalBundle_eq {Ω Γ Γ' : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ : IsSmoothBoundedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_meas : MeasurableSet Γ)
    (hsub : Γ ⊆ Γ') (hnull : D.boundaryMeasure (Γ' \ Γ) = 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in Γ', ⟪gradient f x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ ^ 2 * w x
        ∂(smoothNormalBundle hΩ D).boundaryMeasure) =
      ∫ x in Γ, ⟪gradient f x, D.outwardNormal x⟫_ℝ ^ 2 * w x ∂D.boundaryMeasure := by
  rw [smoothNormalBundle_boundaryMeasure]
  have hset_ae : (Γ' : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[D.boundaryMeasure] Γ := by
    rw [← Set.union_sdiff_cancel hsub]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
  rw [Measure.restrict_congr_set hset_ae]
  refine setIntegral_congr_ae hΓ_meas ?_
  filter_upwards [smoothNormalBundle_outwardNormal_ae_eq hΩ hGG] with x hx _
  rw [hx]

/-- **Global parabolic Carleman estimate on smooth bounded domains (`hnorm`-free).**
Eliminates the manual boundary normal-alignment hypothesis of `parabolic_carleman_estimate` on any
`IsSmoothBoundedDomain Ω`, requiring only homogeneous Dirichlet data $z|_{\partial\Omega} = 0$ and
a.e. sign $\langle \nabla d, \nu \rangle \le 0$ on $\partial\Omega \setminus \Gamma$. -/
theorem parabolic_carleman_estimate_of_smoothDomain
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ : ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₀ > 0, ∃ C > 0, ∀ s ≥ s₀,
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight d lam β t₀ s x t) ≤
        C * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          C * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
          C * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨Γ', hΓ_le, hΓ'_sub, hΓ'_meas, hnull, hΓ'_sign⟩ :=
    augment_observation_null hΩ hGG hΓ_sub hΓ_meas hd hΓ_sign
  obtain ⟨lam₀, hlam₀, hbase⟩ := parabolic_carleman_estimate (β := β) (t₀ := t₀)
    hΩ.isOpen hΩ.isBounded (isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG)
    hΓ'_sub hΓ'_meas hd hc_d hgrad_d hΓ'_sign hδ
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, hs₀, C, hC, hcar⟩ := hbase lam hlam
  refine ⟨s₀, hs₀, C, hC, fun s hs Φ_end hΦ_end z hz hbc ↦ ?_⟩
  have hmain := hcar s hs Φ_end hΦ_end z hz (dirichlet_normal_align_of_contDiff hΩ D hz hbc)
  simp_rw [fun t ↦ boundary_integral_smoothNormalBundle_eq hΩ hGG hΓ_meas hΓ_le hnull
    (fun y ↦ z (y, t)) (fun x ↦ carlemanWeight d lam β t₀ s x t)] at hmain
  exact hmain

/-- **Perturbed parabolic Carleman estimate on smooth bounded domains (`hnorm`-free).** -/
theorem parabolic_carleman_estimate_perturbed_of_smoothDomain
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight d lam β t₀ s x t) ≤
        C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
          C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
          C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨Γ', hΓ_le, hΓ'_sub, hΓ'_meas, hnull, hΓ'_sign⟩ :=
    augment_observation_null hΩ hGG hΓ_sub hΓ_meas hd hΓ_sign
  obtain ⟨lam₀, hlam₀, hbase⟩ := parabolic_carleman_estimate_perturbed (β := β)
    hΩ.isOpen hΩ.isBounded (isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG)
    hΓ'_sub hΓ'_meas hd hc_d hgrad_d hΓ'_sign hδ hb_meas hc_meas hb_bd hc_bd
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₁, hs₁, C', hC', hcar⟩ := hbase lam hlam
  refine ⟨s₁, hs₁, C', hC', fun s hs Φ_end hΦ_end z hz hbc ↦ ?_⟩
  have hmain := hcar s hs Φ_end hΦ_end z hz (dirichlet_normal_align_of_contDiff hΩ D hz hbc)
  simp_rw [fun t ↦ boundary_integral_smoothNormalBundle_eq hΩ hGG hΓ_meas hΓ_le hnull
    (fun y ↦ z (y, t)) (fun x ↦ carlemanWeight d lam β t₀ s x t)] at hmain
  exact hmain

private lemma boundary_integral_smoothNormalBundle_sq_eq {Ω Γ Γ' : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} (hΩ : IsSmoothBoundedDomain Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_meas : MeasurableSet Γ) (hΓ_le : Γ ⊆ Γ')
    (hnull : D.boundaryMeasure (Γ' \ Γ) = 0) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in Γ', ⟪gradient u x, (smoothNormalBundle hΩ D).outwardNormal x⟫_ℝ ^ 2
        ∂(smoothNormalBundle hΩ D).boundaryMeasure) =
      ∫ x in Γ, ⟪gradient u x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure := by
  simpa only [mul_one] using
    boundary_integral_smoothNormalBundle_eq hΩ hGG hΓ_meas hΓ_le hnull u (fun _ ↦ 1)

/-- **Conditional H\"older stability for parabolic inverse source problems on smooth domains.** -/
theorem parabolic_inverse_source_holder_stability_of_smoothDomain
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max : ℝ, Φ_end < Φ₀ → Φ₀ ≤ Φ_max →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) < Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∃ C_stab > 0,
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
          (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
          0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
          Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
          IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
          (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
          Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
          (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 → ContDiff ℝ 2 z →
          (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
            parabolicLinearOp b c z x t = R_t (x, t) * f x) →
          (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
          carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
          (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
          (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
              D_Γ ^ 2 →
          Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤
            C_stab * M ^ (1 - (Φ₀ - Φ_end) / (Φ_max - Φ_end)) *
              (D_Γ + D₀) ^ ((Φ₀ - Φ_end) / (Φ_max - Φ_end)) := by
  obtain ⟨Γ', hΓ_le, hΓ'_sub, hΓ'_meas, hnull, hΓ'_sign⟩ :=
    augment_observation_null hΩ hGG hΓ_sub hΓ_meas hd hΓ_sign
  obtain ⟨lam₀, hlam₀, hstab_all⟩ := parabolic_inverse_source_holder_stability (M_R := M_R)
    hΩ.isOpen hΩ.isBounded (isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG)
    hΓ'_sub hΓ'_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ'_sign hβ hδ hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨C_stab, hC_stab, hstab⟩ := hstab_all lam hlam Φ_end Φ₀ Φ_max h1 h2 h3 h4 h5
  refine ⟨C_stab, hC_stab,
    fun f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_b hz hbc
      hpde hinit hSE hf_M hΓ_bd ↦ ?_⟩
  exact hstab f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_b
    hz (dirichlet_normal_align_of_contDiff hΩ D hz hbc) hpde hinit hSE hf_M
    (by simp_rw [fun t ↦ boundary_integral_smoothNormalBundle_sq_eq hΩ hGG hΓ_meas hΓ_le hnull
      (fun y ↦ z (y, t))]; exact hΓ_bd)

/-- **Conditional H\"older stability under non-strict endpoint bound on smooth domains.** -/
theorem parabolic_inverse_source_holder_stability_of_le_of_smoothDomain
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max κ : ℝ, Φ_end < Φ₀ → Φ₀ < Φ_max →
        0 < κ → κ < (Φ₀ - Φ_end) / (Φ_max - Φ_end) →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∃ C_stab > 0,
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
          (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
          (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
          0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
          Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
          IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
          (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
          Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
          (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 → ContDiff ℝ 2 z →
          (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
          (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
            parabolicLinearOp b c z x t = R_t (x, t) * f x) →
          (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
          carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
          (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
          (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
            ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
              D_Γ ^ 2 →
          Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  obtain ⟨Γ', hΓ_le, hΓ'_sub, hΓ'_meas, hnull, hΓ'_sign⟩ :=
    augment_observation_null hΩ hGG hΓ_sub hΓ_meas hd hΓ_sign
  obtain ⟨lam₀, hlam₀, hstab_all⟩ := parabolic_inverse_source_holder_stability_of_le (M_R := M_R)
    hΩ.isOpen hΩ.isBounded (isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG)
    hΓ'_sub hΓ'_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ'_sign hβ hδ hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max κ h1 h2 h3 h4 h5 h6 h7 ↦ ?_⟩
  obtain ⟨C_stab, hC_stab, hstab⟩ := hstab_all lam hlam Φ_end Φ₀ Φ_max κ h1 h2 h3 h4 h5 h6 h7
  refine ⟨C_stab, hC_stab,
    fun f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_b hz hbc
      hpde hinit hSE hf_M hΓ_bd ↦ ?_⟩
  exact hstab f R_t ρ g₀ z M D_Γ D₀ hM hDΓ hD₀ hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_b
    hz (dirichlet_normal_align_of_contDiff hΩ D hz hbc) hpde hinit hSE hf_M
    (by simp_rw [fun t ↦ boundary_integral_smoothNormalBundle_sq_eq hΩ hGG hΓ_meas hΓ_le hnull
      (fun y ↦ z (y, t))]; exact hΓ_bd)

/-- **Uniqueness for parabolic inverse source problems on smooth bounded domains.** -/
theorem parabolic_inverse_source_uniqueness_of_smoothDomain
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d β δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∀ Φ_end Φ₀ Φ_max : ℝ, Φ_end < Φ₀ → Φ₀ ≤ Φ_max →
        (∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam β t₀ x t₀) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max) →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        (∫ x in Ω, g₀ x ^ 2) = 0 → ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) = 0 →
        (∫ x in Ω₀, f x ^ 2) = 0 := by
  obtain ⟨Γ', hΓ_le, hΓ'_sub, hΓ'_meas, hnull, hΓ'_sign⟩ :=
    augment_observation_null hΩ hGG hΓ_sub hΓ_meas hd hΓ_sign
  obtain ⟨lam₀, hlam₀, huniq_all⟩ := parabolic_inverse_source_uniqueness (M_R := M_R)
    hΩ.isOpen hΩ.isBounded (isGaussGreenBoundaryDomain_smoothNormalBundle hΩ hGG)
    hΓ'_sub hΓ'_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ'_sign hβ hδ hb_meas hc_meas hb_bd hc_bd hr₀
  refine ⟨lam₀, hlam₀, fun lam hlam Φ_end Φ₀ Φ_max h1 h2 h3 h4 h5
      f R_t ρ g₀ z hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz hbc hpde hinit hΓ_z ↦ ?_⟩
  exact huniq_all lam hlam Φ_end Φ₀ Φ_max h1 h2 h3 h4 h5 f R_t ρ g₀ z
    hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz
    (dirichlet_normal_align_of_contDiff hΩ D hz hbc) hpde hinit
    (by simp_rw [fun t ↦ boundary_integral_smoothNormalBundle_sq_eq hΩ hGG hΓ_meas hΓ_le hnull
      (fun y ↦ z (y, t))]; exact hΓ_z)

/-- **Automatic-threshold conditional H\"older stability on smooth bounded domains.**
Given a globally critical-point-free $C^4$ weight $d$ with $\langle \nabla d, \nu \rangle \le 0$
almost everywhere on $\partial\Omega \setminus \Gamma$, constructs $\beta > 0$, $\lambda > 0$,
and strict phase bounds $\Phi_{\mathrm{end}} < \Phi_0 < \Phi_{\max}$ automatically for *every*
measurable $\Omega_0 \subseteq \Omega$, yielding an interior H\"older exponent
$\kappa \in (0, 1)$. -/
theorem parabolic_inverse_source_holder_stability_auto
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {c_d δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hd : ContDiff ℝ 4 d)
    (hc_d : 0 < c_d) (hgrad_d : ∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_stab > 0,
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
        0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 → ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
        (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
            D_Γ ^ 2 →
        Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one,
      fun _ _ _ _ _ M D_Γ D₀ hM hDΓ hD₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [eq_empty_of_subset hΩ₀_sub rfl, setIntegral_empty, Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg (add_nonneg hDΓ hD₀) _)
  obtain ⟨x_min, _, hx_min⟩ := hΩ.isCompact_closure.exists_isMinOn
    (hΩ_ne.mono subset_closure) hd.continuous.continuousOn
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := hΩ.isCompact_closure.exists_isMaxOn
    (hΩ_ne.mono subset_closure) hd.continuous.continuousOn
  let d_min : ℝ := d x_min
  let d_max : ℝ := d x_max
  have hd_min_le_max : d_min ≤ d_max := hx_min hx_max_mem
  let β : ℝ := (d_max - d_min + 2) / δ ^ 2
  have hβ_pos : 0 < β := div_pos (by linarith) (sq_pos_of_pos hδ)
  obtain ⟨lam₀, hlam₀, hstab_all⟩ := parabolic_inverse_source_holder_stability_of_smoothDomain
    (M_R := M_R) hΩ hGG hΓ_sub hΓ_meas hΩ₀_sub hΩ₀_meas hd hc_d hgrad_d hΓ_sign hβ_pos.le hδ
    hb_meas hc_meas hb_bd hc_bd hr₀
  let Φ_end : ℝ := Real.exp (lam₀ * (d_min - 1))
  let Φ₀ : ℝ := Real.exp (lam₀ * d_min)
  let Φ_max : ℝ := Real.exp (lam₀ * (d_max + 1))
  have hΦ_lt1 : Φ_end < Φ₀ := Real.exp_lt_exp.mpr (by nlinarith)
  have hΦ_lt2 : Φ₀ < Φ_max := Real.exp_lt_exp.mpr (by nlinarith)
  let κ : ℝ := (Φ₀ - Φ_end) / (Φ_max - Φ_end)
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hΦ_lt1) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨C_stab, hC_stab, hstab⟩ := hstab_all lam₀ le_rfl Φ_end Φ₀ Φ_max hΦ_lt1 hΦ_lt2.le
    (fun x hx ↦ by
      have hdx_min : d_min ≤ d x := hx_min (subset_closure (hΩ₀_sub hx))
      simp only [carlemanPhi_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdx_min hlam₀.le))
    (fun x hx ↦ by
      have hdx_max : d x ≤ d_max := hx_max hx
      have hβδ : β * (t₀ + δ - t₀) ^ 2 = d_max - d_min + 2 := by
        dsimp only [β]; rw [add_sub_cancel_left, div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne']
      simp only [carlemanPhi_apply, hβδ]
      exact Real.exp_lt_exp.mpr (by nlinarith))
    (fun x hx ↦ by
      have hdx_max : d x ≤ d_max := hx_max hx
      simp only [carlemanPhi_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨κ, hκ_Ioo, C_stab, hC_stab, hstab⟩

end SmoothCarleman

end TauCeti.PDE
