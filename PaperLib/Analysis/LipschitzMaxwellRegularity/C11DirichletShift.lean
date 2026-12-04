module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.C11BoundaryShear
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Analysis.Sobolev.Wkp.Gluing

import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Global $H^2$ Dirichlet Shift Regularity for Poisson's Equation on Bounded $C^{1,1}$ Domains

This module establishes Pillar 4 of the Amrouche--Bernardi--Dauge--Girault $C^{1,1}$ curl--div
regularity proof: for any bounded uniformly $C^{1,1}$ domain $\Omega \subset \mathbb{R}^3$, any
weak solution $p \in H_0^1(\Omega)$ of $-\Delta p = f$ with $f \in L^2(\Omega)$ belongs to
$H^2(\Omega) = W^{2,2}(\Omega)$, i.e., there exists $W \in W^{2,2}(\Omega)$ with
`Wkp.lowerOrder 1 W = (p : W1p volume Ω 2)`.

## Main declarations

* `MeasureTheory.exists_wkp_two_of_weak_poisson_dirichlet`: global $H^2(\Omega)$ shift regularity
  for weak Dirichlet solutions of Poisson's equation on bounded $C^{1,1}$ domains in
  $\mathbb{R}^3$.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Distributions

namespace MeasureTheory

private lemma fderiv_shearInverse_comp_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v : Euclid3) :
    (fderiv ℝ C.shearInverse (C.shearForward v)).comp (fderiv ℝ C.shearForward v) =
      ContinuousLinearMap.id ℝ Euclid3 := by
  have hcomp : HasFDerivAt (C.shearInverse ∘ C.shearForward)
      ((fderiv ℝ C.shearInverse (C.shearForward v)).comp (fderiv ℝ C.shearForward v)) v :=
    (C.differentiable_shearInverse hd (C.shearForward v)).hasFDerivAt.comp v
      (C.differentiable_shearForward hd v).hasFDerivAt
  have hid : C.shearInverse ∘ C.shearForward = id := funext C.shearInverse_shearForward
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id v)

private lemma adjoint_fderiv_shearForward_comp_shearInverse (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v : Euclid3) :
    (fderiv ℝ C.shearForward v).adjoint.comp (fderiv ℝ C.shearInverse (C.shearForward v)).adjoint =
      ContinuousLinearMap.id ℝ Euclid3 := by
  rw [← ContinuousLinearMap.adjoint_comp, fderiv_shearInverse_comp_shearForward C hd v,
    ContinuousLinearMap.adjoint_id]

private lemma norm_le_mul_fderiv_shearForward (C : BoundaryGraphChart 3) {M : ℝ}
    (hd : Differentiable ℝ C.profile) (hbd : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M)
    (v w : Euclid3) :
    ‖w‖ ≤ (1 + M) * ‖fderiv ℝ C.shearForward v w‖ := by
  have hinv := congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L w)
    (fderiv_shearInverse_comp_shearForward C hd v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
  calc ‖w‖ = ‖fderiv ℝ C.shearInverse (C.shearForward v) (fderiv ℝ C.shearForward v w)‖ := by
        rw [hinv]
    _ ≤ ‖fderiv ℝ C.shearInverse (C.shearForward v)‖ * ‖fderiv ℝ C.shearForward v w‖ :=
        (fderiv ℝ C.shearInverse (C.shearForward v)).le_opNorm _
    _ ≤ (1 + M) * ‖fderiv ℝ C.shearForward v w‖ :=
        mul_le_mul_of_nonneg_right (C.norm_fderiv_shearInverse_le hd hbd _) (norm_nonneg _)

private lemma matrixBilinearForm_pullbackPrincipal_one_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v u w : Euclid3) :
    matrixBilinearForm (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) v)
        u w =
      ⟪(fderiv ℝ C.shearInverse (C.shearForward v)).adjoint u,
        (fderiv ℝ C.shearInverse (C.shearForward v)).adjoint w⟫_ℝ := by
  have hdet1 : |(fderiv ℝ C.shearForward v).det| = 1 := C.abs_det_fderiv_shearForward hd v
  have hdet0 : (fderiv ℝ C.shearForward v).det ≠ 0 :=
    abs_pos.mp (by rw [hdet1]; exact zero_lt_one)
  have hadj : ∀ z : Euclid3,
      (fderiv ℝ C.shearForward v).adjoint
        ((fderiv ℝ C.shearInverse (C.shearForward v)).adjoint z) = z := fun z ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L z)
        (adjoint_fderiv_shearForward_comp_shearInverse C hd v)
  have hpb := matrixBilinearForm_pullbackPrincipal (Φ := C.shearForward)
    (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) hdet0
    ((fderiv ℝ C.shearInverse (C.shearForward v)).adjoint u)
    ((fderiv ℝ C.shearInverse (C.shearForward v)).adjoint w)
  simp only [hadj, hdet1, one_mul, matrixBilinearForm_apply, Matrix.one_mulVec] at hpb
  rw [matrixBilinearForm_apply, hpb, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma lipschitzWith_matrixBilinearForm_pullbackPrincipal_shearForward
    (C : BoundaryGraphChart 3) {M : ℝ} (hM : 0 ≤ M) (hd : Differentiable ℝ C.profile)
    (hbd : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hlip : ∀ a b, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖) :
    LipschitzWith ⟨2 * M * (1 + M) ^ 2, by positivity⟩
      (fun v ↦ matrixBilinearForm
        (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) v)) := by
  let G : Euclid3 → Euclid3 →L[ℝ] Euclid3 := fun v ↦ fderiv ℝ C.shearInverse (C.shearForward v)
  have hG_bd : ∀ v, ‖G v‖ ≤ 1 + M := fun v ↦ C.norm_fderiv_shearInverse_le hd hbd _
  have hG_lip : ∀ x y, ‖G x - G y‖ ≤ M * (1 + M) * ‖x - y‖ := fun x y ↦ by
    have hinv := (C.lipschitzWith_fderiv_shearInverse hM hd hlip).dist_le_mul
      (C.shearForward x) (C.shearForward y)
    rw [dist_eq_norm, dist_eq_norm] at hinv
    have hfwd : ‖C.shearForward x - C.shearForward y‖ ≤ (1 + M) * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ C.differentiable_shearForward hd z)
        (fun z _ ↦ C.norm_fderiv_shearForward_le hd hbd z) (mem_univ y) (mem_univ x)
    calc ‖G x - G y‖ ≤ M * ‖C.shearForward x - C.shearForward y‖ := hinv
      _ ≤ M * ((1 + M) * ‖x - y‖) := mul_le_mul_of_nonneg_left hfwd hM
      _ = M * (1 + M) * ‖x - y‖ := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) (norm_nonneg _)) fun w ↦ ?_
  have hsub : (matrixBilinearForm
        (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x) -
      matrixBilinearForm
        (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y)) u w =
      ⟪(G x - G y).adjoint u, (G x).adjoint w⟫_ℝ + ⟪(G y).adjoint u, (G x - G y).adjoint w⟫_ℝ := by
    simp only [sub_apply,
      matrixBilinearForm_pullbackPrincipal_one_shearForward C hd, map_sub]
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hsub, Real.norm_eq_abs]
  have h1 : |⟪(G x - G y).adjoint u, (G x).adjoint w⟫_ℝ| ≤
      ‖G x - G y‖ * ‖u‖ * ((1 + M) * ‖w‖) := by
    calc |⟪(G x - G y).adjoint u, (G x).adjoint w⟫_ℝ|
        ≤ ‖(G x - G y).adjoint u‖ * ‖(G x).adjoint w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖(G x - G y).adjoint‖ * ‖u‖) * (‖(G x).adjoint‖ * ‖w‖) :=
          mul_le_mul ((G x - G y).adjoint.le_opNorm u) ((G x).adjoint.le_opNorm w)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖G x - G y‖ * ‖u‖) * (‖G x‖ * ‖w‖) := by
          simp only [LinearIsometryEquiv.norm_map]
      _ ≤ (‖G x - G y‖ * ‖u‖) * ((1 + M) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG_bd x) (norm_nonneg w))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 : |⟪(G y).adjoint u, (G x - G y).adjoint w⟫_ℝ| ≤
      ((1 + M) * ‖u‖) * (‖G x - G y‖ * ‖w‖) := by
    calc |⟪(G y).adjoint u, (G x - G y).adjoint w⟫_ℝ|
        ≤ ‖(G y).adjoint u‖ * ‖(G x - G y).adjoint w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖(G y).adjoint‖ * ‖u‖) * (‖(G x - G y).adjoint‖ * ‖w‖) :=
          mul_le_mul ((G y).adjoint.le_opNorm u) ((G x - G y).adjoint.le_opNorm w)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖G y‖ * ‖u‖) * (‖G x - G y‖ * ‖w‖) := by
          simp only [LinearIsometryEquiv.norm_map]
      _ ≤ ((1 + M) * ‖u‖) * (‖G x - G y‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG_bd y) (norm_nonneg u))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc |⟪(G x - G y).adjoint u, (G x).adjoint w⟫_ℝ +
          ⟪(G y).adjoint u, (G x - G y).adjoint w⟫_ℝ|
      ≤ |⟪(G x - G y).adjoint u, (G x).adjoint w⟫_ℝ| +
          |⟪(G y).adjoint u, (G x - G y).adjoint w⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖G x - G y‖ * ‖u‖ * ((1 + M) * ‖w‖) + ((1 + M) * ‖u‖) * (‖G x - G y‖ * ‖w‖) :=
        add_le_add h1 h2
    _ = 2 * (1 + M) * ‖G x - G y‖ * ‖u‖ * ‖w‖ := by ring
    _ ≤ 2 * (1 + M) * (M * (1 + M) * ‖x - y‖) * ‖u‖ * ‖w‖ := by
        have hnonneg : 0 ≤ 2 * (1 + M) := by positivity
        have hstep := mul_le_mul_of_nonneg_left (hG_lip x y) hnonneg
        have hstep2 := mul_le_mul_of_nonneg_right hstep (norm_nonneg u)
        exact mul_le_mul_of_nonneg_right hstep2 (norm_nonneg w)
    _ = (2 * M * (1 + M) ^ 2 : ℝ) * ‖x - y‖ * ‖u‖ * ‖w‖ := by ring

private lemma chart_cutoff_pullback_w1p0 {Ω : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hopen : IsOpen Ω)
    (d : C11BoundaryChart r₀ M Ω)
    (p : W1p0 (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2)
    (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ (shearBox r₀ M : Set Euclid3)) :
    let Ω_open : Opens Euclid3 := ⟨Ω, hopen⟩
    let C := d.chart
    let box : Opens Euclid3 := shearBox r₀ M
    let U_half : Opens Euclid3 := box ⊓ upperHalfSpace3
    let Vbox : Opens Euclid3 :=
      ⟨C.shearForward '' (box : Set Euclid3),
        (C.shearHomeomorph d.contDiff.continuous).isOpenMap _ box.isOpen⟩
    let Ω_chart : Opens Euclid3 := Ω_open ⊓ Vbox
    ∀ (hmaps_fwd : MapsTo C.shearForward (U_half : Set Euclid3) (Ω_chart : Set Euclid3)),
    ∃ v : W1p0 (volume : Measure Euclid3) U_half 2,
      W1p.value (v : W1p (volume : Measure Euclid3) U_half 2) =ᵐ[volume.restrict U_half]
        fun x ↦ ψ x * W1p.value
          (W1p.compL (mu := (volume : Measure Euclid3)) (U := U_half) (V := Ω_chart) (p := 2)
            C.shearForward ENNReal.ofNat_ne_top
            (C.differentiable_shearForward (d.contDiff.differentiable one_ne_zero)).differentiableOn
            C.shearForward_injective.injOn hmaps_fwd
            (fun y _ ↦ C.norm_fderiv_shearForward_le
              (d.contDiff.differentiable one_ne_zero) d.fderiv_le y)
            zero_lt_one
            (fun y _ ↦ by rw [C.abs_det_fderiv_shearForward
              (d.contDiff.differentiable one_ne_zero) y])
            (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
              (p : W1p (volume : Measure Euclid3) Ω_open 2))) x := by
  intro Ω_open C box U_half Vbox Ω_chart hmaps_fwd
  have hdiff : Differentiable ℝ C.profile := d.contDiff.differentiable one_ne_zero
  have hcont : Continuous C.profile := d.contDiff.continuous
  obtain ⟨Mψ, hMψ, hψM, hgM⟩ :=
    (hψ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  let compOp : W1p (volume : Measure Euclid3) Ω_chart 2 →L[ℝ]
      W1p (volume : Measure Euclid3) U_half 2 :=
    W1p.compL (mu := (volume : Measure Euclid3)) (U := U_half) (V := Ω_chart) (p := 2)
      C.shearForward ENNReal.ofNat_ne_top
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
  let smulOp : W1p (volume : Measure Euclid3) U_half 2 →L[ℝ]
      W1p (volume : Measure Euclid3) U_half 2 :=
    W1p.contDiffSMulL ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
  let L : W1p (volume : Measure Euclid3) Ω_open 2 →L[ℝ]
      W1p (volume : Measure Euclid3) U_half 2 :=
    smulOp.comp (compOp.comp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)))
  have hL_mem : L (p : W1p (volume : Measure Euclid3) Ω_open 2) ∈
      w1p0Submodule (volume : Measure Euclid3) U_half 2 := by
    have hclosed : IsClosed (L ⁻¹' (w1p0Submodule (volume : Measure Euclid3) U_half 2 :
        Set (W1p (volume : Measure Euclid3) U_half 2))) :=
      (w1p0Submodule volume U_half 2).isClosed.preimage L.continuous
    have htest : ∀ φ : 𝓓(Ω_open, ℝ),
        W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ ∈
          L ⁻¹' (w1p0Submodule (volume : Measure Euclid3) U_half 2 :
            Set (W1p (volume : Measure Euclid3) U_half 2)) := by
      intro φ
      change L (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ) ∈
        w1p0Submodule (volume : Measure Euclid3) U_half 2
      let K : Set Euclid3 := tsupport ψ ∩ C.shearInverse '' tsupport (φ : Euclid3 → ℝ)
      have hK_cpt : IsCompact K :=
        hψ_cpt.isCompact.inter_right
          (φ.hasCompactSupport.isCompact.image
            (C.shearHomeomorph hcont).continuous_invFun).isClosed
      have hK_sub : K ⊆ (U_half : Set Euclid3) := by
        rintro v ⟨hvψ, x, hxφ, hxv⟩
        have hvbox : v ∈ (box : Set Euclid3) := hψ_supp hvψ
        have hxΩ : x ∈ Ω := φ.tsupport_subset hxφ
        have hfv : C.shearForward v = x := by rw [← hxv, C.shearForward_shearInverse]
        exact ⟨hvbox, (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
          d.matchesCylinder hvbox).1.mp (hfv.symm ▸ hxΩ)⟩
      refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK_cpt hK_sub ?_
      have hmap_fwd : ((volume : Measure Euclid3).restrict (U_half : Set Euclid3)).map
          C.shearForward ≤ (ENNReal.ofReal 1)⁻¹ •
            (volume : Measure Euclid3).restrict (Ω_chart : Set Euclid3) :=
        map_restrict_le_smul_restrict_of_differentiableOn volume U_half.isOpen
          (C.differentiable_shearForward hdiff).differentiableOn
          C.shearForward_injective.injOn hmaps_fwd zero_lt_one
          (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
      have hac_fwd := Measure.absolutelyContinuous_of_le_smul hmap_fwd
      have hres_φ : (W1p.value (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
          (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ)) : Euclid3 → ℝ) =ᵐ[
            volume.restrict (Ω_chart : Set Euclid3)] (φ : Euclid3 → ℝ) := by
        filter_upwards [W1p.value_restrictL_ae (inf_le_left : Ω_chart ≤ Ω_open)
            (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left)
            (W1p.value_ofTestFunctionₗ_ae (mu := (volume : Measure Euclid3))
              (Omega := Ω_open) (p := 2) φ)] with x h1 h2
        rw [h1, h2]
      have hcomp_φ := W1p.value_compL_ae (mu := (volume : Measure Euclid3))
        (U := U_half) (V := Ω_chart) C.shearForward ENNReal.ofNat_ne_top
        (C.differentiable_shearForward hdiff).differentiableOn
        C.shearForward_injective.injOn hmaps_fwd
        (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
        (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
        (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
          (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))
      have hL_eq : L (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ) =
          W1p.contDiffSMul ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
            (compOp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
              (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))) := by
        dsimp only [L, smulOp, ContinuousLinearMap.comp_apply]
        exact W1p.contDiffSMulL_apply hψ_cd hMψ _ _ _
      rw [hL_eq]
      filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
          (compOp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
            (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))),
        hcomp_φ, ae_comp_of_map_absolutelyContinuous
          (C.shearHomeomorph hcont).continuous_toFun.aemeasurable hac_fwd hres_φ]
        with v hmul hcomp hφv hvnot
      have hcomp' : W1p.value (compOp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
          (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))) v =
          W1p.value (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
            (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))
            (C.shearForward v) := hcomp
      have hφv' : W1p.value (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
          (W1p.ofTestFunctionₗ (volume : Measure Euclid3) Ω_open 2 φ))
          (C.shearForward v) = (φ : Euclid3 → ℝ) (C.shearForward v) := hφv
      rw [hmul, hcomp', hφv', smul_eq_mul]
      by_cases hvψ : v ∈ tsupport ψ
      · have hnotφ : C.shearForward v ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦
          hvnot ⟨hvψ, C.shearForward v, h, C.shearInverse_shearForward v⟩
        rw [image_eq_zero_of_notMem_tsupport hnotφ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hvψ, zero_mul]
    exact w1p0Submodule_subset_of_isClosed hclosed htest p.2
  refine ⟨⟨L (p : W1p (volume : Measure Euclid3) Ω_open 2), hL_mem⟩, ?_⟩
  have hLp : L (p : W1p (volume : Measure Euclid3) Ω_open 2) =
      W1p.contDiffSMul ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (compOp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
          (p : W1p (volume : Measure Euclid3) Ω_open 2))) := by
    dsimp only [L, smulOp, ContinuousLinearMap.comp_apply]
    exact W1p.contDiffSMulL_apply hψ_cd hMψ _ _ _
  change W1p.value (L (p : W1p (volume : Measure Euclid3) Ω_open 2)) =ᵐ[volume.restrict U_half] _
  rw [hLp]
  filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      (compOp (W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open)
        (p : W1p (volume : Measure Euclid3) Ω_open 2)))] with v hv
  simpa only [smul_eq_mul] using hv

private lemma chart_wkp_two_of_weak_poisson_dirichlet {Ω : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hopen : IsOpen Ω)
    (d : C11BoundaryChart r₀ M Ω)
    (p : W1p0 (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2)
    (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
    (hp : ∀ v : W1p0 (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (p : W1p (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2)
        (v : W1p (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2) x) :
    let Ω_open : Opens Euclid3 := ⟨Ω, hopen⟩
    let Vsmall : Opens Euclid3 :=
      ⟨d.chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3),
        (d.chart.shearHomeomorph d.contDiff.continuous).isOpenMap _ (shearSmallBox r₀ M).isOpen⟩
    ∃ W : Wkp (volume : Measure Euclid3) (Ω_open ⊓ Vsmall) 2 2,
      Wkp.value 2 W =ᵐ[volume.restrict ((Ω_open ⊓ Vsmall : Opens Euclid3) : Set Euclid3)]
        W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2) := by
  intro Ω_open Vsmall
  let C := d.chart
  have hdiff : Differentiable ℝ C.profile := d.contDiff.differentiable one_ne_zero
  have hcont : Continuous C.profile := d.contDiff.continuous
  let box : Opens Euclid3 := shearBox r₀ M
  let small : Opens Euclid3 := shearSmallBox r₀ M
  let U_half : Opens Euclid3 := box ⊓ upperHalfSpace3
  let Vbox : Opens Euclid3 :=
    ⟨C.shearForward '' (box : Set Euclid3), (C.shearHomeomorph hcont).isOpenMap _ box.isOpen⟩
  let Ω_chart : Opens Euclid3 := Ω_open ⊓ Vbox
  have hmaps_fwd : MapsTo C.shearForward (U_half : Set Euclid3) (Ω_chart : Set Euclid3) := by
    intro v hv
    exact ⟨(C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
      d.matchesCylinder hv.1).1.mpr hv.2, ⟨v, hv.1, rfl⟩⟩
  have hmaps_inv : MapsTo C.shearInverse (Ω_chart : Set Euclid3) (U_half : Set Euclid3) := by
    rintro x ⟨hxΩ, v, hvbox, rfl⟩
    rw [C.shearInverse_shearForward]
    exact ⟨hvbox, (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
      d.matchesCylinder hvbox).1.mp hxΩ⟩
  let u_chart : W1p (volume : Measure Euclid3) Ω_chart 2 :=
    W1p.restrictL (inf_le_left : Ω_chart ≤ Ω_open) (p : W1p (volume : Measure Euclid3) Ω_open 2)
  let u_half : W1p (volume : Measure Euclid3) U_half 2 :=
    W1p.compL C.shearForward ENNReal.ofNat_ne_top
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) u_chart
  have hp_chart : ∀ w : W1p0 (volume : Measure Euclid3) Ω_chart 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        u_chart (w : W1p (volume : Measure Euclid3) Ω_chart 2) =
      ∫ y in (Ω_chart : Set Euclid3),
        f y * W1p.value (w : W1p (volume : Measure Euclid3) Ω_chart 2) y :=
    fun w ↦ energyFormH1_restrictL_eq_setIntegral (inf_le_left : Ω_chart ≤ Ω_open) hp w
  have hp_half_raw : ∀ w : W1p0 (volume : Measure Euclid3) U_half 2,
      energyFormH1 (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (pullbackDrift C.shearForward 0) (pullbackDensity C.shearForward 0)
        u_half (w : W1p (volume : Measure Euclid3) U_half 2) =
      ∫ v in (U_half : Set Euclid3),
        pullbackDensity C.shearForward f v *
          W1p.value (w : W1p (volume : Measure Euclid3) U_half 2) v :=
    fun w ↦ energyFormH1_compL_eq_setIntegral
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
      (C.differentiable_shearInverse hdiff).differentiableOn hmaps_inv
      (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
      (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
      (fun v _ ↦ C.shearInverse_shearForward v)
      (fun x _ ↦ C.shearForward_shearInverse x) hp_chart w
  have hf_chart : MemLp (f : Euclid3 → ℝ) 2 ((volume : Measure Euclid3).restrict Ω_chart) :=
    (Lp.memLp f).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl)
  have hf_pb : MemLp (pullbackDensity C.shearForward f) 2
      ((volume : Measure Euclid3).restrict U_half) :=
    memLp_pullbackDensity (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) hf_chart
  let f_half : Lp ℝ 2 ((volume : Measure Euclid3).restrict U_half) := hf_pb.toLp _
  have hp_half : ∀ w : W1p0 (volume : Measure Euclid3) U_half 2,
      energyFormH1 (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (pullbackDrift C.shearForward 0) (pullbackDensity C.shearForward 0)
        u_half (w : W1p (volume : Measure Euclid3) U_half 2) =
      ∫ v in (U_half : Set Euclid3),
        f_half v * W1p.value (w : W1p (volume : Measure Euclid3) U_half 2) v := by
    intro w
    rw [hp_half_raw w]
    refine setIntegral_congr_ae U_half.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' U_half.isOpen.measurableSet).mp hf_pb.coeFn_toLp]
      with v hv hvU
    rw [hv hvU]
  have hν : chartVertVec ≠ 0 := by
    intro h
    have := congrArg (fun x : Euclid3 ↦ x 2) h
    simp [chartVertVec_apply] at this
  have hH : ∀ v : Euclid3, v ∈ upperHalfSpace3 ↔ (0 : ℝ) < ⟪v, chartVertVec⟫_ℝ := by
    intro v
    have hinner : ⟪v, chartVertVec⟫_ℝ = v 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [chartVertVec_apply]
    rw [hinner]
    rfl
  have hΩU : (U_half : Set Euclid3) ∩ (box : Set Euclid3) =
      (upperHalfSpace3 : Set Euclid3) ∩ (box : Set Euclid3) := by
    ext v
    simp [U_half, and_comm]
  have hs_ne : ((U_half : Set Euclid3) ∩ (box : Set Euclid3)).Nonempty := by
    refine ⟨(r₀ / 4) • chartVertVec, ?_⟩
    have hbox_mem : (r₀ / 4) • chartVertVec ∈ (box : Set Euclid3) := by
      refine ⟨?_, ?_⟩
      · have htan : tangentialCoord ((r₀ / 4) • chartVertVec) = 0 := by
          ext i
          have hi : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [tangentialCoord_apply, chartVertVec_apply, hi]
        rw [htan, norm_zero]
        positivity
      · simp only [PiLp.smul_apply, chartVertVec_apply, ↓reduceIte, smul_eq_mul, mul_one,
          abs_of_pos (by positivity : 0 < r₀ / 4)]
        nlinarith
    have hup_mem : (r₀ / 4) • chartVertVec ∈ (upperHalfSpace3 : Set Euclid3) := by
      change 0 < ((r₀ / 4) • chartVertVec) 2
      simp only [PiLp.smul_apply, chartVertVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
      positivity
    exact ⟨⟨hbox_mem, hup_mem⟩, hbox_mem⟩
  have ha_ell : UniformlyEllipticOn ((U_half : Set Euclid3) ∩ (box : Set Euclid3))
      (pullbackPrincipal C.shearForward (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)))
      (1 * 1 / (1 + M) ^ 2) ((1 + M) ^ Fintype.card (Fin 3) * (1 + M) ^ 2 * 1) :=
    (uniformlyEllipticOn_const_one_one (Ω_chart : Set Euclid3)).pullbackPrincipal
      (fun v hv ↦ hmaps_fwd hv.1) hs_ne
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v)
      (fun v _ w ↦ norm_le_mul_fderiv_shearForward C hdiff d.fderiv_le v w)
      zero_lt_one (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
  have ha_lip := (lipschitzWith_matrixBilinearForm_pullbackPrincipal_shearForward
    C hM.le hdiff d.fderiv_le d.fderiv_lip).lipschitzOnWith
    (s := (U_half : Set Euclid3) ∩ (box : Set Euclid3))
  have hb_zero : pullbackDrift C.shearForward (0 : Euclid3 → Euclid3) = 0 := by
    ext v i; simp [pullbackDrift_apply]
  have hc_zero : pullbackDensity C.shearForward (0 : Euclid3 → ℝ) = 0 := by
    ext v; simp [pullbackDensity_apply]
  have hb_mem : MemLp (pullbackDrift C.shearForward (0 : Euclid3 → Euclid3)) ⊤
      ((volume : Measure Euclid3).restrict U_half) := by
    rw [hb_zero]; exact memLp_top_const (0 : Euclid3)
  have hc_mem : MemLp (pullbackDensity C.shearForward (0 : Euclid3 → ℝ)) ⊤
      ((volume : Measure Euclid3).restrict U_half) := by
    rw [hc_zero]; exact memLp_top_const (0 : ℝ)
  have hu0 : ∀ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (box : Set Euclid3) →
      ∃ v : W1p0 (volume : Measure Euclid3) U_half 2,
        W1p.value (v : W1p (volume : Measure Euclid3) U_half 2) =ᵐ[volume.restrict U_half]
          fun x ↦ ψ x * W1p.value u_half x :=
    fun ψ hψ_cd hψ_cpt hψ_supp ↦
      chart_cutoff_pullback_w1p0 hr₀ hM hopen d p ψ hψ_cd hψ_cpt hψ_supp hmaps_fwd
  obtain ⟨W_half, hW_half⟩ := ha_ell.exists_lowerOrder_eq_restrictL_of_halfSpace
    hν hH hΩU ha_lip hb_mem hc_mem hp_half hu0
    (isCompact_closure_shearSmallBox hr₀ hM.le)
    (closure_shearSmallBox_subset_shearBox hr₀ hM.le)
  have hmaps_inv_small : MapsTo C.shearInverse
      ((Ω_open ⊓ Vsmall : Opens Euclid3) : Set Euclid3)
      ((U_half ⊓ small : Opens Euclid3) : Set Euclid3) := by
    rintro x ⟨hxΩ, v, hvsmall, rfl⟩
    rw [C.shearInverse_shearForward]
    have hvbox : v ∈ (box : Set Euclid3) :=
      closure_shearSmallBox_subset_shearBox hr₀ hM.le (subset_closure hvsmall)
    exact ⟨⟨hvbox, (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
      d.matchesCylinder hvbox).1.mp hxΩ⟩, hvsmall⟩
  obtain ⟨W, hW⟩ := exists_wkp_two_comp_of_c11
    (U := Ω_open ⊓ Vsmall) (V := U_half ⊓ small) (Φ := C.shearInverse) (L := 1 + M) (c := 1)
    (K := ⟨M, hM.le⟩)
    (C.differentiable_shearInverse hdiff).differentiableOn
    C.shearInverse_injective.injOn hmaps_inv_small
    (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
    (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
    (C.lipschitzWith_fderiv_shearInverse hM.le hdiff d.fderiv_lip).lipschitzOnWith W_half
  refine ⟨W, ?_⟩
  have hmap_inv_small : ((volume : Measure Euclid3).restrict
      ((Ω_open ⊓ Vsmall : Opens Euclid3) : Set Euclid3)).map C.shearInverse ≤
      (ENNReal.ofReal 1)⁻¹ •
        (volume : Measure Euclid3).restrict ((U_half ⊓ small : Opens Euclid3) : Set Euclid3) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume (Ω_open ⊓ Vsmall).isOpen
      (C.differentiable_shearInverse hdiff).differentiableOn
      C.shearInverse_injective.injOn hmaps_inv_small zero_lt_one
      (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
  have hac_inv_small := Measure.absolutelyContinuous_of_le_smul hmap_inv_small
  have hmap_fwd : ((volume : Measure Euclid3).restrict (U_half : Set Euclid3)).map C.shearForward ≤
      (ENNReal.ofReal 1)⁻¹ • (volume : Measure Euclid3).restrict (Ω_chart : Set Euclid3) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume U_half.isOpen
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
  have hac_fwd := Measure.absolutelyContinuous_of_le_smul hmap_fwd
  have hu_half_val : (W1p.value u_half : Euclid3 → ℝ) =ᵐ[volume.restrict (U_half : Set Euclid3)]
      fun v ↦ W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2) (C.shearForward v) := by
    have hcomp := W1p.value_compL_ae (mu := (volume : Measure Euclid3))
      (U := U_half) (V := Ω_chart) C.shearForward ENNReal.ofNat_ne_top
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) u_chart
    have hres := W1p.value_restrictL_ae (inf_le_left : Ω_chart ≤ Ω_open)
      (p : W1p (volume : Measure Euclid3) Ω_open 2)
    exact hcomp.trans (ae_comp_of_map_absolutelyContinuous
      (C.shearHomeomorph hcont).continuous_toFun.aemeasurable hac_fwd hres)
  have hWhalf_val : (W1p.value (Wkp.lowerOrder 1 W_half) : Euclid3 → ℝ) =ᵐ[
      volume.restrict ((U_half ⊓ small : Opens Euclid3) : Set Euclid3)]
      fun v ↦ W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2) (C.shearForward v) := by
    rw [hW_half]
    filter_upwards [W1p.value_restrictL_ae (inf_le_left : U_half ⊓ small ≤ U_half) u_half,
      ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : U_half ⊓ small ≤ U_half))
        hu_half_val] with v h1 h2
    rw [h1, h2]
  have hW_val : (Wkp.value 2 W : Euclid3 → ℝ) =ᵐ[
      volume.restrict ((Ω_open ⊓ Vsmall : Opens Euclid3) : Set Euclid3)]
      fun x ↦ W1p.value (Wkp.lowerOrder 1 W_half) (C.shearInverse x) := by
    rw [(Wkp.value_succ 1 W).trans (Wkp.value_one _), hW]
    exact W1p.value_compL_ae (mu := (volume : Measure Euclid3))
      (U := Ω_open ⊓ Vsmall) (V := U_half ⊓ small) C.shearInverse ENNReal.ofNat_ne_top
      (C.differentiable_shearInverse hdiff).differentiableOn
      C.shearInverse_injective.injOn hmaps_inv_small
      (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
      (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x]) (Wkp.lowerOrder 1 W_half)
  filter_upwards [hW_val, ae_comp_of_map_absolutelyContinuous
      (C.shearHomeomorph hcont).continuous_invFun.aemeasurable hac_inv_small hWhalf_val]
    with x h1 h2
  have h2' : W1p.value (Wkp.lowerOrder 1 W_half) (C.shearInverse x) =
      W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2)
        (C.shearForward (C.shearInverse x)) := h2
  rw [h1, h2', C.shearForward_shearInverse]

private lemma exists_interior_open_of_c11 {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (hopen : IsOpen Ω) {N : ℕ} (V : Fin N → Opens Euclid3)
    (hcov_F : frontier Ω ⊆ ⋃ i : Fin N, (V i : Set Euclid3)) :
    ∃ V₀ : Opens Euclid3,
      IsCompact (closure (V₀ : Set Euclid3)) ∧
      closure (V₀ : Set Euclid3) ⊆ Ω ∧
      Ω ⊆ (V₀ : Set Euclid3) ∪ ⋃ i : Fin N, (V i : Set Euclid3) := by
  let K_int : Set Euclid3 := closure Ω \ ⋃ i : Fin N, (V i : Set Euclid3)
  have hK_int_cpt : IsCompact K_int :=
    isCompact_of_isClosed_isBounded
      (isClosed_closure.sdiff (isOpen_iUnion fun i ↦ (V i).isOpen))
      (hbdd.closure.subset sdiff_subset)
  have hK_int_sub : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hxF : x ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]; exact ⟨hx.1, hxΩ⟩
    exact hx.2 (hcov_F hxF)
  have hrad : ∀ x : Euclid3, ∃ r : ℝ, 0 < r ∧ (x ∈ K_int → closedBall x r ⊆ Ω) := fun x ↦ by
    by_cases hx : x ∈ K_int
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x (hK_int_sub hx)
      exact ⟨r / 2, by positivity, fun _ ↦ (closedBall_subset_ball (by linarith)).trans hball⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨t, htK, htfin, htcov⟩ := hK_int_cpt.elim_finite_subcover_image
    (c := fun x ↦ ball x (rad x)) (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (hrad_pos x)))
  let V₀ : Opens Euclid3 :=
    ⟨⋃ x ∈ t, ball x (rad x), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball⟩
  have hV₀_cl_sub : closure (V₀ : Set Euclid3) ⊆ Ω := by
    have hcl : closure (V₀ : Set Euclid3) = ⋃ x ∈ t, closure (ball x (rad x)) :=
      htfin.closure_biUnion (fun x ↦ ball x (rad x))
    rw [hcl]
    refine iUnion₂_subset fun x hx ↦ ?_
    exact closure_ball_subset_closedBall.trans (hrad_sub x (htK hx))
  refine ⟨V₀, isCompact_of_isClosed_isBounded isClosed_closure (hbdd.subset hV₀_cl_sub),
    hV₀_cl_sub, fun x hxΩ ↦ ?_⟩
  by_cases hxV : x ∈ ⋃ i : Fin N, (V i : Set Euclid3)
  · exact Or.inr hxV
  · exact Or.inl (htcov ⟨subset_closure hxΩ, hxV⟩)

private lemma interior_wkp_two_of_weak_poisson {Ω_open V₀ : Opens Euclid3}
    (p : W1p (volume : Measure Euclid3) Ω_open 2)
    (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict (Ω_open : Set Euclid3)))
    (hp_ef : ∀ v : W1p0 (volume : Measure Euclid3) Ω_open 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 p
        (v : W1p (volume : Measure Euclid3) Ω_open 2) =
        ∫ x in (Ω_open : Set Euclid3),
          f x * W1p.value (v : W1p (volume : Measure Euclid3) Ω_open 2) x)
    (hV₀_cpt : IsCompact (closure (V₀ : Set Euclid3)))
    (hV₀_cl_sub : closure (V₀ : Set Euclid3) ⊆ (Ω_open : Set Euclid3)) :
    ∃ W₀ : Wkp (volume : Measure Euclid3) V₀ 2 2,
      (Wkp.value 2 W₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (V₀ : Set Euclid3)]
        W1p.value p := by
  obtain ⟨W₀, hW₀⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (mu := (volume : Measure Euclid3)) (Omega := Ω_open) (A := (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (lam := 1) zero_lt_one
    (fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp)
    (memLp_top_const (0 : Euclid3)) (memLp_top_const (0 : ℝ))
    (f := f) (u := p) hp_ef hV₀_cpt hV₀_cl_sub
  refine ⟨W₀, ?_⟩
  rw [(Wkp.value_succ 1 W₀).trans (Wkp.value_one _), hW₀]
  exact W1p.value_restrictL_ae (SetLike.coe_subset_coe.mp (subset_closure.trans hV₀_cl_sub)) p

/-- **Pillar 4 (Global $H^2$ Dirichlet Shift Regularity)**: on any bounded uniformly $C^{1,1}$
domain $\Omega \subset \mathbb{R}^3$, every weak solution $p \in H_0^1(\Omega)$ of
$-\Delta p = f$ with $f \in L^2(\Omega)$ belongs to $W^{2,2}(\Omega)$. -/
theorem exists_wkp_two_of_weak_poisson_dirichlet {Ω : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω)
    (p : W1p0 (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2)
    (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
    (hp : ∀ v : W1p0 (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2,
      ∫ x in Ω, ⟪W1p.gradient (p : W1p (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2) x,
        W1p.gradient (v : W1p (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2) x⟫_ℝ =
        ∫ x in Ω, f x * W1p.value (v : W1p (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2) x) :
    ∃ W : Wkp (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2 2,
      Wkp.lowerOrder 1 W = (p : W1p (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2) := by
  let Ω_open : Opens Euclid3 := ⟨Ω, hC11.isOpen⟩
  obtain ⟨_, _, _, _, hr₀, hM, hopen, _⟩ := hasCkHolderBoundary_iff.mp hC11
  have hp_ef : ∀ v : W1p0 (volume : Measure Euclid3) Ω_open 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (p : W1p (volume : Measure Euclid3) Ω_open 2)
        (v : W1p (volume : Measure Euclid3) Ω_open 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p (volume : Measure Euclid3) Ω_open 2) x := by
    intro v
    rw [energyFormH1_zero_zero_eq_setIntegral, ← hp v]
    refine setIntegral_congr_ae hopen.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
    rw [matrixBilinearForm_apply, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  obtain ⟨N, charts, hcov_F⟩ := exists_finite_c11_boundary_cover hbdd hC11
  let Vsmall : Fin N → Opens Euclid3 := fun i ↦
    ⟨(charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3),
      ((charts i).chart.shearHomeomorph (charts i).contDiff.continuous).isOpenMap _
        (shearSmallBox r₀ M).isOpen⟩
  obtain ⟨V₀, hV₀_cpt, hV₀_cl_sub, hV₀_cov⟩ :=
    exists_interior_open_of_c11 hbdd hopen Vsmall hcov_F
  obtain ⟨W₀, hW₀⟩ := interior_wkp_two_of_weak_poisson
    (p : W1p (volume : Measure Euclid3) Ω_open 2) f hp_ef hV₀_cpt hV₀_cl_sub
  have hchart_reg : ∀ i : Fin N,
      ∃ W : Wkp (volume : Measure Euclid3) (Ω_open ⊓ Vsmall i) 2 2,
        Wkp.value 2 W =ᵐ[volume.restrict ((Ω_open ⊓ Vsmall i : Opens Euclid3) : Set Euclid3)]
          W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2) :=
    fun i ↦ chart_wkp_two_of_weak_poisson_dirichlet hr₀ hM hopen (charts i) p f hp_ef
  choose W_bdry hW_bdry using hchart_reg
  let Ucov : Option (Fin N) → Opens Euclid3 := fun a ↦
    match a with
    | none => V₀
    | some i => Ω_open ⊓ Vsmall i
  have hle : ∀ a, Ucov a ≤ Ω_open := by
    rintro (_ | i)
    · exact subset_closure.trans hV₀_cl_sub
    · exact inf_le_left
  have hcov : Ω_open ≤ ⨆ a, Ucov a := by
    intro x hxΩ
    rw [Opens.mem_iSup]
    rcases hV₀_cov hxΩ with hx0 | hxV
    · exact ⟨none, hx0⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
      exact ⟨some i, ⟨hxΩ, hi⟩⟩
  let Wloc : ∀ a, Wkp (volume : Measure Euclid3) (Ucov a) 2 2 := fun a ↦
    match a with
    | none => W₀
    | some i => W_bdry i
  have hWloc_val : ∀ a, (Wkp.value 2 (Wloc a) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (Ucov a : Set Euclid3)]
      W1p.value (p : W1p (volume : Measure Euclid3) Ω_open 2) := by
    rintro (_ | i)
    · exact hW₀
    · exact hW_bdry i
  obtain ⟨W, hW_val, -, -⟩ := Wkp.exists_glue hle hcov 2 Wloc hWloc_val
  refine ⟨W, W1p.ext_value (Lp.ext ?_)⟩
  have hval_eq : Wkp.value 2 W = W1p.value (Wkp.lowerOrder 1 W) :=
    (Wkp.value_succ 1 W).trans (Wkp.value_one (Wkp.lowerOrder 1 W))
  exact hval_eq ▸ hW_val

end MeasureTheory
