/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.HeatRegularization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Heat-Kernel Energy Bounds for 3D Single-Layer Potentials

Schur-test product integrability of the 3D Laplace Green kernel on bounded Lipschitz boundaries,
the heat-kernel boundary quadratic form `PaperLib.LayerPotential.heatQuad`, and the uniform
$L^2(\mathbb{R}^3)$ Dirichlet energy upper bound for `PaperLib.LayerPotential.heatPotential`.

## Main definitions

* `PaperLib.LayerPotential.heatQuad`: boundary heat-kernel quadratic form
  $\iint_{\partial\Omega \times \partial\Omega} \psi(y_1)\,p_u(y_1 - y_2)\,\psi(y_2)\,
  d\sigma_\Omega^2$.

## Main results

* `PaperLib.LayerPotential.integrable_laplaceGreen3D_prod`: Schur-test integrability of
  $\psi_1(x)\,\Gamma_3(x - y)\,\psi_2(y)$ on $\partial\Omega \times \partial\Omega$.
* `PaperLib.LayerPotential.integral_Ioi_heatQuad_eq`: exact identity
  $\int_0^\infty Q_\Omega(\psi, u)\,du = -\langle \psi, \mathcal{S}_\Omega \psi \rangle$.
* `PaperLib.LayerPotential.integral_norm_gradient_sq_heatPotential_le`: $L^2(\mathbb{R}^3)$
  Dirichlet energy upper bound for `heatPotential` via `heatQuad`.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Ch. 2
  (DOI: 10.1090/surv/153).
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

private lemma ae_of_forall_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma ae_ne_prod_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∀ᵐ p ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
      (TauCeti.PDE.euclideanSurfaceMeasure Ω), p.1 ≠ p.2 := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  rw [ae_iff]
  have hset : {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ¬ p.1 ≠ p.2} =
      diagonal (EuclideanSpace ℝ (Fin 3)) := by
    ext p; simp [diagonal]
  rw [hset, Measure.prod_apply isClosed_diagonal.measurableSet]
  have hpre (x : EuclideanSpace ℝ (Fin 3)) :
      Prod.mk x ⁻¹' diagonal (EuclideanSpace ℝ (Fin 3)) = {x} := by
    ext y; exact eq_comm
  have hsing (x : EuclideanSpace ℝ (Fin 3)) : σ {x} = 0 := by
    have hnull : NullSingletonClass (μH[(2 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 3))) :=
      Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 3)) two_pos
    have hle : σ {x} ≤ μHE[(2 : ℕ)] {x} := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (measurableSet_singleton x)]
      exact measure_mono inter_subset_left
    have hzero : μHE[(2 : ℕ)] ({x} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
      rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, _root_.smul_apply,
        Nat.cast_ofNat, measure_singleton x, smul_zero]
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
  dsimp only [σ] at hsing ⊢
  simp_rw [hpre, hsing]
  simp

private def chartGraphMapLocal (C : MeasureTheory.BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  fun y' ↦ C.fromCoord (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y'))

private def chartRigidEquivLocal (C : MeasureTheory.BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans
      (TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)).toAffineIsometryEquiv)

private lemma chartGraphMapLocal_eq (C : MeasureTheory.BoundaryGraphChart 3)
    (y' : EuclideanSpace ℝ (Fin 2)) :
    chartGraphMapLocal C y' =
      (chartRigidEquivLocal C).symm (TauCeti.normalGraphEmbedding C.profile y') := by
  have he_symm : ∀ w, (chartRigidEquivLocal C).symm w =
      C.fromCoord ((TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)).symm w) := fun w ↦ by
    refine (chartRigidEquivLocal C).symm_apply_eq.mpr ?_
    simp only [chartRigidEquivLocal, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      MeasureTheory.BoundaryGraphChart.fromCoord_apply, vadd_eq_add, neg_add_cancel_left,
      LinearIsometryEquiv.apply_symm_apply]
  dsimp only [chartGraphMapLocal]
  rw [he_symm]
  congr 1
  symm
  rw [TauCeti.PDE.euclideanSplitEquiv_symm_apply, TauCeti.normalGraphEmbedding_fst,
    TauCeti.normalGraphEmbedding_snd]

private lemma lintegral_ball_fin_two_inv_norm_local (r₀ : ℝ) (_hr₀ : 0 < r₀) :
    ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, ENNReal.ofReal ‖y'‖⁻¹ =
      ENNReal.ofReal (2 * Real.pi * r₀) := by
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin 2)) r₀ (f := fun y' ↦ ENNReal.ofReal ‖y'‖⁻¹)
    (continuous_norm.measurable.inv.ennreal_ofReal),
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 by simp]
  have hsphere : ∀ r ∈ Ioo (0 : ℝ) r₀,
      ∫⁻ y' in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal ‖y'‖⁻¹ ∂μHE[1] =
        ENNReal.ofReal (2 * Real.pi) := fun r hr ↦ by
    have hcongr :
        ∫⁻ y' in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal ‖y'‖⁻¹ ∂μHE[1] =
          ∫⁻ _ in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal r⁻¹ ∂μHE[1] :=
      setLIntegral_congr_fun isClosed_sphere.measurableSet fun y' hy' ↦ by
        rw [mem_sphere_zero_iff_norm.mp hy']
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hs := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 2)) hr.1
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp] at hs
    norm_num at hs
    rw [hs, show (2 : ℝ≥0∞) * ENNReal.ofReal Real.pi = ENNReal.ofReal (2 * Real.pi) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le)]
    congr 1
    field_simp [hr.1.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hsphere, setLIntegral_const, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul (by positivity)]

private lemma exists_schur_bound_local {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∃ A : ℝ≥0, ∀ x ∈ frontier Ω,
      ∫⁻ y, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)|
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω ≤ A := by
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases MeasureTheory.hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  have hfin_tot : TauCeti.PDE.euclideanSurfaceMeasure Ω univ < ⊤ :=
    (isFiniteMeasure_surface hΩ).measure_univ_lt_top
  set S_tot : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal
  let B_real : ℝ := (M + 1) ^ 2 * (r₀ / 2) + (4 * Real.pi * r₀)⁻¹ * S_tot
  have hB_nn : 0 ≤ B_real := by dsimp [B_real]; positivity
  refine ⟨B_real.toNNReal, fun x hx ↦ ?_⟩
  obtain ⟨C, hcent, h0, hlip_raw, hmatch⟩ := hcharts x hx
  have hlip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
      exact hlip_raw a b
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hfar : ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ∂σ ≤
      ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
    have hpt : ∀ y ∈ (ball x r₀)ᶜ,
        ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ≤
          ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      rw [LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hy (by positivity)))
    calc ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ _ in (ball x r₀)ᶜ, ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ ∂σ :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ (ball x r₀)ᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_tot.ne]
  have hnear : ∫⁻ y in ball x r₀, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ∂σ ≤
      ENNReal.ofReal ((M + 1) ^ 2 * (r₀ / 2)) := by
    let e := chartRigidEquivLocal C
    let Φ := chartGraphMapLocal C
    have hΦ_meas : Measurable Φ := by
      dsimp only [Φ]
      rw [funext (chartGraphMapLocal_eq C)]
      exact e.symm.continuous.measurable.comp hlip.normalGraphEmbedding.continuous.measurable
    have hpatch_sub : ball x r₀ ∩ frontier Ω ⊆ Φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ := by
      intro y hy
      rw [← hcent] at hy
      have hm := hy
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hm
      refine ⟨MeasureTheory.tangentialCoord (C.toCoord y), ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        exact (MeasureTheory.mem_boundaryCylinder.mp
          (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hm.1)).1
      · dsimp [Φ, chartGraphMapLocal]
        rw [← hm.2, MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord y),
          C.fromCoord_toCoord]
    have hmeas_g : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| := by
      simp_rw [LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv]
      fun_prop
    have hdom : σ.restrict (ball x r₀) ≤
        ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
          Measure.map Φ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀)) := by
      refine Measure.le_iff.mpr fun T hT ↦ ?_
      rw [Measure.restrict_apply hT,
        TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (hT.inter isOpen_ball.measurableSet),
        _root_.smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hT,
        Measure.restrict_apply' isOpen_ball.measurableSet]
      have hsubT : T ∩ ball x r₀ ∩ frontier Ω ⊆
          e.symm '' (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀)) := by
        rintro y ⟨⟨hyT, hyb⟩, hyf⟩
        obtain ⟨y', hy'b, rfl⟩ := hpatch_sub ⟨hyb, hyf⟩
        exact ⟨TauCeti.normalGraphEmbedding C.profile y', ⟨y', ⟨hyT, hy'b⟩, rfl⟩,
          (chartGraphMapLocal_eq C y').symm⟩
      calc μHE[(2 : ℕ)] (T ∩ ball x r₀ ∩ frontier Ω)
          ≤ μHE[(2 : ℕ)] (e.symm ''
              (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀))) :=
            measure_mono hsubT
        _ = μHE[(2 : ℕ)] (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀)) :=
            e.symm.isometry.euclideanHausdorffMeasure_image _
        _ ≤ ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (Φ ⁻¹' T ∩ ball 0 r₀) := by
            simpa using hlip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le
              (Φ ⁻¹' T ∩ ball 0 r₀)
    have hzero_split : @MeasureTheory.euclideanSplitJoin 3 0 0 = 0 := by
      ext i; simp only [MeasureTheory.euclideanSplitJoin_apply, PiLp.zero_apply]
      split_ifs <;> rfl
    calc ∫⁻ y in ball x r₀, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ y, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| ∂(
            ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
              Measure.map Φ (volume.restrict (ball 0 r₀))) := lintegral_mono' hdom le_rfl
      _ = ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀,
              ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - Φ y')| := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_g hΦ_meas]
      _ ≤ ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            (ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, ENNReal.ofReal ‖y'‖⁻¹) := by
          gcongr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono (by fun_prop) fun y' _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [LayerPotential.laplaceGreen3D_eq, abs_neg, abs_inv,
            abs_of_nonneg (by positivity), mul_inv]
          gcongr 1
          by_cases hy0 : y' = 0
          · subst hy0
            simp [Φ, chartGraphMapLocal, MeasureTheory.BoundaryGraphChart.fromCoord_apply, hcent,
              h0, hzero_split]
          · refine inv_anti₀ (norm_pos_iff.mpr hy0) ?_
            have hnorm : ‖x - Φ y'‖ =
                ‖@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y')‖ := by
              rw [norm_sub_rev]
              dsimp [Φ, chartGraphMapLocal]
              rw [MeasureTheory.BoundaryGraphChart.fromCoord_apply, hcent, add_sub_cancel_left,
                C.rotation.symm.norm_map]
            rw [hnorm]
            simpa using MeasureTheory.norm_tangentialCoord_le
              (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y'))
      _ = ENNReal.ofReal ((M + 1) ^ 2 * (r₀ / 2)) := by
          rw [lintegral_ball_fin_two_inv_norm_local r₀ hr₀,
            show ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (M + 1) by
              rw [ENNReal.coe_add, ENNReal.coe_one, ← ENNReal.ofReal_coe_nnreal,
                Real.coe_toNNReal M hM.le, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add hM.le zero_le_one],
            ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [Real.pi_ne_zero]
          ring
  rw [← lintegral_add_compl _ isOpen_ball.measurableSet]
  refine (add_le_add hnear hfar).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show ((B_real.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal B_real by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal B_real hB_nn]]

/-- Schur-test product integrability of $\psi_1(x) \Gamma_3(x - y) \psi_2(y)$ on
$\partial\Omega \times \partial\Omega$ for $\psi_1, \psi_2 \in L^2(\partial\Omega)$. -/
theorem integrable_laplaceGreen3D_prod {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ₁ ψ₂ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ψ₁ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ₂ p.2))
      ((TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
        (TauCeti.PDE.euclideanSurfaceMeasure Ω)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  obtain ⟨A, hA_spec⟩ := exists_schur_bound_local hΩ
  have hmeas_sub : Measurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
        LayerPotential.laplaceGreen3D (x - y)) := by
    have heq : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
        LayerPotential.laplaceGreen3D (x - y)) =
        fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          -(4 * Real.pi * ‖p.1 - p.2‖)⁻¹ := by
      ext p; exact LayerPotential.laplaceGreen3D_eq (p.1 - p.2)
    rw [heq]; fun_prop
  have hk_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)|) :=
    hmeas_sub.norm.ennreal_ofReal
  have hψ₁_enorm : MemLp (fun x ↦ ‖ψ₁ x‖ₑ) 2 σ := by simpa using (Lp.memLp ψ₁).eNorm
  have hψ₂_enorm : MemLp (fun y ↦ ‖ψ₂ y‖ₑ) 2 σ := by simpa using (Lp.memLp ψ₂).eNorm
  have hKψ₂_mem : MemLp (fun x ↦
      ∫⁻ y, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| * ‖ψ₂ y‖ₑ ∂σ) 2 σ :=
    TauCeti.memLp_lintegral_mul hk_meas.aemeasurable hψ₂_enorm (by norm_num)
      (ae_of_forall_frontier hA_spec)
      (ae_of_forall_frontier fun y hy ↦ by
        simp_rw [LayerPotential.laplaceGreen3D_sub_comm _ y]
        exact hA_spec y hy)
  have hsm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ψ₁ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ₂ p.2)) (σ.prod σ) :=
    (Lp.aestronglyMeasurable ψ₁).comp_fst.mul
      (hmeas_sub.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ₂).comp_snd)
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm]
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      ∫⁻ y, ‖ψ₁ x * (LayerPotential.laplaceGreen3D (x - y) * ψ₂ y)‖ₑ ∂σ =
        ‖ψ₁ x‖ₑ * ∫⁻ y, ENNReal.ofReal |LayerPotential.laplaceGreen3D (x - y)| * ‖ψ₂ y‖ₑ ∂σ := by
    simp_rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (LayerPotential.laplaceGreen3D _)]
    exact lintegral_const_mul'' _ ((hk_meas.comp measurable_prodMk_left).aemeasurable.mul
      hψ₂_enorm.aestronglyMeasurable.aemeasurable)
  simp_rw [hpt]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    hψ₁_enorm.aestronglyMeasurable.aemeasurable
    hKψ₂_mem.aestronglyMeasurable.aemeasurable).trans_lt ?_
  have hlt1 := hψ₁_enorm.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hψ₁_enorm.aestronglyMeasurable] at hlt1
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt1
  have hlt2 := hKψ₂_mem.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hKψ₂_mem.aestronglyMeasurable] at hlt2
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt2
  exact ENNReal.mul_lt_top hlt1 hlt2

private def heatSlice (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, TauCeti.heatKernel s (x - y) * ψ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

/-- Heat-kernel boundary quadratic form
$\iint_{\partial\Omega \times \partial\Omega} \psi(y_1)\,p_u(y_1 - y_2)\,\psi(y_2)\,
d\sigma_\Omega^2$ for `u > 0`. -/
@[expose] def heatQuad (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (u : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    ψ p.1 * (TauCeti.heatKernel u (p.1 - p.2) * ψ p.2)
    ∂((TauCeti.PDE.euclideanSurfaceMeasure Ω).prod (TauCeti.PDE.euclideanSurfaceMeasure Ω))

/-- Nonnegativity of `heatQuad Ω ψ u` for `0 < u`. -/
theorem heatQuad_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {u : ℝ} (hu : 0 < u) :
    0 ≤ heatQuad Ω ψ u := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hu2 : 0 < u / 2 := half_pos hu
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  have hhk_eq (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      TauCeti.heatKernel u (p.1 - p.2) =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          TauCeti.heatKernel (u / 2) (x - p.1) * TauCeti.heatKernel (u / 2) (x - p.2) := by
    have hsg := congrFun (TauCeti.heatKernel_convolution_heatKernel
      (E := EuclideanSpace ℝ (Fin 3)) hu2 hu2) (p.1 - p.2)
    rw [show u / 2 + u / 2 = u by ring] at hsg
    rw [← hsg, MeasureTheory.convolution_def]
    have hsub := integral_sub_left_eq_self
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.heatKernel (u / 2) x * TauCeti.heatKernel (u / 2) (p.1 - p.2 - x)) volume p.1
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show p.1 - p.2 - (p.1 - x) = x - p.2 by abel, ← neg_sub x p.1, TauCeti.heatKernel_neg]
  have hjoint : Integrable
      (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
          EuclideanSpace ℝ (Fin 3) ↦
        ψ q.1.1 * (TauCeti.heatKernel (u / 2) (q.2 - q.1.1) *
          TauCeti.heatKernel (u / 2) (q.2 - q.1.2) * ψ q.1.2))
      ((σ.prod σ).prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
            EuclideanSpace ℝ (Fin 3) ↦
          ψ q.1.1 * (TauCeti.heatKernel (u / 2) (q.2 - q.1.1) *
            TauCeti.heatKernel (u / 2) (q.2 - q.1.2) * ψ q.1.2))
        ((σ.prod σ).prod volume) := by
      have hm1 : Measurable fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
          EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel (u / 2) (q.2 - q.1.1) *
            TauCeti.heatKernel (u / 2) (q.2 - q.1.2) := by
        have hrew : (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
            EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.heatKernel (u / 2) (q.2 - q.1.1) *
              TauCeti.heatKernel (u / 2) (q.2 - q.1.2)) =
            fun q ↦ ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.2 - q.1.1‖ ^ 2 / (4 * (u / 2)))) *
              ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖q.2 - q.1.2‖ ^ 2 / (4 * (u / 2)))) := by
          ext q; simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        rw [hrew]; fun_prop
      exact ((Lp.aestronglyMeasurable ψ).comp_fst.comp_fst).mul
        ((hm1.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable ψ).comp_snd.comp_fst))
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm]
    have hpt (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        ∫⁻ x, ‖ψ p.1 * (TauCeti.heatKernel (u / 2) (x - p.1) *
            TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2)‖ₑ =
          (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) * ENNReal.ofReal (TauCeti.heatKernel u (p.1 - p.2)) := by
      have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖ψ p.1 * (TauCeti.heatKernel (u / 2) (x - p.1) *
            TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2)‖ₑ) =
          fun x ↦ (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) *
            ENNReal.ofReal (TauCeti.heatKernel (u / 2) (x - p.1) *
              TauCeti.heatKernel (u / 2) (x - p.2)) := by
        ext x
        rw [eNorm_mul, eNorm_mul,
          Real.eNorm_eq_ofReal (mul_nonneg (TauCeti.heatKernel_pos hu2 _).le
            (TauCeti.heatKernel_pos hu2 _).le)]
        ring
      rw [hcongr, lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
      congr 1
      have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel (u / 2) (x - p.1) * TauCeti.heatKernel (u / 2) (x - p.2)) := by
        refine ((TauCeti.integrable_heatKernel hu2).comp_sub_right p.1 |>.const_mul
          ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2))).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
        · have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦
              TauCeti.heatKernel (u / 2) (x - p.1) * TauCeti.heatKernel (u / 2) (x - p.2)) =
              fun x ↦ ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖x - p.1‖ ^ 2 / (4 * (u / 2)))) *
                ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖x - p.2‖ ^ 2 / (4 * (u / 2)))) := by
            ext x; simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          rw [hrew]; exact Continuous.aestronglyMeasurable (by fun_prop)
        · have hpos1 := (TauCeti.heatKernel_pos hu2 (x - p.1)).le
          have hpos2 := (TauCeti.heatKernel_pos hu2 (x - p.2)).le
          rw [Real.norm_of_nonneg (mul_nonneg hpos1 hpos2), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ hpos1
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
            rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg (sq_nonneg _) (by positivity)))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall fun x ↦ mul_nonneg (TauCeti.heatKernel_pos hu2 _).le
          (TauCeti.heatKernel_pos hu2 _).le), hhk_eq p]
    simp_rw [hpt]
    have hbd_p : ∀ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) * ENNReal.ofReal (TauCeti.heatKernel u (p.1 - p.2)) ≤
          ENNReal.ofReal ((4 * Real.pi * u) ^ (-(3 : ℝ) / 2)) * (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) := by
      intro p
      rw [mul_comm (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ)]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg (sq_nonneg _) (by positivity)))
    refine (lintegral_mono hbd_p).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hprod_int := (hψ_int.mul_prod hψ_int).hasFiniteIntegral
    simpa [HasFiniteIntegral, eNorm_mul] using hprod_int
  have hrewrite : heatQuad Ω ψ u =
      ∫ x : EuclideanSpace ℝ (Fin 3), (heatSlice Ω ψ (u / 2) x) ^ 2 := by
    have h1 : heatQuad Ω ψ u =
        ∫ p, (∫ x, ψ p.1 * (TauCeti.heatKernel (u / 2) (x - p.1) *
            TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2)) ∂(σ.prod σ) := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [hhk_eq p, ← integral_mul_const, ← integral_const_mul]
    rw [h1, integral_integral_swap hjoint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hsep : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (TauCeti.heatKernel (u / 2) (x - p.1) * ψ p.1) *
          (TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2)) (σ.prod σ) := by
      have hf : Integrable (fun y ↦ TauCeti.heatKernel (u / 2) (x - y) * ψ y) σ := by
        refine (hψ_int.const_mul ((4 * Real.pi * (u / 2)) ^ (-(3 : ℝ) / 2))).mono' ?_
          (Eventually.of_forall fun y ↦ ?_)
        · have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
              TauCeti.heatKernel (u / 2) (x - y) := by
            simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]; fun_prop
          exact (hc.aestronglyMeasurable).mul (Lp.aestronglyMeasurable ψ)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hu2 _).le]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
            rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg (sq_nonneg _) (by positivity)))
      exact hf.mul_prod hf
    have hcongr :
        (∫ p, ψ p.1 * (TauCeti.heatKernel (u / 2) (x - p.1) *
            TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2) ∂(σ.prod σ)) =
          ∫ p, (TauCeti.heatKernel (u / 2) (x - p.1) * ψ p.1) *
            (TauCeti.heatKernel (u / 2) (x - p.2) * ψ p.2) ∂(σ.prod σ) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only; ring)
    dsimp only
    rw [hcongr, integral_prod_mul (μ := σ) (ν := σ)
      (fun y ↦ TauCeti.heatKernel (u / 2) (x - y) * ψ y)
      (fun y ↦ TauCeti.heatKernel (u / 2) (x - y) * ψ y), sq]
    rfl
  rw [hrewrite]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrable_heatKernel_surface_prod {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        ψ q.2.1 * (TauCeti.heatKernel q.1 (q.2.1 - q.2.2) * ψ q.2.2))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        ((TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
          (TauCeti.PDE.euclideanSurfaceMeasure Ω))) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let μt := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν := σ.prod σ
  have hmeas_hk : Measurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        TauCeti.heatKernel q.1 (q.2.1 - q.2.2)) := by
    have heq : (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        TauCeti.heatKernel q.1 (q.2.1 - q.2.2)) =
        fun q ↦ (4 * Real.pi * q.1) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * q.1)) := by
      ext q; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [heq]; fun_prop
  have hsm : AEStronglyMeasurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        ψ q.2.1 * (TauCeti.heatKernel q.1 (q.2.1 - q.2.2) * ψ q.2.2))
      (μt.prod ν) :=
    ((Lp.aestronglyMeasurable ψ).comp_fst.comp_snd).mul
      (hmeas_hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable ψ).comp_snd.comp_snd))
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
  have hae_eq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ∫⁻ t, ‖ψ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * ψ p.2)‖ₑ ∂μt) =ᵐ[ν]
      fun p ↦ ‖ψ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ p.2)‖ₑ := by
    filter_upwards [ae_ne_prod_surface hΩ] with p hp
    have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    have ht_congr :
        ∫⁻ t, ‖ψ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * ψ p.2)‖ₑ ∂μt =
          ∫⁻ t, (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) * ENNReal.ofReal (TauCeti.heatKernel t (p.1 - p.2)) ∂μt := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      dsimp only
      rw [eNorm_mul, eNorm_mul,
        Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos ht (p.1 - p.2)).le]
      ring
    rw [ht_congr, lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
    have hlint : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.heatKernel t (p.1 - p.2))) =
        ENNReal.ofReal (-LayerPotential.laplaceGreen3D (p.1 - p.2)) := by
      have hint_val := LayerPotential.integral_Ioi_heatKernel_fin_three hz
      have hpos : 0 < -LayerPotential.laplaceGreen3D (p.1 - p.2) :=
        neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)
      have hint : IntegrableOn (fun t ↦ TauCeti.heatKernel t (p.1 - p.2)) (Ioi (0 : ℝ)) volume :=
        Integrable.of_integral_ne_zero (hint_val ▸ hpos.ne')
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (TauCeti.heatKernel_pos ht _).le),
        hint_val]
    change (‖ψ p.1‖ₑ * ‖ψ p.2‖ₑ) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.heatKernel t (p.1 - p.2))) =
      ‖ψ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ p.2)‖ₑ
    rw [hlint, eNorm_mul, eNorm_mul,
      Real.eNorm_eq_ofReal_abs (LayerPotential.laplaceGreen3D (p.1 - p.2)),
      abs_of_neg (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)]
    ring
  rw [lintegral_congr_ae hae_eq]
  exact (integrable_laplaceGreen3D_prod hΩ ψ ψ).hasFiniteIntegral

/-- Integrability of `heatQuad Ω ψ` on `Set.Ioi 0`. -/
theorem integrableOn_heatQuad {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    IntegrableOn (heatQuad Ω ψ) (Ioi (0 : ℝ)) volume := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := isFiniteMeasure_surface hΩ
  exact (integrable_heatKernel_surface_prod hΩ ψ).integral_prod_left

/-- Exact integral identity $\int_0^\infty Q_\Omega(\psi, u)\,\mathrm{d}u =
-\langle \psi, \mathcal{S}_\Omega \psi \rangle_{L^2(\partial\Omega)}$. -/
theorem integral_Ioi_heatQuad_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ∫ u in Ioi (0 : ℝ), heatQuad Ω ψ u = -⟪ψ, LayerPotential.singleLayerOp hΩ ψ⟫_ℝ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let μt := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν := σ.prod σ
  have hH := integrable_heatKernel_surface_prod hΩ ψ
  change (∫ u, ∫ p, ψ p.1 * (TauCeti.heatKernel u (p.1 - p.2) * ψ p.2) ∂ν ∂μt) =
    -⟪ψ, LayerPotential.singleLayerOp hΩ ψ⟫_ℝ
  rw [integral_integral_swap hH]
  have hae_p :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ∫ t, ψ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * ψ p.2) ∂μt) =ᵐ[ν]
      fun p ↦ -(ψ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ p.2)) := by
    filter_upwards [ae_ne_prod_surface hΩ] with p hp
    have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    change (∫ t in Ioi (0 : ℝ), ψ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * ψ p.2)) =
      -(ψ p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ p.2))
    have hrew : (fun t : ℝ ↦ ψ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * ψ p.2)) =
        fun t ↦ (ψ p.1 * ψ p.2) * TauCeti.heatKernel t (p.1 - p.2) := by ext t; ring
    rw [hrew, integral_const_mul, LayerPotential.integral_Ioi_heatKernel_fin_three hz]
    ring
  rw [integral_congr_ae hae_p, integral_neg,
    integral_prod _ (integrable_laplaceGreen3D_prod hΩ ψ ψ)]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LayerPotential.coeFn_singleLayerOp hΩ ψ] with x hx
  rw [hx, LayerPotential.singleLayerPotential3D_def, RCLike.inner_apply, conj_trivial, mul_comm,
    ← integral_const_mul]

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs0 : s < 0
  · have hnhds : Set.Iio (0 : ℝ) ∈ nhds s := isOpen_Iio.mem_nhds hs0
    have heq : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with u hu
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [heq.deriv_eq, deriv_const', abs_zero]
    exact le_max_right _ _
  · by_cases hs1 : 1 < s
    · have hnhds : Set.Ioi (1 : ℝ) ∈ nhds s := isOpen_Ioi.mem_nhds hs1
      have heq : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hnhds] with u hu
        exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
      rw [heq.deriv_eq, deriv_const', abs_zero]
      exact le_max_right _ _
    · have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
      exact (Real.norm_eq_abs _ ▸ hM₀ s hs_mem).trans (le_max_left _ _)

/-- Uniform pointwise upper bound on the truncated heat kernel `heatTruncKernel t T z`. -/
theorem heatTruncKernel_le_const {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (z : EuclideanSpace ℝ (Fin 3)) :
    heatTruncKernel t T z ≤ (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) := by
  let M : ℝ := (4 * Real.pi * t) ^ (-(3 : ℝ) / 2)
  calc heatTruncKernel t T z
      ≤ ∫ _ in Set.Ioc t T, M := by
          refine setIntegral_mono_on (integrableOn_heatKernel_Ioc ht z)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun s hs ↦ ?_
          have hs0 : 0 < s := ht.trans hs.1
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          calc (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))
              ≤ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * 1 := by
                  gcongr
                  exact Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
            _ ≤ M := by
                  rw [mul_one]
                  exact Real.rpow_le_rpow_of_nonpos (by positivity)
                    (mul_le_mul_of_nonneg_left hs.1.le (by positivity)) (by norm_num)
    _ = (T - t) * M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htT]

private lemma heatPotential_abs_le_const {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ x : EuclideanSpace ℝ (Fin 3), |heatPotential Ω ψ t T x| ≤ C_w := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let M : ℝ := (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2)
  have hM_nn : 0 ≤ M := mul_nonneg (sub_nonneg.mpr htT) (by positivity)
  refine ⟨M * ∫ y, |ψ y| ∂σ, mul_nonneg hM_nn (integral_nonneg fun _ ↦ abs_nonneg _), fun x ↦ ?_⟩
  have hint : Integrable (fun y ↦ heatTruncKernel t T (x - y) * ψ y) σ := by
    refine (hψ_int.const_mul M).mono' (((measurable_heatTruncKernel.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_const ht htT _) (abs_nonneg _)
  have hhp (x' : EuclideanSpace ℝ (Fin 3)) :
      heatPotential Ω ψ t T x' = ∫ y, heatTruncKernel t T (x' - y) * ψ y ∂σ := rfl
  calc |heatPotential Ω ψ t T x|
      ≤ ∫ y, ‖heatTruncKernel t T (x - y) * ψ y‖ ∂σ := by
          rw [hhp x, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * |ψ y| ∂σ := by
          refine integral_mono_ae hint.norm (hψ_int.const_mul M) (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
          exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_const ht htT _) (abs_nonneg _)
    _ = M * ∫ y, |ψ y| ∂σ := integral_const_mul _ _

private lemma integral_convolution_heatPotential_mul_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T s : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hs : 0 < s) :
    ∫ y, (TauCeti.heatKernel s ⋆ heatPotential Ω ψ t T) y * ψ y
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω =
      ∫ r in Set.Ioc t T, heatQuad Ω ψ (r + s) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let M : ℝ := (T - t) * (4 * Real.pi * t) ^ (-(3 : ℝ) / 2)
  have hM_nn : 0 ≤ M := mul_nonneg (sub_nonneg.mpr htT) (by positivity)
  let μr : Measure ℝ := volume.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μr := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hconv_pt (y : EuclideanSpace ℝ (Fin 3)) :
      (TauCeti.heatKernel s ⋆ heatPotential Ω ψ t T) y =
        ∫ y', heatTruncKernel (t + s) (T + s) (y - y') * ψ y' ∂σ := by
    rw [MeasureTheory.convolution_def]
    have hsub := integral_sub_left_eq_self
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TauCeti.heatKernel s (y - x) * heatPotential Ω ψ t T x) volume y
    simp only [sub_sub_cancel] at hsub
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hsub]
    have hjoint1 : Integrable
        (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel s (y - q.1) * (heatTruncKernel t T (q.1 - q.2) * ψ q.2))
        (volume.prod σ) := by
      refine ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul M).mul_prod hψ_int
        |>.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · have hm1 : Measurable fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.heatKernel s (y - q.1) := by
          have hrew : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              TauCeti.heatKernel s (y - q.1)) =
              fun q ↦ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖y - q.1‖ ^ 2 / (4 * s)) := by
            ext q; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          rw [hrew]; fun_prop
        have hm2 : Measurable fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            heatTruncKernel t T (q.1 - q.2) :=
          measurable_heatTruncKernel.comp (continuous_fst.sub continuous_snd).measurable
        exact hm1.aestronglyMeasurable.mul
          (hm2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ).comp_snd)
      · simp only [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (TauCeti.heatKernel_pos hs _).le,
          abs_of_nonneg (heatTruncKernel_nonneg ht _)]
        calc TauCeti.heatKernel s (y - q.1) * (heatTruncKernel t T (q.1 - q.2) * |ψ q.2|)
            ≤ TauCeti.heatKernel s (y - q.1) * (M * |ψ q.2|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (heatTruncKernel_le_const ht htT _) (abs_nonneg _))
                  (TauCeti.heatKernel_pos hs _).le
          _ = M * TauCeti.heatKernel s (y - q.1) * |ψ q.2| := by ring
    have hcongr1 :
        (∫ x, TauCeti.heatKernel s (y - x) * heatPotential Ω ψ t T x) =
          ∫ x, ∫ y', TauCeti.heatKernel s (y - x) * (heatTruncKernel t T (x - y') * ψ y') ∂σ := by
      have hhp : ∀ x', heatPotential Ω ψ t T x' = ∫ y', heatTruncKernel t T (x' - y') * ψ y' ∂σ :=
        fun _ ↦ rfl
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp_rw [hhp]
      rw [← integral_const_mul]
    rw [hcongr1, integral_integral_swap hjoint1]
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    have hpull :
        (∫ x, TauCeti.heatKernel s (y - x) * (heatTruncKernel t T (x - y') * ψ y')) =
          (∫ x, TauCeti.heatKernel s (y - x) * heatTruncKernel t T (x - y')) * ψ y' := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; ring
    dsimp only
    rw [hpull]
    congr 1
    have hjoint2 : Integrable
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          TauCeti.heatKernel s (y - q.1) * TauCeti.heatKernel q.2 (q.1 - y'))
        (volume.prod μr) := by
      let M_s : ℝ := (4 * Real.pi * t) ^ (-(3 : ℝ) / 2)
      refine ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul M_s).mul_prod
        (integrable_const (1 : ℝ)) |>.mono' ?_ ?_
      · have hm : Measurable fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            TauCeti.heatKernel s (y - q.1) * TauCeti.heatKernel q.2 (q.1 - y') := by
          have hrew : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
              TauCeti.heatKernel s (y - q.1) * TauCeti.heatKernel q.2 (q.1 - y')) =
              fun q ↦ ((4 * Real.pi * s) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖y - q.1‖ ^ 2 / (4 * s))) *
                ((4 * Real.pi * q.2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖q.1 - y'‖ ^ 2 / (4 * q.2))) := by
            ext q; simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          rw [hrew]; fun_prop
        exact hm.aestronglyMeasurable
      · rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          Measure.prod_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
        refine Eventually.of_forall fun q hq ↦ ?_
        have hr0 : 0 < q.2 := ht.trans hq.2.1
        rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hs _).le
          (TauCeti.heatKernel_pos hr0 _).le)]
        have hle_ms : TauCeti.heatKernel q.2 (q.1 - y') ≤ M_s := by
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          calc (4 * Real.pi * q.2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖q.1 - y'‖ ^ 2 / (4 * q.2))
              ≤ (4 * Real.pi * q.2) ^ (-(3 : ℝ) / 2) * 1 := by
                  gcongr
                  exact Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
            _ ≤ M_s := by
                  rw [mul_one]
                  exact Real.rpow_le_rpow_of_nonpos (by positivity)
                    (mul_le_mul_of_nonneg_left hq.2.1.le (by positivity)) (by norm_num)
        calc TauCeti.heatKernel s (y - q.1) * TauCeti.heatKernel q.2 (q.1 - y')
            ≤ TauCeti.heatKernel s (y - q.1) * M_s :=
                mul_le_mul_of_nonneg_left hle_ms (TauCeti.heatKernel_pos hs _).le
          _ = M_s * TauCeti.heatKernel s (y - q.1) * (1 : ℝ) := by ring
    have hcongr2 :
        (∫ x, TauCeti.heatKernel s (y - x) * heatTruncKernel t T (x - y')) =
          ∫ x, ∫ r, TauCeti.heatKernel s (y - x) * TauCeti.heatKernel r (x - y') ∂μr := by
      have hhk : ∀ z', heatTruncKernel t T z' = ∫ r in Set.Ioc t T, TauCeti.heatKernel r z' :=
        fun _ ↦ rfl
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp_rw [hhk]
      rw [← integral_const_mul]
    rw [hcongr2, integral_integral_swap hjoint2]
    have hsg_r (r : ℝ) (hr : r ∈ Set.Ioc t T) :
        (∫ x, TauCeti.heatKernel s (y - x) * TauCeti.heatKernel r (x - y')) =
          TauCeti.heatKernel (r + s) (y - y') := by
      have hr0 : 0 < r := ht.trans hr.1
      have hsg := congrFun (TauCeti.heatKernel_convolution_heatKernel
        (E := EuclideanSpace ℝ (Fin 3)) hs hr0) (y - y')
      rw [add_comm r s, ← hsg, MeasureTheory.convolution_def]
      have hsub2 := integral_sub_left_eq_self
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          TauCeti.heatKernel s (y - x) * TauCeti.heatKernel r (x - y')) volume y
      simp only [sub_sub_cancel] at hsub2
      simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← hsub2]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [show y - y' - w = (y - w) - y' by abel]
    change (∫ r in Set.Ioc t T,
        ∫ x, TauCeti.heatKernel s (y - x) * TauCeti.heatKernel r (x - y')) =
      heatTruncKernel (t + s) (T + s) (y - y')
    have hhk_ts : heatTruncKernel (t + s) (T + s) (y - y') =
        ∫ u in Set.Ioc (t + s) (T + s), TauCeti.heatKernel u (y - y') := rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hsg_r, hhk_ts,
      ← intervalIntegral.integral_of_le htT, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.integral_comp_add_right
      (fun u ↦ TauCeti.heatKernel u (y - y')) s
  simp_rw [hconv_pt]
  have hjoint3 : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        ψ q.2.1 * (TauCeti.heatKernel (q.1 + s) (q.2.1 - q.2.2) * ψ q.2.2))
      (μr.prod (σ.prod σ)) := by
    let M_ts : ℝ := (4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2)
    refine ((integrable_const M_ts).mul_prod (hψ_int.mul_prod hψ_int)).mono' ?_ ?_
    · have hm_hk : Measurable fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
          TauCeti.heatKernel (q.1 + s) (q.2.1 - q.2.2) := by
        have hrew : (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
            TauCeti.heatKernel (q.1 + s) (q.2.1 - q.2.2)) =
            fun q ↦ (4 * Real.pi * (q.1 + s)) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (q.1 + s))) := by
          ext q; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        rw [hrew]; fun_prop
      exact ((Lp.aestronglyMeasurable ψ).comp_fst.comp_snd).mul
        (hm_hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable ψ).comp_snd.comp_snd))
    · rw [← Measure.restrict_univ (μ := σ.prod σ), Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine Eventually.of_forall fun q hq ↦ ?_
      have hrs : 0 < q.1 + s := add_pos (ht.trans hq.1.1) hs
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hrs _).le]
      have hle_ts : TauCeti.heatKernel (q.1 + s) (q.2.1 - q.2.2) ≤ M_ts := by
        rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
        calc (4 * Real.pi * (q.1 + s)) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (q.1 + s)))
            ≤ (4 * Real.pi * (q.1 + s)) ^ (-(3 : ℝ) / 2) * 1 := by
                gcongr
                exact Real.exp_le_one_iff.mpr (by rw [neg_div, Left.neg_nonpos_iff]; positivity)
          _ ≤ M_ts := by
                rw [mul_one]
                exact Real.rpow_le_rpow_of_nonpos (by positivity)
                  (mul_le_mul_of_nonneg_left (by linarith [hq.1.1]) (by positivity)) (by norm_num)
      calc |ψ q.2.1| * (TauCeti.heatKernel (q.1 + s) (q.2.1 - q.2.2) * |ψ q.2.2|)
          ≤ |ψ q.2.1| * (M_ts * |ψ q.2.2|) := by gcongr
        _ = M_ts * (|ψ q.2.1| * |ψ q.2.2|) := by ring
  have hcongr_lhs :
      (∫ y, (∫ y', heatTruncKernel (t + s) (T + s) (y - y') * ψ y' ∂σ) * ψ y ∂σ) =
        ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          ∫ r, ψ p.1 * (TauCeti.heatKernel (r + s) (p.1 - p.2) * ψ p.2) ∂μr ∂(σ.prod σ) := by
    have hprod_eq : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ψ p.1 * (heatTruncKernel (t + s) (T + s) (p.1 - p.2) * ψ p.2)) (σ.prod σ) := by
      let M_ts2 : ℝ := ((T + s) - (t + s)) * (4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2)
      refine ((hψ_int.const_mul M_ts2).mul_prod hψ_int).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · have hm : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            heatTruncKernel (t + s) (T + s) (p.1 - p.2) :=
          measurable_heatTruncKernel.comp (continuous_fst.sub continuous_snd).measurable
        exact (Lp.aestronglyMeasurable ψ).comp_fst.mul
          (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ).comp_snd)
      · simp only [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (heatTruncKernel_nonneg (add_pos ht hs) _)]
        calc |ψ p.1| * (heatTruncKernel (t + s) (T + s) (p.1 - p.2) * |ψ p.2|)
            ≤ |ψ p.1| * (M_ts2 * |ψ p.2|) := by
                gcongr; exact heatTruncKernel_le_const (add_pos ht hs) (by linarith) _
          _ = M_ts2 * |ψ p.1| * |ψ p.2| := by ring
    have h1 : (∫ y, (∫ y', heatTruncKernel (t + s) (T + s) (y - y') * ψ y' ∂σ) * ψ y ∂σ) =
        ∫ y, ∫ y', ψ y * (heatTruncKernel (t + s) (T + s) (y - y') * ψ y') ∂σ ∂σ := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_); dsimp only; ring
    rw [h1, ← integral_prod _ hprod_eq]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have h2 : heatTruncKernel (t + s) (T + s) (p.1 - p.2) =
        ∫ r in Set.Ioc t T, TauCeti.heatKernel (r + s) (p.1 - p.2) := by
      have hhk_p : heatTruncKernel (t + s) (T + s) (p.1 - p.2) =
          ∫ u in Set.Ioc (t + s) (T + s), TauCeti.heatKernel u (p.1 - p.2) := rfl
      rw [hhk_p, ← intervalIntegral.integral_of_le (by linarith : t + s ≤ T + s),
        ← intervalIntegral.integral_of_le htT]
      exact (intervalIntegral.integral_comp_add_right
        (fun u ↦ TauCeti.heatKernel u (p.1 - p.2)) s).symm
    dsimp only
    rw [h2, ← integral_mul_const, ← integral_const_mul]
  rw [hcongr_lhs, ← integral_integral_swap hjoint3]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  dsimp only [heatQuad]

private lemma integral_norm_gradient_sq_heatPotential_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∫ x, ‖gradient (heatPotential Ω ψ t T) x‖ ^ 2 =
      (∫ r in Set.Ioc t T, heatQuad Ω ψ (r + t)) -
        (∫ r in Set.Ioc t T, heatQuad Ω ψ (r + T)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let w := heatPotential Ω ψ t T
  have hw_cd : ContDiff ℝ ∞ w := contDiff_heatPotential hΩ ψ ht htT
  have hw_mem : MemLp w 2 volume := memLp_heatPotential hΩ ψ ht htT
  have hgw_mem : MemLp (gradient w) 2 volume := memLp_gradient_heatPotential hΩ ψ ht htT
  obtain ⟨C_w, hC_w_nn, hC_w⟩ := heatPotential_abs_le_const hΩ ψ ht htT
  obtain ⟨M_st, hM_st_nn, hM_st⟩ := smoothTransition_deriv_bound
  let χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
    Real.smoothTransition (2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)
  have hχ_cd (n : ℕ) : ContDiff ℝ ∞ (χ n) := by
    have harg : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) :=
      contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)
    exact Real.smoothTransition.contDiff.comp harg
  have hχ_supp (n : ℕ) : HasCompactSupport (χ n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2 * ((n : ℝ) + 1)))
      fun x hx ↦ ?_
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hR : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have h2 : 2 ≤ ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      have hsq : 2 * ((n : ℝ) + 1) ^ 2 < ‖x‖ ^ 2 := by
        have hsq_lt := pow_lt_pow_left₀ hnot (by positivity) two_ne_zero
        have hs2 : (Real.sqrt 2 * ((n : ℝ) + 1)) ^ 2 = 2 * ((n : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two]
        linarith
      exact (le_div_iff₀ (pow_pos hR 2)).mpr hsq.le
    have hx0 : χ n x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hx hx0
  have hχ_grad_bd (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      ‖gradient (χ n) x‖ ≤ M_st * (2 * Real.sqrt 2) := by
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := Nat.cast_add_one_pos n
    have hR_ge : 1 ≤ R := by dsimp [R]; linarith
    by_cases hgt : Real.sqrt 2 * R < ‖x‖
    · have hnhds : {z : EuclideanSpace ℝ (Fin 3) | Real.sqrt 2 * R < ‖z‖} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      have heq0 : χ n =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hnhds] with z hz
        have hsq : 2 * R ^ 2 < ‖z‖ ^ 2 := by
          have hsq_lt := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
          have hs2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two]
          linarith
        have h2 : 2 ≤ ‖z‖ ^ 2 / R ^ 2 := (le_div_iff₀ (pow_pos hR_pos 2)).mpr hsq.le
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [gradient, heq0.fderiv_eq]
      rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp only [map_zero, norm_zero]
      exact mul_nonneg hM_st_nn (by positivity)
    · have hxle : ‖x‖ ≤ Real.sqrt 2 * R := not_lt.mp hgt
      have harg_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 - ‖z‖ ^ 2 / R ^ 2)
          ((-(2 / R ^ 2)) • innerSL ℝ x) x := by
        have h1 := ((hasFDerivAt_id x).norm_sq.mul_const (R ^ 2)⁻¹).const_sub 2
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp [div_eq_mul_inv])).congr_fderiv ?_
        ext v; simp [smul_apply, innerSL_apply_apply]; ring
      have hst_d : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)) (2 - ‖x‖ ^ 2 / R ^ 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have hfd := hst_d.comp_hasFDerivAt x harg_fd
      change ‖gradient (Real.smoothTransition ∘
          fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 - ‖z‖ ^ 2 / R ^ 2) x‖ ≤ _
      rw [gradient, LinearIsometryEquiv.norm_map, hfd.fderiv, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
      have hin : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
        rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
        intro v; rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm x v).trans (by rw [mul_comm])
      calc |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| *
            ((2 / R ^ 2) * ‖innerSL ℝ x‖)
          ≤ M_st * ((2 / R ^ 2) * ‖x‖) := by
              gcongr
              exact hM_st _
        _ ≤ M_st * ((2 / R ^ 2) * (Real.sqrt 2 * R)) := by gcongr
        _ = M_st * (2 * Real.sqrt 2) / R := by field_simp [hR_pos.ne']
        _ ≤ M_st * (2 * Real.sqrt 2) :=
            div_le_self (mul_nonneg hM_st_nn (by positivity)) hR_ge
  let v : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ χ n x * w x
  have hv_cd (n : ℕ) : ContDiff ℝ 2 (v n) := ((hχ_cd n).mul hw_cd).of_le (by simp)
  have hv_supp (n : ℕ) : HasCompactSupport (v n) := (hχ_supp n).mul_right
  have hibp (n : ℕ) := integral_inner_gradient_heatPotential_eq hΩ ψ ht htT (hv_cd n) (hv_supp n)
  have hL_tend :
      Tendsto (fun n : ℕ ↦ ∫ x, ⟪gradient w x, gradient (v n) x⟫_ℝ)
        atTop (𝓝 (∫ x, ‖gradient w x‖ ^ 2)) := by
    have hsplit (n : ℕ) :
        (∫ x, ⟪gradient w x, gradient (v n) x⟫_ℝ) =
          (∫ x, χ n x * ‖gradient w x‖ ^ 2) +
            (∫ x, w x * ⟪gradient w x, gradient (χ n) x⟫_ℝ) := by
      have hpt (x : EuclideanSpace ℝ (Fin 3)) :
          ⟪gradient w x, gradient (v n) x⟫_ℝ =
            χ n x * ‖gradient w x‖ ^ 2 + w x * ⟪gradient w x, gradient (χ n) x⟫_ℝ := by
        have hfd : HasFDerivAt (v n) (χ n x • fderiv ℝ w x + w x • fderiv ℝ (χ n) x) x :=
          ((hχ_cd n).differentiable (by simp) x).hasFDerivAt.mul
            (hw_cd.differentiable (by simp) x).hasFDerivAt
        have hgv : gradient (v n) x = χ n x • gradient w x + w x • gradient (χ n) x := by
          simp [gradient, hfd.fderiv, map_add, map_smul]
        rw [hgv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      simp_rw [hpt]
      have h1 : Integrable (fun x ↦ χ n x * ‖gradient w x‖ ^ 2) := by
        refine hgw_mem.norm.integrable_sq.mono'
          ((hχ_cd n).continuous.aestronglyMeasurable.mul
            (hgw_mem.aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [χ]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)
      have h2 : Integrable (fun x ↦ w x * ⟪gradient w x, gradient (χ n) x⟫_ℝ) := by
        have hint_wg : Integrable (fun x ↦ |w x| * ‖gradient w x‖) :=
          hw_mem.abs.integrable_mul hgw_mem.norm
        have hgc : Continuous (gradient (χ n)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
            ((hχ_cd n).continuous_fderiv (by simp))
        refine (hint_wg.const_mul (M_st * (2 * Real.sqrt 2))).mono'
          (hw_cd.continuous.aestronglyMeasurable.mul
            (hgw_mem.aestronglyMeasurable.inner hgc.aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |w x| * |⟪gradient w x, gradient (χ n) x⟫_ℝ|
            ≤ |w x| * (‖gradient w x‖ * ‖gradient (χ n) x‖) := by
                gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ |w x| * (‖gradient w x‖ * (M_st * (2 * Real.sqrt 2))) := by
                gcongr; exact hχ_grad_bd n x
          _ = M_st * (2 * Real.sqrt 2) * (|w x| * ‖gradient w x‖) := by ring
      exact integral_add h1 h2
    simp_rw [hsplit]
    have ht1 : Tendsto (fun n : ℕ ↦ ∫ x, χ n x * ‖gradient w x‖ ^ 2)
        atTop (𝓝 (∫ x, ‖gradient w x‖ ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖gradient w x‖ ^ 2)
        (fun n ↦ (hχ_cd n).continuous.aestronglyMeasurable.mul
          (hgw_mem.aestronglyMeasurable.norm.pow 2))
        hgw_mem.norm.integrable_sq ?_ ?_
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)
      · refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        have hconst : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 (1 : ℝ)) := by
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hR : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
          have hsq : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
            (div_le_one (pow_pos (Nat.cast_add_one_pos n) 2)).mpr
              (pow_le_pow_left₀ (norm_nonneg _) hR.le 2)
          exact Real.smoothTransition.one_of_one_le (by linarith)
        simpa using hconst.mul_const (‖gradient w x‖ ^ 2)
    have ht2 : Tendsto (fun n : ℕ ↦ ∫ x, w x * ⟪gradient w x, gradient (χ n) x⟫_ℝ)
        atTop (𝓝 0) := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin 3)) ℝ (μ := volume)]
      have hint_wg : Integrable (fun x ↦ M_st * (2 * Real.sqrt 2) * (|w x| * ‖gradient w x‖)) :=
        (hw_mem.abs.integrable_mul hgw_mem.norm).const_mul _
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hint_wg ?_ ?_
      · have hgc : Continuous (gradient (χ n)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
            ((hχ_cd n).continuous_fderiv (by simp))
        exact hw_cd.continuous.aestronglyMeasurable.mul
          (hgw_mem.aestronglyMeasurable.inner hgc.aestronglyMeasurable)
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        calc |w x| * |⟪gradient w x, gradient (χ n) x⟫_ℝ|
            ≤ |w x| * (‖gradient w x‖ * ‖gradient (χ n) x‖) := by
                gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ |w x| * (‖gradient w x‖ * (M_st * (2 * Real.sqrt 2))) := by
                gcongr; exact hχ_grad_bd n x
          _ = M_st * (2 * Real.sqrt 2) * (|w x| * ‖gradient w x‖) := by ring
      · refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hR : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
        have hnhds : ball (0 : EuclideanSpace ℝ (Fin 3)) ((n : ℝ) + 1) ∈ nhds x :=
          isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR)
        have heq1 : χ n =ᶠ[nhds x] 1 := by
          filter_upwards [hnhds] with z hz
          have hsq : ‖z‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
            (div_le_one (pow_pos (Nat.cast_add_one_pos n) 2)).mpr
              (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le 2)
          exact Real.smoothTransition.one_of_one_le (by linarith)
        have hg0 : gradient (χ n) x = 0 := by simp [gradient, heq1.fderiv_eq]
        simp [hg0]
    simpa only [add_zero] using ht1.add ht2
  have hR_tend :
      Tendsto (fun n : ℕ ↦
          ∫ y, ((TauCeti.heatKernel t ⋆ v n) y - (TauCeti.heatKernel T ⋆ v n) y) * ψ y ∂σ)
        atTop (𝓝 ((∫ r in Set.Ioc t T, heatQuad Ω ψ (r + t)) -
          (∫ r in Set.Ioc t T, heatQuad Ω ψ (r + T)))) := by
    have hT_pos : 0 < T := ht.trans_le htT
    have hconv_sub_eq (s : ℝ) (hs : 0 < s) (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
        (TauCeti.heatKernel s ⋆ v n) y =
          ∫ x, TauCeti.heatKernel s (y - x) * (χ n x * w x) := by
      rw [MeasureTheory.convolution_def]
      have hsub := integral_sub_left_eq_self
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s (y - x) * v n x) volume y
      simp only [sub_sub_cancel] at hsub
      simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact hsub
    have hconv_tend (s : ℝ) (hs : 0 < s) (y : EuclideanSpace ℝ (Fin 3)) :
        Tendsto (fun n : ℕ ↦ (TauCeti.heatKernel s ⋆ v n) y)
          atTop (𝓝 ((TauCeti.heatKernel s ⋆ w) y)) := by
      simp_rw [hconv_sub_eq s hs]
      have hcongr_w : (TauCeti.heatKernel s ⋆ w) y = ∫ x, TauCeti.heatKernel s (y - x) * w x := by
        rw [MeasureTheory.convolution_def]
        have hsub := integral_sub_left_eq_self
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s (y - x) * w x) volume y
        simp only [sub_sub_cancel] at hsub
        simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        exact hsub
      rw [hcongr_w]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ C_w * TauCeti.heatKernel s (y - x)) (fun n ↦ ?_)
        ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul C_w) ?_ ?_
      · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s (y - x) := by
          simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]; fun_prop
        exact (hc.mul ((hχ_cd n).continuous.mul hw_cd.continuous)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs _).le,
          abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), mul_comm C_w]
        refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs _).le
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (hC_w x)
      · refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        have hconst : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 (1 : ℝ)) := by
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hR : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
          have hsq : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
            (div_le_one (pow_pos (Nat.cast_add_one_pos n) 2)).mpr
              (pow_le_pow_left₀ (norm_nonneg _) hR.le 2)
          exact Real.smoothTransition.one_of_one_le (by linarith)
        simpa using (hconst.mul_const (w x)).const_mul (TauCeti.heatKernel s (y - x))
    have hconv_bd (s : ℝ) (hs : 0 < s) (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
        |(TauCeti.heatKernel s ⋆ v n) y| ≤ C_w := by
      rw [hconv_sub_eq s hs n y]
      have hint_x : Integrable (fun x ↦ TauCeti.heatKernel s (y - x) * (χ n x * w x)) := by
        refine ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul C_w).mono'
          ?_ (Eventually.of_forall fun x ↦ ?_)
        · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s (y - x) := by
            simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]; fun_prop
          exact (hc.mul ((hχ_cd n).continuous.mul hw_cd.continuous)).aestronglyMeasurable
        · dsimp only [χ, w]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs _).le,
            abs_of_nonneg (Real.smoothTransition.nonneg _), mul_comm C_w]
          refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs _).le
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
            (hC_w x)
      calc |∫ x, TauCeti.heatKernel s (y - x) * (χ n x * w x)|
          ≤ ∫ x, ‖TauCeti.heatKernel s (y - x) * (χ n x * w x)‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x, C_w * TauCeti.heatKernel s (y - x) := by
              refine integral_mono hint_x.norm
                ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul C_w) fun x ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs _).le,
                abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), mul_comm C_w]
              refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs _).le
              exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
                (hC_w x)
        _ = C_w := by
              rw [integral_const_mul, integral_sub_left_eq_self (TauCeti.heatKernel s) volume y,
                TauCeti.integral_heatKernel hs, mul_one]
    have hlim_y :
        Tendsto (fun n : ℕ ↦
            ∫ y, ((TauCeti.heatKernel t ⋆ v n) y - (TauCeti.heatKernel T ⋆ v n) y) * ψ y ∂σ)
          atTop (𝓝 (∫ y,
            ((TauCeti.heatKernel t ⋆ w) y - (TauCeti.heatKernel T ⋆ w) y) * ψ y ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ (2 * C_w) * |ψ y|)
        (fun n ↦ ?_) (hψ_int.const_mul (2 * C_w)) ?_ ?_
      · have hcont_n : Continuous fun y ↦
            (TauCeti.heatKernel t ⋆ v n) y - (TauCeti.heatKernel T ⋆ v n) y := by
          have hc1 : Continuous (TauCeti.heatKernel t ⋆ v n) :=
            (TauCeti.contDiff_heatKernel_convolution (M := C_w) ht (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
                (hC_w x))).continuous
          have hc2 : Continuous (TauCeti.heatKernel T ⋆ v n) :=
            (TauCeti.contDiff_heatKernel_convolution (M := C_w) hT_pos
              (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
                (hC_w x))).continuous
          exact hc1.sub hc2
        exact hcont_n.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
      · intro n
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |(TauCeti.heatKernel t ⋆ v n) y - (TauCeti.heatKernel T ⋆ v n) y|
            ≤ |(TauCeti.heatKernel t ⋆ v n) y| + |(TauCeti.heatKernel T ⋆ v n) y| := abs_sub _ _
          _ ≤ C_w + C_w := add_le_add (hconv_bd t ht n y) (hconv_bd T hT_pos n y)
          _ = 2 * C_w := by ring
      · exact Eventually.of_forall fun y ↦
          ((hconv_tend t ht y).sub (hconv_tend T hT_pos y)).mul_const (ψ y)
    have hsplit_rhs :
        (∫ y, ((TauCeti.heatKernel t ⋆ w) y - (TauCeti.heatKernel T ⋆ w) y) * ψ y ∂σ) =
          (∫ r in Set.Ioc t T, heatQuad Ω ψ (r + t)) -
            (∫ r in Set.Ioc t T, heatQuad Ω ψ (r + T)) := by
      have hint_s (s : ℝ) (hs : 0 < s) :
          Integrable (fun y ↦ (TauCeti.heatKernel s ⋆ w) y * ψ y) σ := by
        refine (hψ_int.const_mul C_w).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
        · have hcs : Continuous (TauCeti.heatKernel s ⋆ w) :=
            (TauCeti.contDiff_heatKernel_convolution (M := C_w) hs
              (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC_w x)).continuous
          exact hcs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
        · rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [MeasureTheory.convolution_def]
          have hsub := integral_sub_left_eq_self
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s (y - x) * w x) volume y
          simp only [sub_sub_cancel] at hsub
          simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [hsub]
          calc |∫ x, TauCeti.heatKernel s (y - x) * w x|
              ≤ ∫ x, ‖TauCeti.heatKernel s (y - x) * w x‖ := by
                  rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
            _ ≤ ∫ x, C_w * TauCeti.heatKernel s (y - x) := by
                  refine integral_mono (((TauCeti.integrable_heatKernel hs).comp_sub_left y
                    |>.const_mul C_w).mono' ?_ (Eventually.of_forall fun x ↦ ?_)).norm
                    ((TauCeti.integrable_heatKernel hs).comp_sub_left y |>.const_mul C_w)
                    fun x ↦ ?_
                  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
                        TauCeti.heatKernel s (y - x) := by
                      simp_rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
                      fun_prop
                    exact (hc.mul hw_cd.continuous).aestronglyMeasurable
                  · simp only [Real.norm_eq_abs, abs_mul,
                      abs_of_nonneg (TauCeti.heatKernel_pos hs _).le, mul_comm C_w]
                    exact mul_le_mul_of_nonneg_left (hC_w x) (TauCeti.heatKernel_pos hs _).le
                  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs _).le,
                      mul_comm C_w]
                    exact mul_le_mul_of_nonneg_left (hC_w x) (TauCeti.heatKernel_pos hs _).le
            _ = C_w := by
                  rw [integral_const_mul, integral_sub_left_eq_self (TauCeti.heatKernel s) volume y,
                    TauCeti.integral_heatKernel hs, mul_one]
      have hcongr_sub :
          (fun y ↦ ((TauCeti.heatKernel t ⋆ w) y - (TauCeti.heatKernel T ⋆ w) y) * ψ y) =
            fun y ↦ (TauCeti.heatKernel t ⋆ w) y * ψ y - (TauCeti.heatKernel T ⋆ w) y * ψ y := by
        ext y; ring
      rw [hcongr_sub, integral_sub (hint_s t ht) (hint_s T hT_pos),
        integral_convolution_heatPotential_mul_eq hΩ ψ ht htT ht,
        integral_convolution_heatPotential_mul_eq hΩ ψ ht htT hT_pos]
    exact hsplit_rhs ▸ hlim_y
  exact tendsto_nhds_unique (by simpa only [hibp, w] using hL_tend) hR_tend

/-- Upper bound on the $L^2(\mathbb{R}^3)$ Dirichlet energy of `heatPotential Ω ψ t T` by a
truncated `heatQuad` integral over `Set.Ioc (2 * t) (T + t)`. -/
theorem integral_norm_gradient_sq_heatPotential_le_Ioc
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∫ x, ‖gradient (heatPotential Ω ψ t T) x‖ ^ 2 ≤
      ∫ u in Set.Ioc (2 * t) (T + t), heatQuad Ω ψ u := by
  have hT_pos : 0 < T := ht.trans_le htT
  have heq := integral_norm_gradient_sq_heatPotential_eq hΩ ψ ht htT
  have hnn : 0 ≤ ∫ r in Set.Ioc t T, heatQuad Ω ψ (r + T) := by
    refine setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_
    exact heatQuad_nonneg hΩ ψ (add_pos (ht.trans hr.1) hT_pos)
  have hshift :
      ∫ r in Set.Ioc t T, heatQuad Ω ψ (r + t) =
        ∫ u in Set.Ioc (2 * t) (T + t), heatQuad Ω ψ u := by
    rw [← intervalIntegral.integral_of_le htT,
      ← intervalIntegral.integral_of_le (by linarith : 2 * t ≤ T + t),
      show 2 * t = t + t by ring]
    exact intervalIntegral.integral_comp_add_right (fun u ↦ heatQuad Ω ψ u) t
  linarith

/-- Uniform upper bound on the $L^2(\mathbb{R}^3)$ Dirichlet energy of `heatPotential Ω ψ t T` by
$-\langle \psi, \mathcal{S}_\Omega \psi \rangle_{L^2(\partial\Omega)}$. -/
theorem integral_norm_gradient_sq_heatPotential_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ∫ x, ‖gradient (heatPotential Ω ψ t T) x‖ ^ 2 ≤
      -⟪ψ, LayerPotential.singleLayerOp hΩ ψ⟫_ℝ := by
  refine (integral_norm_gradient_sq_heatPotential_le_Ioc hΩ ψ ht htT).trans ?_
  rw [← integral_Ioi_heatQuad_eq hΩ ψ, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioi]
  refine integral_mono
    (((integrableOn_heatQuad hΩ ψ).mono_set (fun u (hu : u ∈ Set.Ioc (2 * t) (T + t)) ↦
      (by positivity : 0 < 2 * t).trans hu.1)).integrable_indicator measurableSet_Ioc)
    ((integrableOn_heatQuad hΩ ψ).integrable_indicator measurableSet_Ioi) fun u ↦ ?_
  by_cases hu : u ∈ Set.Ioc (2 * t) (T + t)
  · rw [indicator_of_mem hu, indicator_of_mem ((by positivity : 0 < 2 * t).trans hu.1)]
  · rw [indicator_of_notMem hu]
    by_cases hu0 : u ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem hu0]; exact heatQuad_nonneg hΩ ψ hu0
    · rw [indicator_of_notMem hu0]

end PaperLib.LayerPotential

end
