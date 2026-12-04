module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Heat-Kernel Subordination and Dirichlet Energy Duality for Single-Layer Potentials

Heat-kernel subordination of the three-dimensional Laplace Green kernel, unconditional negative
semidefiniteness of `LayerPotential.singleLayerOp` on $L^2(\partial\Omega)$ for every bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^3$, and the variational Dirichlet energy duality
bound pairing boundary densities against smooth compactly supported test functions.

## Main declarations

* `LayerPotential.integral_Ioi_heatKernel_fin_three`
* `LayerPotential.singleLayerOp_inner_nonpos`
* `LayerPotential.sq_integral_mul_le_neg_inner_singleLayerOp_mul_grad`
-/

@[expose] public section

noncomputable section

namespace LayerPotential

open Filter FourierTransform LineDeriv MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
open scoped LineDeriv NNReal SchwartzMap Topology

private lemma ae_of_forall_frontier_local {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

private lemma euclideanSurfaceMeasure_singleton_eq_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω {x} = 0 := by
  have hnull : NullSingletonClass (μH[(2 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 3)) two_pos
  have hle : TauCeti.PDE.euclideanSurfaceMeasure Ω {x} ≤ μHE[(2 : ℕ)] {x} := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (measurableSet_singleton x)]
    exact measure_mono inter_subset_left
  have hzero : μHE[(2 : ℕ)] ({x} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, _root_.smul_apply,
      Nat.cast_ofNat, measure_singleton x, smul_zero]
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)

private lemma ae_ne_prod_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∀ᵐ p ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
      (TauCeti.PDE.euclideanSurfaceMeasure Ω), p.1 ≠ p.2 := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  rw [ae_iff]
  have hset : {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ¬ p.1 ≠ p.2} =
      diagonal (EuclideanSpace ℝ (Fin 3)) := by
    ext p
    simp [diagonal]
  rw [hset, Measure.prod_apply isClosed_diagonal.measurableSet]
  have hpre (x : EuclideanSpace ℝ (Fin 3)) :
      Prod.mk x ⁻¹' diagonal (EuclideanSpace ℝ (Fin 3)) = {x} := by
    ext y
    simp [diagonal, eq_comm]
  simp_rw [hpre, euclideanSurfaceMeasure_singleton_eq_zero Ω, lintegral_zero]

/-- **Heat-kernel subordination of the three-dimensional Laplace Green kernel**: for every nonzero
displacement $z \in \mathbb{R}^3$, integrating `TauCeti.heatKernel t z` over $t \in (0, \infty)$
yields $(4\pi \|z\|)^{-1} = -\mathrm{laplaceGreen3D}(z)$. -/
theorem integral_Ioi_heatKernel_fin_three {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∫ t in Ioi (0 : ℝ), TauCeti.heatKernel t z = -laplaceGreen3D z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [← integral_comp_rpow_Ioi (fun t ↦ TauCeti.heatKernel t z) (p := (-2 : ℝ)) (by norm_num)]
  have hcongr :
      ∫ x in Ioi (0 : ℝ),
          (|(-2 : ℝ)| * x ^ ((-2 : ℝ) - 1)) • TauCeti.heatKernel (x ^ (-2 : ℝ)) z =
        ∫ x in Ioi (0 : ℝ),
          (2 * (4 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(‖z‖ ^ 2 / 4) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    rw [smul_eq_mul, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have habs : |(-2 : ℝ)| = 2 := by norm_num
    have hexp_pow : (-2 : ℝ) - 1 = -3 := by norm_num
    have hx2_nonneg : 0 ≤ x ^ (-2 : ℝ) := rpow_nonneg hx_pos.le _
    have hmul_pow :
        (4 * Real.pi * x ^ (-2 : ℝ)) ^ (-(3 : ℝ) / 2) =
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) * x ^ (3 : ℝ) := by
      rw [mul_rpow (by positivity) hx2_nonneg, ← rpow_mul hx_pos.le]
      congr 2
      norm_num
    have hcancel : x ^ (-3 : ℝ) * x ^ (3 : ℝ) = 1 := by
      rw [← rpow_add hx_pos]
      norm_num
    have harg : -‖z‖ ^ 2 / (4 * x ^ (-2 : ℝ)) = -(‖z‖ ^ 2 / 4) * x ^ 2 := by
      rw [rpow_neg hx_pos.le, rpow_two]
      field_simp [hx_pos.ne']
    rw [habs, hexp_pow, hmul_pow, harg]
    calc (2 * x ^ (-3 : ℝ)) * ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * x ^ (3 : ℝ) *
          Real.exp (-(‖z‖ ^ 2 / 4) * x ^ 2))
        = 2 * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (x ^ (-3 : ℝ) * x ^ (3 : ℝ)) *
            Real.exp (-(‖z‖ ^ 2 / 4) * x ^ 2) := by ring
      _ = 2 * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2 / 4) * x ^ 2) := by
          rw [hcancel, mul_one]
  rw [hcongr, integral_const_mul, integral_gaussian_Ioi (‖z‖ ^ 2 / 4), laplaceGreen3D_eq, neg_neg]
  have hsqrt_eq : Real.sqrt (Real.pi / (‖z‖ ^ 2 / 4)) = 2 * Real.sqrt Real.pi / ‖z‖ := by
    have hsq_in : Real.pi / (‖z‖ ^ 2 / 4) = (2 * Real.sqrt Real.pi / ‖z‖) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hpi.le]
      field_simp [hr.ne']
      ring
    rw [hsq_in, Real.sqrt_sq (by positivity)]
  have hpow4pi : (4 * Real.pi) ^ (-(3 : ℝ) / 2) = (8 * Real.pi * Real.sqrt Real.pi)⁻¹ := by
    have h4pi : 4 * Real.pi = (2 * Real.sqrt Real.pi) ^ (2 : ℝ) := by
      rw [rpow_two, mul_pow, Real.sq_sqrt hpi.le]
      ring
    rw [h4pi, ← rpow_mul (by positivity)]
    have hexp3 : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
    rw [hexp3, rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    congr 1
    calc (2 * Real.sqrt Real.pi) ^ 3
        = 8 * (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi := by ring
      _ = 8 * Real.pi * Real.sqrt Real.pi := by rw [Real.sq_sqrt hpi.le]
  rw [hsqrt_eq, hpow4pi]
  field_simp [hr.ne', hpi.ne', hspi.ne']
  ring

private lemma lintegral_Ioi_heatKernel_fin_three {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.heatKernel t z) =
      ENNReal.ofReal (-laplaceGreen3D z) := by
  have hint_val := integral_Ioi_heatKernel_fin_three hz
  have hpos : 0 < -laplaceGreen3D z := neg_pos.mpr (laplaceGreen3D_neg_of_ne_zero hz)
  have hint : IntegrableOn (fun t ↦ TauCeti.heatKernel t z) (Ioi (0 : ℝ)) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hint_val]
    exact hpos.ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (TauCeti.heatKernel_pos ht z).le),
    hint_val]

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
      ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)|
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω ≤ A := by
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases MeasureTheory.hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  have hfin_tot : TauCeti.PDE.euclideanSurfaceMeasure Ω univ < ⊤ :=
    (isFiniteMeasure_surface hΩ).measure_univ_lt_top
  set S_tot : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal
  let B_real : ℝ := (M + 1) ^ 2 * (r₀ / 2) + (4 * Real.pi * r₀)⁻¹ * S_tot
  have hB_nn : 0 ≤ B_real := by
    dsimp [B_real]
    positivity
  refine ⟨B_real.toNNReal, fun x hx ↦ ?_⟩
  obtain ⟨C, hcent, h0, hlip_raw, hmatch⟩ := hcharts x hx
  have hlip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
      exact hlip_raw a b
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hfar : ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ ≤
      ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
    have hpt : ∀ y ∈ (ball x r₀)ᶜ,
        ENNReal.ofReal |laplaceGreen3D (x - y)| ≤ ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      rw [laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hy (by positivity)))
    calc ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ _ in (ball x r₀)ᶜ, ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ ∂σ :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ (ball x r₀)ᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_tot.ne]
  have hnear : ∫⁻ y in ball x r₀, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ ≤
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
        ENNReal.ofReal |laplaceGreen3D (x - y)| := by
      simp_rw [laplaceGreen3D_eq, abs_neg, abs_inv]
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
      ext i
      simp only [MeasureTheory.euclideanSplitJoin_apply, PiLp.zero_apply]
      split_ifs
      · rfl
      · rfl
    calc ∫⁻ y in ball x r₀, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂(((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
            Measure.map Φ (volume.restrict (ball 0 r₀))) := lintegral_mono' hdom le_rfl
      _ = ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀,
              ENNReal.ofReal |laplaceGreen3D (x - Φ y')| := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_g hΦ_meas]
      _ ≤ ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            (ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, ENNReal.ofReal ‖y'‖⁻¹) := by
          gcongr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono (by fun_prop) fun y' _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity), mul_inv]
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

private lemma integrable_laplaceGreen_prod {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2))
      ((TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
        (TauCeti.PDE.euclideanSurfaceMeasure Ω)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  obtain ⟨A, hA_spec⟩ := exists_schur_bound_local hΩ
  have hmeas_sub : Measurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ laplaceGreen3D (x - y)) := by
    have heq : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ laplaceGreen3D (x - y)) =
        fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          -(4 * Real.pi * ‖p.1 - p.2‖)⁻¹ := by
      ext p
      exact laplaceGreen3D_eq (p.1 - p.2)
    rw [heq]
    fun_prop
  have hk_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal |laplaceGreen3D (x - y)|) :=
    hmeas_sub.norm.ennreal_ofReal
  have hφ_enorm : MemLp (fun y ↦ ‖φ y‖ₑ) 2 σ := by
    simpa using (Lp.memLp φ).eNorm
  have hKφ_mem : MemLp (fun x ↦ ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| * ‖φ y‖ₑ ∂σ) 2 σ :=
    TauCeti.memLp_lintegral_mul hk_meas.aemeasurable hφ_enorm (by norm_num)
      (ae_of_forall_frontier_local hA_spec)
      (ae_of_forall_frontier_local fun y hy ↦ by
        simp_rw [laplaceGreen3D_sub_comm _ y]
        exact hA_spec y hy)
  have hsm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)) (σ.prod σ) :=
    (Lp.aestronglyMeasurable φ).comp_fst.mul
      (hmeas_sub.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ).comp_snd)
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm]
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      ∫⁻ y, ‖φ x * (laplaceGreen3D (x - y) * φ y)‖ₑ ∂σ =
        ‖φ x‖ₑ * ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| * ‖φ y‖ₑ ∂σ := by
    simp_rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (laplaceGreen3D _)]
    exact lintegral_const_mul'' _ ((hk_meas.comp measurable_prodMk_left).aemeasurable.mul
      hφ_enorm.aestronglyMeasurable.aemeasurable)
  simp_rw [hpt]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    hφ_enorm.aestronglyMeasurable.aemeasurable
    hKφ_mem.aestronglyMeasurable.aemeasurable).trans_lt ?_
  have hlt1 := hφ_enorm.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hφ_enorm.aestronglyMeasurable] at hlt1
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt1
  have hlt2 := hKφ_mem.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hKφ_mem.aestronglyMeasurable] at hlt2
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt2
  exact ENNReal.mul_lt_top hlt1 hlt2

private def boundaryFourier (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x, (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ) ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

private lemma continuous_boundaryFourier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Continuous (boundaryFourier Ω φ) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hφ_int : Integrable (fun x ↦ (φ x : ℝ)) σ := (Lp.memLp φ).integrable one_le_two
  refine continuous_of_dominated ?_ ?_ hφ_int.norm ?_
  · intro ξ
    have hch : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by
      fun_prop
    exact hch.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable φ))
  · intro _
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
  · refine Eventually.of_forall fun _ ↦ ?_
    fun_prop

private lemma norm_boundaryFourier_le {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖boundaryFourier Ω φ ξ‖ ≤ ∫ x, ‖φ x‖ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  dsimp [boundaryFourier]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma heatKernel_eq_fourier_integral {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.heatKernel t z : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
        (Real.fourierChar ⟪ξ, z⟫_ℝ : ℂ) *
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ (TauCeti.heatKernel t w : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (TauCeti.contDiff_heatKernel (k := ⊤) t).continuous
  have hf_int : Integrable f := (TauCeti.integrable_heatKernel ht).ofReal
  have hFf_eq : 𝓕 f = fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) :=
    funext (TauCeti.fourier_heatKernel ht)
  let s : ℝ := (16 * Real.pi ^ 2 * t)⁻¹
  have hs : 0 < s := by positivity
  have hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
    have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) =
        fun ξ ↦ (4 * Real.pi * s) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel s ξ := by
      ext ξ
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ← mul_assoc, ← rpow_add (by positivity)]
      have h0 : (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 := by ring
      rw [h0, rpow_zero, one_mul]
      congr 1
      dsimp [s]
      field_simp [Real.pi_ne_zero, ht.ne']
      ring
    rw [hrew]
    exact (TauCeti.integrable_heatKernel hs).const_mul _
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]
    exact hg_int.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) z
  rw [Real.fourierInv_eq, hFf_eq] at hinv
  simpa [f, Circle.smul_def] using hinv.symm

private lemma heatKernel_surface_quad_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) {t : ℝ} (ht : 0 < t) :
    (∫ p, φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2)
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω).prod
          (TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
        ‖boundaryFourier Ω φ ξ‖ ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hφ_int : Integrable (fun x ↦ (φ x : ℝ)) σ := (Lp.memLp φ).integrable one_le_two
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun ξ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))
  let s : ℝ := (16 * Real.pi ^ 2 * t)⁻¹
  have hs : 0 < s := by positivity
  have hg_int : Integrable g := by
    have hrew : g = fun ξ ↦ (4 * Real.pi * s) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel s ξ := by
      ext ξ
      dsimp [g]
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        ← mul_assoc, ← rpow_add (by positivity)]
      have h0 : (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 := by ring
      rw [h0, rpow_zero, one_mul]
      congr 1
      dsimp [s]
      field_simp [Real.pi_ne_zero, ht.ne']
      ring
    rw [hrew]
    exact (TauCeti.integrable_heatKernel hs).const_mul _
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have hlhs_pt (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ((φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2) : ℝ) : ℂ) =
        ∫ ξ : EuclideanSpace ℝ (Fin 3),
          (φ p.1 : ℂ) * (φ p.2 : ℂ) * (Real.fourierChar ⟪ξ, p.1 - p.2⟫_ℝ : ℂ) * (g ξ : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, heatKernel_eq_fourier_integral ht (p.1 - p.2),
      ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [g]
    ring
  simp_rw [hlhs_pt]
  have hprod_int : Integrable
      (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
        (φ q.1.1 : ℂ) * (φ q.1.2 : ℂ) * (Real.fourierChar ⟪q.2, q.1.1 - q.1.2⟫_ℝ : ℂ) *
          (g q.2 : ℂ))
      ((σ.prod σ).prod volume) := by
    have hdom : Integrable
        (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
          (‖φ q.1.1‖ * ‖φ q.1.2‖) * ‖g q.2‖)
        ((σ.prod σ).prod volume) :=
      (hφ_int.norm.mul_prod hφ_int.norm).mul_prod hg_int.norm
    refine hdom.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
    · have hm1 : AEStronglyMeasurable
          (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
              EuclideanSpace ℝ (Fin 3) ↦ (φ q.1.1 : ℂ))
          ((σ.prod σ).prod volume) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable φ).comp_fst.comp_fst)
      have hm2 : AEStronglyMeasurable
          (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
              EuclideanSpace ℝ (Fin 3) ↦ (φ q.1.2 : ℂ))
          ((σ.prod σ).prod volume) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable φ).comp_snd.comp_fst)
      have hm3 : Continuous
          (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
              EuclideanSpace ℝ (Fin 3) ↦
            (Real.fourierChar ⟪q.2, q.1.1 - q.1.2⟫_ℝ : ℂ)) := by
        fun_prop
      have hm4 : Continuous
          (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
              EuclideanSpace ℝ (Fin 3) ↦ (g q.2 : ℂ)) := by
        dsimp [g]
        fun_prop
      exact ((hm1.mul hm2).mul hm3.aestronglyMeasurable).mul hm4.aestronglyMeasurable
    · simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      exact le_rfl
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hchar (x y : EuclideanSpace ℝ (Fin 3)) :
      (φ x : ℂ) * (φ y : ℂ) * (Real.fourierChar ⟪ξ, x - y⟫_ℝ : ℂ) =
        conj ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ)) *
          ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (φ y : ℂ)) := by
    have hin : ⟪ξ, x - y⟫_ℝ = -(-⟪x, ξ⟫_ℝ) + (-⟪y, ξ⟫_ℝ) := by
      rw [real_inner_comm, inner_sub_left]
      ring
    rw [hin, AddChar.map_add_eq_mul, Circle.coe_mul, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hchar]
  rw [integral_mul_const, Complex.ofReal_mul]
  congr 1
  have hprod_xy : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        conj ((Real.fourierChar (-⟪p.1, ξ⟫_ℝ) : ℂ) * (φ p.1 : ℂ)) *
          ((Real.fourierChar (-⟪p.2, ξ⟫_ℝ) : ℂ) * (φ p.2 : ℂ)))
      (σ.prod σ) := by
    have hf1 : Integrable
        (fun x ↦ conj ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ))) σ := by
      refine hφ_int.norm.mono' ?_ (Eventually.of_forall fun _ ↦ ?_)
      · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
            (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by fun_prop
        exact RCLike.continuous_conj.comp_aestronglyMeasurable
          (hc.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ)))
      · simp
    have hf2 : Integrable
        (fun y ↦ (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (φ y : ℂ)) σ := by
      refine hφ_int.norm.mono' ?_ (Eventually.of_forall fun _ ↦ ?_)
      · have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
            (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) := by fun_prop
        exact hc.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ))
      · simp
    exact hf1.mul_prod hf2
  rw [integral_prod _ hprod_xy]
  have hpull (x : EuclideanSpace ℝ (Fin 3)) :
      (∫ y, conj ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ)) *
          ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (φ y : ℂ)) ∂σ) =
        conj ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ)) * boundaryFourier Ω φ ξ :=
    integral_const_mul _ _
  rw [integral_congr_ae (Eventually.of_forall hpull), integral_mul_const, integral_conj]
  change conj (boundaryFourier Ω φ ξ) * boundaryFourier Ω φ ξ =
    ((‖boundaryFourier Ω φ ξ‖ ^ 2 : ℝ) : ℂ)
  rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ 2).symm

private lemma integrable_heatKernel_surface_prod {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        φ q.2.1 * (TauCeti.heatKernel q.1 (q.2.1 - q.2.2) * φ q.2.2))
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
      ext q
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [heq]
    fun_prop
  have hsm : AEStronglyMeasurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        φ q.2.1 * (TauCeti.heatKernel q.1 (q.2.1 - q.2.2) * φ q.2.2))
      (μt.prod ν) :=
    ((Lp.aestronglyMeasurable φ).comp_fst.comp_snd).mul
      (hmeas_hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable φ).comp_snd.comp_snd))
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
  have hae_eq :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ∫⁻ t, ‖φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2)‖ₑ ∂μt) =ᵐ[ν]
      fun p ↦ ‖φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)‖ₑ := by
    filter_upwards [ae_ne_prod_surface hΩ] with p hp
    have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    have ht_congr :
        ∫⁻ t, ‖φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2)‖ₑ ∂μt =
          ∫⁻ t, (‖φ p.1‖ₑ * ‖φ p.2‖ₑ) * ENNReal.ofReal (TauCeti.heatKernel t (p.1 - p.2)) ∂μt := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      dsimp only
      rw [eNorm_mul, eNorm_mul,
        Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos ht (p.1 - p.2)).le]
      ring
    rw [ht_congr, lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
    change (‖φ p.1‖ₑ * ‖φ p.2‖ₑ) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.heatKernel t (p.1 - p.2))) =
      ‖φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)‖ₑ
    rw [lintegral_Ioi_heatKernel_fin_three hz, eNorm_mul, eNorm_mul,
      Real.eNorm_eq_ofReal_abs (laplaceGreen3D (p.1 - p.2)),
      abs_of_neg (laplaceGreen3D_neg_of_ne_zero hz)]
    ring
  rw [lintegral_congr_ae hae_eq]
  exact (integrable_laplaceGreen_prod hΩ φ).hasFiniteIntegral

private lemma neg_inner_singleLayerOp_eq_integral_Ioi {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    -⟪φ, singleLayerOp hΩ φ⟫_ℝ =
      ∫ t in Ioi (0 : ℝ),
        ∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖boundaryFourier Ω φ ξ‖ ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let μt := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν := σ.prod σ
  have hH : Integrable
      (Function.uncurry fun (t : ℝ)
        (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
          φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2))
      (μt.prod ν) :=
    integrable_heatKernel_surface_prod hΩ φ
  have hswap := integral_integral_swap hH
  have hrhs_swap :
      (∫ p, (∫ t, φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2) ∂μt) ∂ν) =
        -⟪φ, singleLayerOp hΩ φ⟫_ℝ := by
    have hae_p :
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ∫ t, φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2) ∂μt) =ᵐ[ν]
        fun p ↦ -(φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)) := by
      filter_upwards [ae_ne_prod_surface hΩ] with p hp
      have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
      change (∫ t in Ioi (0 : ℝ), φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2)) =
        -(φ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2))
      have hrew : (fun t : ℝ ↦ φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2)) =
          fun t ↦ (φ p.1 * φ p.2) * TauCeti.heatKernel t (p.1 - p.2) := by
        ext t
        ring
      rw [hrew, integral_const_mul, integral_Ioi_heatKernel_fin_three hz]
      ring
    rw [integral_congr_ae hae_p, integral_neg, integral_prod _ (integrable_laplaceGreen_prod hΩ φ)]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_singleLayerOp hΩ φ] with x hx
    rw [hx, singleLayerPotential3D_def, RCLike.inner_apply, conj_trivial, mul_comm,
      ← integral_const_mul]
  have hlhs_swap :
      (∫ t, (∫ p, φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2) ∂ν) ∂μt) =
        ∫ t in Ioi (0 : ℝ),
          ∫ ξ : EuclideanSpace ℝ (Fin 3),
            ‖boundaryFourier Ω φ ξ‖ ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact heatKernel_surface_quad_eq hΩ φ ht
  exact hrhs_swap.symm.trans (hswap.symm.trans hlhs_swap)

/-- **Unconditional negative semidefiniteness of `LayerPotential.singleLayerOp`**: for every
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$ and every boundary density
$\varphi \in L^2(\partial\Omega)$, $\langle \varphi, \mathcal{S}_\Omega \varphi \rangle_{\mathbb{R}}
\le 0$. -/
theorem singleLayerOp_inner_nonpos {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ⟪φ, singleLayerOp hΩ φ⟫_ℝ ≤ 0 := by
  have heq := neg_inner_singleLayerOp_eq_integral_Ioi hΩ φ
  have hnn : 0 ≤ -⟪φ, singleLayerOp hΩ φ⟫_ℝ := by
    rw [heq]
    refine integral_nonneg fun t ↦ integral_nonneg fun ξ ↦ ?_
    positivity
  linarith

private lemma lintegral_boundaryFourier_div_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ ^ 2 / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) =
      ENNReal.ofReal (-⟪φ, singleLayerOp hΩ φ⟫_ℝ) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let μt := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν := σ.prod σ
  let J : ℝ → ℝ := fun t ↦
    ∫ ξ : EuclideanSpace ℝ (Fin 3),
      ‖boundaryFourier Ω φ ξ‖ ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))
  have hH_int := (integrable_heatKernel_surface_prod hΩ φ).integral_prod_left
  have hJ_ae :
      (fun t : ℝ ↦ ∫ p, φ p.1 * (TauCeti.heatKernel t (p.1 - p.2) * φ p.2) ∂ν) =ᵐ[μt] J :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ heatKernel_surface_quad_eq hΩ φ ht
  have hJ_int : Integrable J μt := hH_int.congr hJ_ae
  have hJ_nn : ∀ᵐ t ∂μt, 0 ≤ J t :=
    Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity
  rw [neg_inner_singleLayerOp_eq_integral_Ioi hΩ φ]
  change (∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ ^ 2 / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) =
    ENNReal.ofReal (∫ t, J t ∂μt)
  rw [ofReal_integral_eq_lintegral_ofReal hJ_int hJ_nn]
  have hJ_pt : ∀ᵐ t ∂μt,
      ENNReal.ofReal (J t) =
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ ^ 2) *
            ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    let s : ℝ := (16 * Real.pi ^ 2 * t)⁻¹
    have hs : 0 < s := by positivity
    have hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
      have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) =
          fun ξ ↦ (4 * Real.pi * s) ^ ((3 : ℝ) / 2) * TauCeti.heatKernel s ξ := by
        ext ξ
        rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
          ← mul_assoc, ← rpow_add (by positivity)]
        have h0 : (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 := by ring
        rw [h0, rpow_zero, one_mul]
        congr 1
        dsimp [s]
        field_simp [Real.pi_ne_zero, ht_pos.ne']
        ring
      rw [hrew]
      exact (TauCeti.integrable_heatKernel hs).const_mul _
    let B : ℝ := (∫ x, ‖φ x‖ ∂σ) ^ 2
    have hξ_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ‖boundaryFourier Ω φ ξ‖ ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
      refine (hg_int.const_mul B).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
      · exact (((continuous_boundaryFourier hΩ φ).norm.pow 2).mul
          (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_boundaryFourier_le φ ξ) 2
    dsimp [J]
    rw [ofReal_integral_eq_lintegral_ofReal hξ_int (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    exact ENNReal.ofReal_mul (sq_nonneg _)
  rw [lintegral_congr_ae hJ_pt]
  have hmeas_joint : AEMeasurable
      (Function.uncurry fun (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) ↦
        ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ ^ 2) *
          ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))))
      (μt.prod volume) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (‖boundaryFourier Ω φ p.2‖ ^ 2) :=
      (((continuous_boundaryFourier hΩ φ).comp continuous_snd).norm.pow 2).measurable.ennreal_ofReal
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * p.1 * ‖p.2‖ ^ 2))) := by
      fun_prop
    exact (h1.mul h2).aemeasurable
  rw [lintegral_lintegral_swap hmeas_joint]
  have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 3) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hs0 : {ξ : EuclideanSpace ℝ (Fin 3) | ¬ ξ ≠ 0} = {0} := by
      ext ξ
      simp
    rw [hs0, measure_singleton]
  symm
  refine lintegral_congr_ae (hae_ne0.mono fun ξ hξ ↦ ?_)
  dsimp only
  have hmeas_t : Measurable fun t : ℝ ↦
      ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
    fun_prop
  rw [lintegral_const_mul _ hmeas_t]
  set a : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  have ha : 0 < a := by
    dsimp [a]
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    positivity
  have hexp_eq :
      (∫⁻ t, ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) ∂μt) =
        ENNReal.ofReal a⁻¹ := by
    have hcongr_t :
        (∫⁻ t, ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) ∂μt) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) := by
      refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      congr 2
      dsimp [a]
      ring
    rw [hcongr_t, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
    congr 1
    rw [mul_zero, Real.exp_zero]
    field_simp [ha.ne']
  rw [hexp_eq, ← ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv]

/-- **Variational Dirichlet energy duality for `LayerPotential.singleLayerOp`**: on any bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^3$, pairing $\varphi \in L^2(\partial\Omega)$
against any smooth compactly supported test function $v \in C_c^\infty(\mathbb{R}^3)$ satisfies
$\bigl(\int_{\partial\Omega} \varphi\,v\,d\sigma\bigr)^2 \le
(-\langle \varphi, \mathcal{S}_\Omega \varphi \rangle_{\mathbb{R}})
\sum_{k=1}^3 \int_{\mathbb{R}^3} (\partial_k v)^2\,dx$. -/
theorem sq_integral_mul_le_neg_inner_singleLayerOp_mul_grad {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) :
    (∫ x, φ x * v x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω) ^ 2 ≤
      (-⟪φ, singleLayerOp hΩ φ⟫_ℝ) *
        ∑ k : Fin 3,
          ∫ x : EuclideanSpace ℝ (Fin 3),
            (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) ^ 2 := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hφ_int : Integrable (fun x ↦ (φ x : ℝ)) σ := (Lp.memLp φ).integrable one_le_two
  let vc : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (v x : ℂ)
  have hvc_smooth : ContDiff ℝ ∞ vc := Complex.ofRealCLM.contDiff.comp hv_smooth
  have hvc_supp : HasCompactSupport vc := hv_supp.comp_left Complex.ofReal_zero
  let u : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := hvc_supp.toSchwartzMap hvc_smooth
  have hu_apply (x : EuclideanSpace ℝ (Fin 3)) : u x = (v x : ℂ) := rfl
  have hu_inv (x : EuclideanSpace ℝ (Fin 3)) :
      (v x : ℂ) = ∫ ξ : EuclideanSpace ℝ (Fin 3), (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * 𝓕 u ξ := by
    have hFu_int : Integrable (𝓕 (⇑u)) := by
      rw [← SchwartzMap.fourier_coe u]
      exact (𝓕 u).integrable
    have h1 := congrFun (u.continuous.fourierInv_fourier_eq u.integrable hFu_int) x
    rw [Real.fourierInv_eq, ← SchwartzMap.fourier_coe u] at h1
    simpa [hu_apply, Circle.smul_def] using h1.symm
  have hpair_eq :
      ((∫ x, φ x * v x ∂σ : ℝ) : ℂ) =
        ∫ ξ : EuclideanSpace ℝ (Fin 3), conj (boundaryFourier Ω φ ξ) * 𝓕 u ξ := by
    rw [← integral_complex_ofReal]
    have hpt (x : EuclideanSpace ℝ (Fin 3)) :
        ((φ x * v x : ℝ) : ℂ) =
          ∫ ξ : EuclideanSpace ℝ (Fin 3),
            (φ x : ℂ) * ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * 𝓕 u ξ) := by
      rw [Complex.ofReal_mul, hu_inv x, ← integral_const_mul]
    simp_rw [hpt]
    have hprod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (φ p.1 : ℂ) * ((Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ) * 𝓕 u p.2))
        (σ.prod volume) := by
      refine (hφ_int.norm.mul_prod (𝓕 u).integrable.norm).mono' ?_
        (Eventually.of_forall fun p ↦ ?_)
      · have hm1 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (φ p.1 : ℂ))
            (σ.prod volume) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable φ).comp_fst)
        have hm2 : Continuous
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              (Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ) * 𝓕 u p.2) := by
          exact (Real.continuous_fourierChar.comp
            (continuous_snd.inner continuous_fst)).subtype_val.mul
            ((𝓕 u).continuous.comp continuous_snd)
        exact hm1.mul hm2.aestronglyMeasurable
      · simp
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hch (x : EuclideanSpace ℝ (Fin 3)) :
        (φ x : ℂ) * ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * 𝓕 u ξ) =
          conj ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (φ x : ℂ)) * 𝓕 u ξ := by
      have hinv_ch : (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) =
          conj (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) := by
        rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      rw [real_inner_comm, hinv_ch, map_mul, RCLike.conj_conj, Complex.conj_ofReal]
      ring
    simp_rw [hch]
    rw [integral_mul_const, integral_conj]
    rfl
  have habs_le :
      |∫ x, φ x * v x ∂σ| ≤
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖boundaryFourier Ω φ ξ‖ * ‖𝓕 u ξ‖ := by
    have hnorm := congrArg norm hpair_eq
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_rhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ‖boundaryFourier Ω φ ξ‖ * ‖𝓕 u ξ‖) := by
      refine ((𝓕 u).integrable.norm.const_mul (∫ x, ‖φ x‖ ∂σ)).mono' ?_
        (Eventually.of_forall fun ξ ↦ ?_)
      · exact ((continuous_boundaryFourier hΩ φ).norm.mul
          (𝓕 u).continuous.norm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (norm_boundaryFourier_le φ ξ) (norm_nonneg _)
    have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ‖conj (boundaryFourier Ω φ ξ) * 𝓕 u ξ‖) := by
      refine hint_rhs.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_mul, RCLike.norm_conj]
    refine integral_mono hint_lhs hint_rhs fun ξ ↦ ?_
    dsimp only
    rw [norm_mul, RCLike.norm_conj]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hgrad_int (k : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (fderiv ℝ v x (e k)) ^ 2) := by
    have hderiv_u : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖(∂_{e k} u) x‖ ^ 2 = (fderiv ℝ v x (e k)) ^ 2 := fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      change ‖fderiv ℝ vc x (e k)‖ ^ 2 = (fderiv ℝ v x (e k)) ^ 2
      have hfd : fderiv ℝ vc x = Complex.ofRealCLM.comp (fderiv ℝ v x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x
          ((hv_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    simp_rw [← hderiv_u]
    exact ((∂_{e k} u).memLp 2).integrable_norm_pow two_ne_zero
  have hplanch :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2)) =
        ENNReal.ofReal
          (∑ k : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (e k)) ^ 2) := by
    have hsum_inner (ξ : EuclideanSpace ℝ (Fin 3)) :
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 =
          ∑ k : Fin 3, ‖𝓕 (∂_{e k} u) ξ‖ ^ 2 := by
      have hb : ∑ k : Fin 3, ⟪ξ, e k⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [e]
        rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial, ← sq_abs]
      have hpt_k (k : Fin 3) :
          ‖𝓕 (∂_{e k} u) ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ⟪ξ, e k⟫_ℝ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
        rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, mul_pow, norm_mul, norm_mul,
          norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs]
        ring
      simp_rw [hpt_k, ← Finset.sum_mul, ← Finset.mul_sum, hb]
    have hint_k (k : Fin 3) :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖𝓕 (∂_{e k} u) ξ‖ ^ 2) :=
      ((𝓕 (∂_{e k} u)).memLp 2).integrable_norm_pow two_ne_zero
    have hint_sum :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2) := by
      simp_rw [hsum_inner]
      exact integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      (Eventually.of_forall fun _ ↦ by positivity)]
    congr 1
    simp_rw [hsum_inner]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SchwartzMap.integral_norm_sq_fourier (∂_{e k} u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change ‖fderiv ℝ vc x (e k)‖ ^ 2 = (fderiv ℝ v x (e k)) ^ 2
    have hfd : fderiv ℝ vc x = Complex.ofRealCLM.comp (fderiv ℝ v x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hv_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hint_prod_fu : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖boundaryFourier Ω φ ξ‖ * ‖𝓕 u ξ‖) := by
    refine ((𝓕 u).integrable.norm.const_mul (∫ x, ‖φ x‖ ∂σ)).mono'
      (((continuous_boundaryFourier hΩ φ).norm.mul (𝓕 u).continuous.norm).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (norm_boundaryFourier_le φ ξ) (norm_nonneg _)
  have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 3) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hs0 : {ξ : EuclideanSpace ℝ (Fin 3) | ¬ ξ ≠ 0} = {0} := by
      ext ξ
      simp
    rw [hs0, measure_singleton]
  have hcs_enn :
      ENNReal.ofReal |∫ x, φ x * v x ∂σ| ≤
        (∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ ^ 2 / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) ^
              (1 / 2 : ℝ) *
          (∫⁻ ξ : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod_fu
      (Eventually.of_forall fun _ ↦ by positivity)]
    let f1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
      fun ξ ↦ ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ / (2 * Real.pi * ‖ξ‖))
    let f2 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
      fun ξ ↦ ENNReal.ofReal (2 * Real.pi * ‖ξ‖ * ‖𝓕 u ξ‖)
    have hae_split :
        (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (‖boundaryFourier Ω φ ξ‖ * ‖𝓕 u ξ‖)) =ᵐ[volume]
        fun ξ ↦ f1 ξ * f2 ξ := by
      filter_upwards [hae_ne0] with ξ hξ
      dsimp [f1, f2]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpos : 2 * Real.pi * ‖ξ‖ ≠ 0 := by
        have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        positivity
      field_simp [hpos]
    rw [lintegral_congr_ae hae_split]
    have hm1 : AEMeasurable f1 volume :=
      (((continuous_boundaryFourier hΩ φ).norm.measurable.div
        (measurable_const.mul continuous_norm.measurable)).ennreal_ofReal).aemeasurable
    have hm2 : AEMeasurable f2 volume :=
      (((measurable_const.mul continuous_norm.measurable).mul
        (𝓕 u).continuous.norm.measurable).ennreal_ofReal).aemeasurable
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hm1 hm2).trans_eq
      ?_
    congr 2
    · refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp [f1]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), div_pow]
      congr 2
      ring
    · refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp [f2]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      ring
  have hsq_enn := ENNReal.rpow_le_rpow hcs_enn zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
    lintegral_boundaryFourier_div_eq hΩ φ, hplanch, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at hsq_enn
  have hnn1 : 0 ≤ -⟪φ, singleLayerOp hΩ φ⟫_ℝ :=
    neg_nonneg.mpr (singleLayerOp_inner_nonpos hΩ φ)
  have hnn2 : 0 ≤ ∑ k : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (e k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_mul hnn1] at hsq_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn1 hnn2)).mp hsq_enn

end LayerPotential

end
