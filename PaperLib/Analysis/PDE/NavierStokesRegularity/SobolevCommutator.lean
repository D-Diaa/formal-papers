module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SpatialCommutator

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Convection
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Sobolev and Divergence-Free Spatial Commutator Convergence

Extends `SpatialCommutator` from test functions to `W^{1,2}(B₃)` and proves $L^1$ convergence
to zero on $B(0, R)$ and $B(0, R) \times I_3$ when $v_2 = 0$ almost everywhere and
$\mathrm{div}\, v = 0$.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

private lemma spatialComm_ae_eq_of_ae_eq_closedBall {R R' r : ℝ} (_hR : 0 < R) (hRR' : R < R')
    (hR'₃ : R' < 3 / 4) (hr : 0 < r) (hrR' : r < R' - R) (j : Fin 3) {w₁ w₂ g : Vec3 → ℝ}
    (hg : MemLp g 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hw₁ : MemLp w₁ 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hw₂ : MemLp w₂ 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hw : w₁ =ᵐ[volume.restrict (closedBall 0 R')] w₂) :
    spatialComm (euclidBall 0 (3 / 4)) hr j w₁ g =ᵐ[volume.restrict (euclidBall 0 R)]
      spatialComm (euclidBall 0 (3 / 4)) hr j w₂ g := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B_R : Set Vec3 := euclidBall 0 R
  let S : Set Vec3 := closedBall 0 R'
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB_R_sub_S : B_R ⊆ S := by
    intro x hx
    change x ∈ euclidBall (0 : Vec3) R at hx
    rw [euclidBall_def, mem_ball_zero_iff] at hx
    exact mem_closedBall_zero_iff.mpr (hx.le.trans hRR'.le)
  have hS_sub_B₃ : S ⊆ B₃ := by
    intro y hy
    change y ∈ euclidBall (0 : Vec3) (3 / 4)
    rw [euclidBall_def, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt hR'₃
  have hw1g_int : IntegrableOn (fun y ↦ w₁ y * g y) B₃ volume := hw₁.integrable_mul hg
  have hw2g_int : IntegrableOn (fun y ↦ w₂ y * g y) B₃ volume := hw₂.integrable_mul hg
  have hconv_eq : ∀ x ∈ B_R,
      fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ w₁ y * g y)) x (single j 1) =
        fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ w₂ y * g y)) x (single j 1) := fun x hx ↦ by
    rw [fderiv_spatialMollifyOn_apply hB₃_meas hr
        (hw1g_int.integrable_indicator hB₃_meas).locallyIntegrable x (single j 1),
      fderiv_spatialMollifyOn_apply hB₃_meas hr
        (hw2g_int.integrable_indicator hB₃_meas).locallyIntegrable x (single j 1)]
    have hx_norm : ‖x‖ < R := by
      change x ∈ euclidBall (0 : Vec3) R at hx
      rwa [euclidBall_def, mem_ball_zero_iff] at hx
    have hvan (w : Vec3 → ℝ) (y : Vec3) (hy : y ∉ S) :
        -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) * (w y * g y) = 0 := by
      have hy_gt : R' < ‖y‖ := by simpa [S, mem_closedBall_zero_iff, not_le] using hy
      have hxy : r < ‖x - y‖ := by
        have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le y x
        linarith
      rw [neg_fderiv_spatialKer_sub hr x y (single j 1),
        fderiv_spatialKer_eq_zero_of_lt hr hxy (single j 1), zero_mul]
    have hind_eq (w : Vec3 → ℝ) :
        B₃.indicator (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) *
          (w y * g y)) =
        S.indicator (fun y ↦ -fderiv ℝ (fun y' ↦ spatialKer hr (x - y')) y (single j 1) *
          (w y * g y)) := by
      ext y
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem (hS_sub_B₃ hyS), indicator_of_mem hyS]
      · rw [indicator_of_notMem hyS]
        by_cases hyB : y ∈ B₃
        · rw [indicator_of_mem hyB, hvan w y hyS]
        · rw [indicator_of_notMem hyB]
    change ∫ y in B₃, _ = ∫ y in B₃, _
    rw [← integral_indicator hB₃_meas, hind_eq w₁,
      integral_indicator measurableSet_closedBall,
      ← integral_indicator hB₃_meas, hind_eq w₂, integral_indicator measurableSet_closedBall]
    refine integral_congr_ae ?_
    filter_upwards [hw] with y hy
    simp only [hy]
  have hw_ae : w₁ =ᵐ[volume.restrict B_R] w₂ :=
    ae_restrict_of_ae_restrict_of_subset hB_R_sub_S hw
  filter_upwards [ae_restrict_mem (isOpen_euclidBall 0 R).measurableSet, hw_ae] with x hx hwx
  change spatialComm B₃ hr j w₁ g x = spatialComm B₃ hr j w₂ g x
  simp only [spatialComm_def, hconv_eq x hx, hwx]

/-- $L^1(B_R)$ spatial Friedrichs commutator convergence for any $w \in W^{1,2}(B_{3/4})$. -/
theorem tendsto_setIntegral_abs_spatialComm_sub_grad {R : ℝ} (hR : 0 < R) (hR₃ : R < 3 / 4)
    (j : Fin 3) (w : TauCeti.W1p volume ⟨euclidBall 0 (3 / 4), isOpen_euclidBall 0 (3 / 4)⟩ 2)
    {g : Vec3 → ℝ} (hg : MemLp g 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    Tendsto (fun r : ℝ ↦ ∫ x in euclidBall 0 R,
        |(if hr : 0 < r then
            spatialComm (euclidBall 0 (3 / 4)) hr j (TauCeti.W1p.value w) g x
          else 0) -
          inner ℝ (TauCeti.W1p.gradient w x) (single j 1) * g x|)
      (𝓝[>] 0) (nhds 0) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B_R : Set Vec3 := euclidBall 0 R
  let Ω₃ : TopologicalSpace.Opens Vec3 := ⟨B₃, isOpen_euclidBall 0 (3 / 4)⟩
  let R' : ℝ := (R + 3 / 4) / 2
  let S : Set Vec3 := closedBall (0 : Vec3) R'
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR'₃ : R' < 3 / 4 := by dsimp [R']; linarith
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB_R_meas : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB_R_sub_S : B_R ⊆ S := fun x hx ↦ by
    change x ∈ euclidBall (0 : Vec3) R at hx
    rw [euclidBall_def, mem_ball_zero_iff] at hx
    exact mem_closedBall_zero_iff.mpr (hx.le.trans hRR'.le)
  have hS_sub_B₃ : S ⊆ (Ω₃ : Set Vec3) := fun y hy ↦ by
    change y ∈ euclidBall (0 : Vec3) (3 / 4)
    rw [euclidBall_def, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt hR'₃
  have hB_R_sub_B₃ : B_R ⊆ B₃ := hB_R_sub_S.trans hS_sub_B₃
  obtain ⟨w_top, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_top_value_gradient_ae_eq_on_of_isCompact (mu := volume) (Omega := Ω₃)
      (p := 2) (by simp) w (isCompact_closedBall (0 : Vec3) R') hS_sub_B₃
  let w_B₃ : TauCeti.W1p volume Ω₃ 2 := TauCeti.W1p.restrictL (le_top : Ω₃ ≤ ⊤) w_top
  have hwB₃_val : (TauCeti.W1p.value w_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict S]
      (TauCeti.W1p.value w : Vec3 → ℝ) := by
    have h1 : (TauCeti.W1p.value w_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict Ω₃]
        (TauCeti.W1p.value w_top : Vec3 → ℝ) := TauCeti.W1p.value_restrictL_ae le_top w_top
    have h2 : (TauCeti.W1p.value w_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict S]
        (TauCeti.W1p.value w_top : Vec3 → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hS_sub_B₃ h1
    have h3 : (TauCeti.W1p.value w_top : Vec3 → ℝ) =ᵐ[volume.restrict S]
        (TauCeti.W1p.value w : Vec3 → ℝ) :=
      (ae_restrict_iff' measurableSet_closedBall).mpr hw_val
    exact h2.trans h3
  have hwB₃_grad : (TauCeti.W1p.gradient w_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict B_R]
      (TauCeti.W1p.gradient w : Vec3 → Vec3) := by
    have h1 : (TauCeti.W1p.gradient w_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict Ω₃]
        (TauCeti.W1p.gradient w_top : Vec3 → Vec3) :=
      TauCeti.W1p.gradient_restrictL_ae le_top w_top
    have h2 : (TauCeti.W1p.gradient w_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict B_R]
        (TauCeti.W1p.gradient w_top : Vec3 → Vec3) :=
      ae_restrict_of_ae_restrict_of_subset hB_R_sub_B₃ h1
    have h3 : (TauCeti.W1p.gradient w_top : Vec3 → Vec3) =ᵐ[volume.restrict B_R]
        (TauCeti.W1p.gradient w : Vec3 → Vec3) :=
      (ae_restrict_iff' hB_R_meas).mpr (by
        filter_upwards [hw_grad] with x hx hxR
        exact hx (hB_R_sub_S hxR))
    exact h2.trans h3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C₁ : ℝ := (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound + 1) * ‖hg.toLp g‖
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (add_nonneg (mul_nonneg measureReal_nonneg spatialKerGradBound_nonneg) zero_le_one)
      (norm_nonneg _)
  let δ : ℝ := ε / (3 * (C₁ + 1))
  have hδ : 0 < δ :=
    div_pos hε (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hC₁_nn zero_lt_one))
  have hdense :
      DenseRange (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : TopologicalSpace.Opens Vec3) 2) :=
    TauCeti.W1p.denseRange_ofTestFunctionₗ_top (by simp)
  obtain ⟨φ_top, ⟨φ, rfl⟩, hφ_dist⟩ := Metric.mem_closure_iff.mp (hdense w_top) δ hδ
  let φ_B₃ : TauCeti.W1p volume Ω₃ 2 :=
    TauCeti.W1p.restrictL (le_top : Ω₃ ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let d : TauCeti.W1p volume Ω₃ 2 := w_B₃ - φ_B₃
  have hd_norm : ‖TauCeti.W1p.gradient d‖ ≤ δ := by
    have h1 :
        ‖TauCeti.W1p.gradient d‖ ≤ ‖(d : TauCeti.Sobolev1JetLp volume Ω₃ 2)‖ := by
      simpa [TauCeti.W1p.gradient_coe] using
        TauCeti.Sobolev1JetLp.norm_gradient_le (d : TauCeti.Sobolev1JetLp volume Ω₃ 2)
    have h2 : d = TauCeti.W1p.restrictL (le_top : Ω₃ ≤ ⊤)
        (w_top - TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
      dsimp only [d, w_B₃, φ_B₃]; rw [map_sub]
    have h3 : ‖(d : TauCeti.Sobolev1JetLp volume Ω₃ 2)‖ = ‖d‖ := rfl
    have h4 : ‖d‖ ≤ ‖w_top - TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ := by
      rw [h2]; exact TauCeti.W1p.norm_restrictL_le le_top _
    have h5 : ‖w_top - TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ < δ := by
      rwa [dist_eq_norm] at hφ_dist
    exact h1.trans (h3 ▸ h4.trans h5.le)
  have hφ_smooth := tendsto_setIntegral_abs_spatialComm_smooth hR₃ j φ hg
  have hφ_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∫ x in B_R,
        |(if hr : 0 < r then spatialComm B₃ hr j (φ : Vec3 → ℝ) g x else 0) -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x| < ε / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hφ_smooth (ε / 3) (by positivity)] with r hr_d
    have hnn : 0 ≤ ∫ x in B_R,
        |(if hr : 0 < r then spatialComm B₃ hr j (φ : Vec3 → ℝ) g x else 0) -
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr_d
    exact hr_d
  have : IsFiniteMeasure (volume.restrict B₃) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤
    rw [euclidBall_def]; exact measure_ball_lt_top⟩
  have hr_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (R' - R) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hRR')
  filter_upwards [hφ_ev, hr_ev] with r hφ_lt ⟨hr, hrR'⟩
  have hrR : r < 3 / 4 - R := by linarith
  have hnn : 0 ≤ ∫ x in B_R,
      |(if hr' : 0 < r then spatialComm B₃ hr' j (TauCeti.W1p.value w) g x else 0) -
        inner ℝ (TauCeti.W1p.gradient w x) (single j 1) * g x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  simp only [hr, ↓reduceDIte] at hφ_lt ⊢
  have hcomm_split : spatialComm B₃ hr j (TauCeti.W1p.value w) g =ᵐ[volume.restrict B_R]
      fun x ↦ spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
        spatialComm B₃ hr j (φ : Vec3 → ℝ) g x := by
    have h1 : spatialComm B₃ hr j (TauCeti.W1p.value w) g =ᵐ[volume.restrict B_R]
        spatialComm B₃ hr j (TauCeti.W1p.value w_B₃) g :=
      spatialComm_ae_eq_of_ae_eq_closedBall hR hRR' hR'₃ hr hrR' j hg
        (Lp.memLp (TauCeti.W1p.value w)) (Lp.memLp (TauCeti.W1p.value w_B₃)) hwB₃_val.symm
    have hsum_val : (TauCeti.W1p.value w_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict B₃]
        fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y + φ y := by
      have ha : (TauCeti.W1p.value w_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict B₃] fun y ↦
          (TauCeti.W1p.value d : Vec3 → ℝ) y +
            (TauCeti.W1p.value φ_B₃ : Vec3 → ℝ) y := by
        have hd_eq : w_B₃ = d + φ_B₃ := by dsimp [d]; abel
        conv_lhs => rw [hd_eq]
        exact TauCeti.W1p.value_add_ae d φ_B₃
      have hb : (TauCeti.W1p.value φ_B₃ : Vec3 → ℝ) =ᵐ[volume.restrict B₃]
          (φ : Vec3 → ℝ) :=
        TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
      filter_upwards [ha, hb] with y hy1 hy2
      rw [hy1, hy2]
    have h2 : spatialComm B₃ hr j (TauCeti.W1p.value w_B₃) g =ᵐ[volume.restrict B_R]
        spatialComm B₃ hr j (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y + φ y) g :=
      spatialComm_ae_eq_of_ae_eq hB₃_meas hr j hsum_val hB_R_sub_B₃
    have hdg_int :
        IntegrableOn (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y * g y) B₃ volume :=
      (Lp.memLp (TauCeti.W1p.value d)).integrable_mul hg
    have hφ_mem : MemLp (φ : Vec3 → ℝ) 2 (volume.restrict B₃) :=
      φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport |>.restrict B₃
    have hφg_int : IntegrableOn (fun y ↦ φ y * g y) B₃ volume := hφ_mem.integrable_mul hg
    have h3 : ∀ x,
        spatialComm B₃ hr j (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y + φ y) g x =
        spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
          spatialComm B₃ hr j (φ : Vec3 → ℝ) g x :=
      spatialComm_add hB₃_meas hr j
        (hdg_int.integrable_indicator hB₃_meas).locallyIntegrable
        (hφg_int.integrable_indicator hB₃_meas).locallyIntegrable
    exact h1.trans (h2.trans (Eventually.of_forall h3))
  have hgrad_split :
      (fun x ↦ inner ℝ (TauCeti.W1p.gradient w x) (single j 1) * g x) =ᵐ[volume.restrict B_R]
      fun x ↦ inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x +
        fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x := by
    have hgrad_sum : (TauCeti.W1p.gradient w_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict B₃]
        fun x ↦ (TauCeti.W1p.gradient d : Vec3 → Vec3) x +
          (TauCeti.W1p.gradient φ_B₃ : Vec3 → Vec3) x := by
      have hd_eq : w_B₃ = d + φ_B₃ := by dsimp [d]; abel
      have hg_eq : TauCeti.W1p.gradient w_B₃ =
          TauCeti.W1p.gradient d + TauCeti.W1p.gradient φ_B₃ := by
        conv_lhs => rw [hd_eq]; exact TauCeti.W1p.gradient_add d φ_B₃
      rw [hg_eq]
      exact Lp.coeFn_add _ _
    have hgrad_φ : (TauCeti.W1p.gradient φ_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict B_R]
        _root_.gradient (φ : Vec3 → ℝ) := by
      have h1 : (TauCeti.W1p.gradient φ_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict Ω₃]
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Vec3 → Vec3) :=
        TauCeti.W1p.gradient_restrictL_ae le_top _
      have h2 :
          (TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Vec3 → Vec3) =ᵐ[volume]
            _root_.gradient (φ : Vec3 → ℝ) :=
        TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ
      have h1_R : (TauCeti.W1p.gradient φ_B₃ : Vec3 → Vec3) =ᵐ[volume.restrict B_R]
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Vec3 → Vec3) :=
        ae_restrict_of_ae_restrict_of_subset hB_R_sub_B₃ h1
      have h2_R :
          (TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Vec3 → Vec3) =ᵐ[
              volume.restrict B_R] _root_.gradient (φ : Vec3 → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset (subset_univ B_R)
          (by rw [Measure.restrict_univ]; exact h2)
      exact Filter.EventuallyEq.trans h1_R h2_R
    filter_upwards [hwB₃_grad, ae_restrict_of_ae_restrict_of_subset hB_R_sub_B₃ hgrad_sum,
      hgrad_φ] with x hx1 hx2 hx3
    rw [← hx1, hx2, hx3, inner_add_left]
    have hfd_eq : inner ℝ (_root_.gradient (φ : Vec3 → ℝ) x) (single j 1) =
        fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) := by
      rw [inner_gradient_left]
    rw [hfd_eq]
    ring
  have hcongr : (fun x ↦ |spatialComm B₃ hr j (TauCeti.W1p.value w) g x -
      inner ℝ (TauCeti.W1p.gradient w x) (single j 1) * g x|) =ᵐ[volume.restrict B_R]
      fun x ↦ |(spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
          spatialComm B₃ hr j (φ : Vec3 → ℝ) g x) -
        (inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x +
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x)| := by
    filter_upwards [hcomm_split, hgrad_split] with x hx1 hx2
    rw [hx1, hx2]
  have hgd_mem : MemLp (TauCeti.W1p.gradient d : Vec3 → Vec3) 2 (volume.restrict B_R) :=
    (Lp.memLp (TauCeti.W1p.gradient d)).mono_measure (Measure.restrict_mono hB_R_sub_B₃ le_rfl)
  have hd_mem : MemLp (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|) 2
      (volume.restrict B_R) := by
    have hm_in : AEStronglyMeasurable
        (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|) (volume.restrict B_R) :=
      continuous_abs.comp_aestronglyMeasurable
        (hgd_mem.aestronglyMeasurable.inner aestronglyMeasurable_const)
    refine hgd_mem.mono hm_in (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|
        ≤ ‖TauCeti.W1p.gradient d x‖ * ‖single j (1 : ℝ)‖ := abs_real_inner_le_norm _ _
      _ = ‖(TauCeti.W1p.gradient d : Vec3 → Vec3) x‖ := by simp
  have hg_mem_R : MemLp (fun x ↦ |g x|) 2 (volume.restrict B_R) := by
    simpa [Real.norm_eq_abs] using
      (hg.mono_measure (Measure.restrict_mono hB_R_sub_B₃ le_rfl)).norm
  have hd_term : ∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x| ≤
      ‖TauCeti.W1p.gradient d‖ * ‖hg.toLp g‖ := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B_R)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using hd_mem)
      (by simpa only [ENNReal.ofReal_ofNat] using hg_mem_R)
    have hL : (∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)| ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤ ‖TauCeti.W1p.gradient d‖ := by
      have heLp_le : eLpNorm (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|) 2
          (volume.restrict B_R) ≤ eLpNorm (TauCeti.W1p.gradient d) 2 (volume.restrict B₃) := by
        have h1 : eLpNorm (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|) 2
            (volume.restrict B_R) ≤
            eLpNorm (TauCeti.W1p.gradient d) 2 (volume.restrict B_R) := by
          refine eLpNorm_mono_ae hd_mem.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          calc |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|
              ≤ ‖TauCeti.W1p.gradient d x‖ * ‖single j (1 : ℝ)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖(TauCeti.W1p.gradient d : Vec3 → Vec3) x‖ := by simp
        exact h1.trans (eLpNorm_mono_measure _ (Measure.restrict_mono hB_R_sub_B₃ le_rfl))
      have heq : (∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)| ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) =
          (eLpNorm (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)|) 2
            (volume.restrict B_R)).toReal := by
        rw [hd_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        simp [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      rw [heq]
      exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le).trans_eq (Lp.norm_def _).symm
    have hR_le : (∫ x in B_R, |g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖hg.toLp g‖ := by
      have heLp_le : eLpNorm (fun x ↦ |g x|) 2 (volume.restrict B_R) ≤
          eLpNorm g 2 (volume.restrict B₃) := by
        have h1 : eLpNorm (fun x ↦ |g x|) 2 (volume.restrict B_R) =
            eLpNorm g 2 (volume.restrict B_R) := by
          have hnorm_eq : (fun x ↦ |g x|) = fun x ↦ ‖g x‖ :=
            funext fun x ↦ (Real.norm_eq_abs _).symm
          rw [hnorm_eq, eLpNorm_norm g
            (hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB_R_sub_B₃ le_rfl))]
        exact h1.trans_le (eLpNorm_mono_measure _ (Measure.restrict_mono hB_R_sub_B₃ le_rfl))
      have heq : (∫ x in B_R, |g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
          (eLpNorm (fun x ↦ |g x|) 2 (volume.restrict B_R)).toReal := by
        rw [hg_mem_R.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        simp [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      rw [heq]
      exact (ENNReal.toReal_mono hg.eLpNorm_ne_top heLp_le).trans_eq (Lp.norm_toLp g hg).symm
    have heq_abs : (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x|) =
        fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1)| * |g x| :=
      funext fun x ↦ abs_mul _ _
    rw [heq_abs]
    exact hcs.trans (mul_le_mul hL hR_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (norm_nonneg _))
  have hcomm_d_le := setIntegral_abs_spatialComm_le hr hrR j d hg
  have hint_t1 : IntegrableOn (fun x ↦ |spatialComm B₃ hr j (TauCeti.W1p.value d) g x|)
      B_R volume := by
    have hdg_int :
        IntegrableOn (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y * g y) B₃ volume :=
      (Lp.memLp (TauCeti.W1p.value d)).integrable_mul hg
    have hg_loc : LocallyIntegrable (B₃.indicator g) volume :=
      (IntegrableOn.integrable_indicator (hg.integrable one_le_two) hB₃_meas).locallyIntegrable
    have hdg_loc :
        LocallyIntegrable (B₃.indicator (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y * g y))
          volume :=
      (hdg_int.integrable_indicator hB₃_meas).locallyIntegrable
    have hsm2 : AEStronglyMeasurable
        (fun x ↦ (TauCeti.W1p.value d : Vec3 → ℝ) x *
          fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)) (volume.restrict B_R) :=
      ((Lp.memLp (TauCeti.W1p.value d)).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hB_R_sub_B₃ le_rfl)).mul
        (((contDiff_spatialMollifyOn hr hg_loc).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiff_const).continuous.aestronglyMeasurable
    have : IsFiniteMeasure (volume.restrict B_R) := ⟨by
      rw [Measure.restrict_apply_univ]
      change volume (euclidBall (0 : Vec3) R) < ⊤
      rw [euclidBall_def]; exact measure_ball_lt_top⟩
    have hφ1_c : Continuous (fun x ↦
        fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y * g y))
          x (single j 1)) :=
      (((contDiff_spatialMollifyOn hr hdg_loc).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous
    have hφ2_c : Continuous (fun x ↦ fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)) :=
      (((contDiff_spatialMollifyOn hr hg_loc).fderiv_right (m := ∞)
        (by simp)).clm_apply contDiff_const).continuous
    have hint1 : IntegrableOn (fun x ↦
        fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ (TauCeti.W1p.value d : Vec3 → ℝ) y * g y))
          x (single j 1)) B_R volume :=
      (hφ1_c.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) R)).mono_set (by
          change euclidBall (0 : Vec3) R ⊆ closedBall 0 R
          rw [euclidBall_def]; exact ball_subset_closedBall)
    have hint2 : IntegrableOn (fun x ↦ (TauCeti.W1p.value d : Vec3 → ℝ) x *
        fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)) B_R volume := by
      obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
        hφ2_c.continuousOn
      have hd_int : IntegrableOn (TauCeti.W1p.value d : Vec3 → ℝ) B_R volume :=
        IntegrableOn.mono_set ((Lp.memLp (TauCeti.W1p.value d)).integrable one_le_two)
          hB_R_sub_B₃
      refine (hd_int.norm.const_mul M₂).mono' hsm2 ?_
      rw [ae_restrict_iff' hB_R_meas]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hx_cb : x ∈ closedBall (0 : Vec3) R := by
        change x ∈ euclidBall (0 : Vec3) R at hx
        rw [euclidBall_def] at hx; exact ball_subset_closedBall hx
      have hxb := hM₂ x hx_cb
      rw [Real.norm_eq_abs] at hxb
      calc |(TauCeti.W1p.value d : Vec3 → ℝ) x| *
            |fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)|
          ≤ |(TauCeti.W1p.value d : Vec3 → ℝ) x| * M₂ :=
            mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
        _ = M₂ * |(TauCeti.W1p.value d : Vec3 → ℝ) x| := mul_comm _ _
    exact (hint1.sub hint2).abs
  have hint_t2 : IntegrableOn (fun x ↦ |spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
      fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|) B_R volume := by
    have hφ_mem : MemLp (φ : Vec3 → ℝ) 2 (volume.restrict B₃) :=
      φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport |>.restrict B₃
    have hφg_int : IntegrableOn (fun y ↦ φ y * g y) B₃ volume := hφ_mem.integrable_mul hg
    have hg_loc : LocallyIntegrable (B₃.indicator g) volume :=
      (IntegrableOn.integrable_indicator (hg.integrable one_le_two) hB₃_meas).locallyIntegrable
    have hφg_loc : LocallyIntegrable (B₃.indicator (fun y ↦ φ y * g y)) volume :=
      (hφg_int.integrable_indicator hB₃_meas).locallyIntegrable
    have hφ1_c : Continuous (fun x ↦
        fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ φ y * g y)) x (single j 1)) :=
      (((contDiff_spatialMollifyOn hr hφg_loc).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous
    have hφ2_c : Continuous (fun x ↦ φ x * fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)) :=
      φ.contDiff.continuous.mul
        (((contDiff_spatialMollifyOn hr hg_loc).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiff_const).continuous
    have hφ3_c : Continuous (fun x ↦ fderiv ℝ (φ : Vec3 → ℝ) x (single j 1)) :=
      ((φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have hint12 : IntegrableOn (fun x ↦ spatialComm B₃ hr j (φ : Vec3 → ℝ) g x) B_R volume :=
      ((hφ1_c.sub hφ2_c).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) R)).mono_set (by
          change euclidBall (0 : Vec3) R ⊆ closedBall 0 R
          rw [euclidBall_def]; exact ball_subset_closedBall)
    have hint3 : IntegrableOn (fun x ↦ fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x)
        B_R volume := by
      have hm_d : MemLp (fun x ↦ fderiv ℝ (φ : Vec3 → ℝ) x (single j 1)) 2
          (volume.restrict B_R) :=
        hφ3_c.memLp_of_hasCompactSupport
          (φ.hasCompactSupport.fderiv_apply ℝ (single j 1)) |>.restrict B_R
      exact hm_d.integrable_mul (hg.mono_measure (Measure.restrict_mono hB_R_sub_B₃ le_rfl))
    exact (hint12.sub hint3).abs
  have hint_t3 : IntegrableOn (fun x ↦ |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x|)
      B_R volume :=
    (hd_mem.integrable_mul hg_mem_R).congr (Eventually.of_forall fun x ↦ by simp [abs_mul])
  have htri_int : ∫ x in B_R, |spatialComm B₃ hr j (TauCeti.W1p.value w) g x -
        inner ℝ (TauCeti.W1p.gradient w x) (single j 1) * g x| ≤
      (∫ x in B_R, |spatialComm B₃ hr j (TauCeti.W1p.value d) g x|) +
      (∫ x in B_R, |spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
        fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|) +
      (∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x|) := by
    rw [integral_congr_ae hcongr]
    have hpw : ∀ x : Vec3,
        |spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
          spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
          (inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x +
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x)| ≤
        |spatialComm B₃ hr j (TauCeti.W1p.value d) g x| +
          |spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
            fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x| +
          |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x| := fun x ↦ by
      have heq : (spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
          spatialComm B₃ hr j (φ : Vec3 → ℝ) g x) -
          (inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x +
          fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x) =
          spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
          (spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
            fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x) +
          -(inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x) := by ring
      rw [heq]
      calc |spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
            (spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
              fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x) +
            -(inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x)|
          ≤ |spatialComm B₃ hr j (TauCeti.W1p.value d) g x +
              (spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
                fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x)| +
            |-(inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x)| := abs_add_le _ _
        _ ≤ (|spatialComm B₃ hr j (TauCeti.W1p.value d) g x| +
              |spatialComm B₃ hr j (φ : Vec3 → ℝ) g x -
                fderiv ℝ (φ : Vec3 → ℝ) x (single j 1) * g x|) +
            |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x| := by
            rw [abs_neg]; gcongr; exact abs_add_le _ _
    have h1 := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((hint_t1.add hint_t2).add hint_t3) (Eventually.of_forall hpw)
    refine h1.trans_eq ?_
    have ha := integral_add (hint_t1.add hint_t2) hint_t3
    have hb := integral_add hint_t1 hint_t2
    dsimp only [Pi.add_apply] at ha
    exact ha.trans (congrArg (· + _) hb)
  have hsum_d :
      (∫ x in B_R, |spatialComm B₃ hr j (TauCeti.W1p.value d) g x|) +
      (∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x|) ≤ C₁ * δ := by
    calc (∫ x in B_R, |spatialComm B₃ hr j (TauCeti.W1p.value d) g x|) +
          (∫ x in B_R, |inner ℝ (TauCeti.W1p.gradient d x) (single j 1) * g x|)
        ≤ volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
            ‖TauCeti.W1p.gradient d‖ * ‖hg.toLp g‖ +
          ‖TauCeti.W1p.gradient d‖ * ‖hg.toLp g‖ := add_le_add hcomm_d_le hd_term
      _ = ((volume.real (ball (0 : Vec3) 1) * spatialKerGradBound + 1) * ‖hg.toLp g‖) *
            ‖TauCeti.W1p.gradient d‖ := by ring
      _ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hd_norm hC₁_nn
  have hC₁δ_lt : C₁ * δ < ε / 3 := by
    dsimp only [δ]
    have hpos : (0 : ℝ) < C₁ + 1 := by linarith
    calc C₁ * (ε / (3 * (C₁ + 1))) = (C₁ / (C₁ + 1)) * (ε / 3) := by
          field_simp
      _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith))
          (by positivity)
      _ = ε / 3 := one_mul _
  linarith

private lemma w1p_of_hasWeakVelGradOn {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn (euclidBall 0 (3 / 4)) w G)
    (hw_mem : MemLp w 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hG_mem : ∀ i j : Fin 3,
      MemLp (fun x ↦ G x i j) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (i : Fin 3) :
    ∃ wi : TauCeti.W1p volume ⟨euclidBall 0 (3 / 4), isOpen_euclidBall 0 (3 / 4)⟩ 2,
      (TauCeti.W1p.value wi : Vec3 → ℝ) =ᵐ[volume.restrict (euclidBall 0 (3 / 4))]
        (fun x ↦ w x i) ∧
      (TauCeti.W1p.gradient wi : Vec3 → Vec3) =ᵐ[volume.restrict (euclidBall 0 (3 / 4))]
        (fun x ↦ WithLp.toLp 2 (G x i)) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let Ω₃ : TopologicalSpace.Opens Vec3 := ⟨B₃, isOpen_euclidBall 0 (3 / 4)⟩
  have hB₃_open : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hB₃_open).mp hw i
  have hwi_mem : MemLp (fun x ↦ w x i) 2 (volume.restrict B₃) :=
    (memLp_piLp_iff.mp hw_mem) i
  have hGi_term (j : Fin 3) :
      MemLp (fun x ↦ G x i j • innerSL ℝ (single j (1 : ℝ))) 2 (volume.restrict B₃) := by
    refine (hG_mem i j).mono
      ((hG_mem i j).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
    have hn : ‖innerSL ℝ (single j (1 : ℝ))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, innerSL_apply_apply]
      calc ‖inner ℝ (single j (1 : ℝ)) v‖
          ≤ ‖single j (1 : ℝ)‖ * ‖v‖ := norm_inner_le_norm _ _
        _ = ‖v‖ := by simp
    calc ‖G x i j‖ * ‖innerSL ℝ (single j (1 : ℝ))‖
        ≤ ‖G x i j‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ‖G x i j‖ := mul_one _
  have hGi_sum : MemLp (fun x ↦ ∑ j : Fin 3, G x i j • innerSL ℝ (single j (1 : ℝ))) 2
      (volume.restrict B₃) := by
    have heq : (fun x ↦ ∑ j : Fin 3, G x i j • innerSL ℝ (single j (1 : ℝ))) =
        (fun x ↦ G x i 0 • innerSL ℝ (single (0 : Fin 3) 1) +
          G x i 1 • innerSL ℝ (single (1 : Fin 3) 1)) +
        (fun x ↦ G x i 2 • innerSL ℝ (single (2 : Fin 3) 1)) := funext fun x ↦ by
      simp [Fin.sum_univ_three]
    rw [heq]
    exact ((hGi_term 0).add (hGi_term 1)).add (hGi_term 2)
  have hGi_eq : (fun x ↦ ∑ j : Fin 3, G x i j • innerSL ℝ (single j (1 : ℝ))) =
      fun x ↦ innerSL ℝ (WithLp.toLp 2 (G x i)) := by
    ext x v
    simp only [sum_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
    ring
  have hGi_mem :
      MemLp (fun x ↦ innerSL ℝ (WithLp.toLp 2 (G x i))) 2 (volume.restrict B₃) := by
    rwa [← hGi_eq]
  obtain ⟨wi, hwi_v, hwi_g⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hwi_mem hGi_mem hF
  refine ⟨wi, hwi_v, hwi_g.trans (Eventually.of_forall fun x ↦ ?_)⟩
  apply (InnerProductSpace.toDual ℝ Vec3).injective
  ext v
  simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply]

private lemma euclidBall_subset_three_quarters {R : ℝ} (hR₃ : R < 3 / 4) :
    euclidBall (0 : Vec3) R ⊆ euclidBall 0 (3 / 4) := fun x hx ↦ by
  change x ∈ euclidBall (0 : Vec3) R at hx
  rw [euclidBall_def, mem_ball_zero_iff] at hx ⊢
  exact hx.trans hR₃

private lemma integrableOn_spatialComm_memLp {R r : ℝ} (hR₃ : R < 3 / 4) (hr : 0 < r)
    (j : Fin 3) {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hg : MemLp g 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    IntegrableOn (fun x ↦ spatialComm (euclidBall 0 (3 / 4)) hr j f g x)
      (euclidBall 0 R) volume := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B_R : Set Vec3 := euclidBall 0 R
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB₃_fin : IsFiniteMeasure (volume.restrict B₃) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤
    rw [euclidBall_def]; exact measure_ball_lt_top⟩
  have hB_R_meas : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB_R_sub_B₃ : B_R ⊆ B₃ := euclidBall_subset_three_quarters hR₃
  have hfg : IntegrableOn (fun y ↦ f y * g y) B₃ volume := hf.integrable_mul hg
  have hfg_loc : LocallyIntegrable (B₃.indicator (fun y ↦ f y * g y)) volume :=
    (hfg.integrable_indicator hB₃_meas).locallyIntegrable
  have hg_loc : LocallyIntegrable (B₃.indicator g) volume :=
    (IntegrableOn.integrable_indicator (hg.integrable one_le_two) hB₃_meas).locallyIntegrable
  have hc1 : Continuous (fun x ↦
      fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ f y * g y)) x (single j 1)) :=
    (((contDiff_spatialMollifyOn hr hfg_loc).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).continuous
  have hc2 : Continuous (fun x ↦ fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)) :=
    (((contDiff_spatialMollifyOn hr hg_loc).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const).continuous
  have hi1 : IntegrableOn (fun x ↦
      fderiv ℝ (spatialMollifyOn B₃ hr (fun y ↦ f y * g y)) x (single j 1)) B_R volume :=
    (hc1.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Vec3) R)).mono_set (by
        change euclidBall (0 : Vec3) R ⊆ closedBall 0 R
        rw [euclidBall_def]; exact ball_subset_closedBall)
  have hi2 : IntegrableOn (fun x ↦ f x * fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1))
      B_R volume := by
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
      hc2.continuousOn
    have hsm2 : AEStronglyMeasurable
        (fun x ↦ f x * fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1))
        (volume.restrict B_R) :=
      (hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hB_R_sub_B₃ le_rfl)).mul hc2.aestronglyMeasurable
    have hf_int : IntegrableOn f B_R volume :=
      IntegrableOn.mono_set (hf.integrable one_le_two) hB_R_sub_B₃
    refine (hf_int.norm.const_mul M₂).mono' hsm2 ?_
    rw [ae_restrict_iff' hB_R_meas]
    filter_upwards with x hx
    have hx_cb : x ∈ closedBall (0 : Vec3) R := by
      change x ∈ euclidBall (0 : Vec3) R at hx
      rw [euclidBall_def] at hx; exact ball_subset_closedBall hx
    have hxb := hM₂ x hx_cb
    rw [Real.norm_eq_abs] at hxb ⊢
    rw [abs_mul]
    calc |f x| * |fderiv ℝ (spatialMollifyOn B₃ hr g) x (single j 1)|
        ≤ |f x| * M₂ := mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
      _ = M₂ * |f x| := mul_comm _ _
  exact hi1.sub hi2

/-- Slice-wise $L^1(B_R)$ convergence to zero of the div-free zero-component commutator. -/
theorem tendsto_setIntegral_abs_sum_spatialComm_zero {R : ℝ} (hR : 0 < R) (hR₃ : R < 3 / 4)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} {g : Vec3 → ℝ}
    (hw : HasWeakVelGradOn (euclidBall 0 (3 / 4)) w G)
    (hdiv : IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) w)
    (hw_mem : MemLp w 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hG_mem : ∀ i j : Fin 3,
      MemLp (fun x ↦ G x i j) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hw2 : (fun x ↦ w x 2) =ᵐ[volume.restrict (euclidBall 0 (3 / 4))] 0)
    (hg : MemLp g 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    Tendsto (fun r : ℝ ↦ ∫ x in euclidBall 0 R,
        |(if hr : 0 < r then
            spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ w y 0) g x +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ w y 1) g x
          else 0)|)
      (𝓝[>] 0) (nhds 0) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B_R : Set Vec3 := euclidBall 0 R
  have hB₃_open : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  have hB₃_meas : MeasurableSet B₃ := hB₃_open.measurableSet
  have hB_R_sub_B₃ : B_R ⊆ B₃ := by
    intro x hx
    change x ∈ euclidBall (0 : Vec3) R at hx
    change x ∈ euclidBall (0 : Vec3) (3 / 4)
    rw [euclidBall_def, mem_ball_zero_iff] at hx ⊢
    exact hx.trans hR₃
  obtain ⟨w0, hw0_v, hw0_g⟩ := w1p_of_hasWeakVelGradOn hw hw_mem hG_mem 0
  obtain ⟨w1, hw1_v, hw1_g⟩ := w1p_of_hasWeakVelGradOn hw hw_mem hG_mem 1
  obtain ⟨w2, hw2_v, hw2_g⟩ := w1p_of_hasWeakVelGradOn hw hw_mem hG_mem 2
  have hw2_z : (TauCeti.W1p.value w2 : Vec3 → ℝ) =ᵐ[volume.restrict B₃] 0 :=
    hw2_v.trans hw2
  have hgrad2_z : (TauCeti.W1p.gradient w2 : Vec3 → Vec3) =ᵐ[volume.restrict B₃] 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero le_rfl hw2_z
  have hG22_z : (fun x ↦ G x 2 2) =ᵐ[volume.restrict B₃] 0 := by
    filter_upwards [hw2_g, hgrad2_z] with x hxg hx0
    have hin : inner ℝ (TauCeti.W1p.gradient w2 x) (single (2 : Fin 3) 1) =
        inner ℝ (WithLp.toLp 2 (G x 2)) (single (2 : Fin 3) 1) := by rw [hxg]
    rw [hx0, Pi.zero_apply, inner_zero_left, PiLp.inner_apply] at hin
    simp at hin
    exact hin.symm
  have htr_z := ae_trace_velGrad_eq_zero_of_isDistributionalDivFreeOn hB₃_open hdiv hw
  have hgrad_sum_z : (fun x ↦
        inner ℝ (TauCeti.W1p.gradient w0 x) (single (0 : Fin 3) 1) * g x +
        inner ℝ (TauCeti.W1p.gradient w1 x) (single (1 : Fin 3) 1) * g x) =ᵐ[
        volume.restrict B_R] 0 := by
    have hB₃_z : (fun x ↦
          inner ℝ (TauCeti.W1p.gradient w0 x) (single (0 : Fin 3) 1) * g x +
          inner ℝ (TauCeti.W1p.gradient w1 x) (single (1 : Fin 3) 1) * g x) =ᵐ[
          volume.restrict B₃] 0 := by
      filter_upwards [hw0_g, hw1_g, hG22_z, htr_z] with x hx0 hx1 hx2 htr
      have h00 : inner ℝ (TauCeti.W1p.gradient w0 x) (single (0 : Fin 3) 1) = G x 0 0 := by
        rw [hx0, PiLp.inner_apply]; simp
      have h11 : inner ℝ (TauCeti.W1p.gradient w1 x) (single (1 : Fin 3) 1) = G x 1 1 := by
        rw [hx1, PiLp.inner_apply]; simp
      have hx2' : G x 2 2 = 0 := hx2
      have htr' : G x 0 0 + G x 1 1 + G x 2 2 = 0 := by
        simpa [Fin.sum_univ_three] using htr
      have h01 : G x 0 0 + G x 1 1 = 0 := by linarith
      rw [h00, h11]
      dsimp only [Pi.zero_apply]
      calc G x 0 0 * g x + G x 1 1 * g x = (G x 0 0 + G x 1 1) * g x := by ring
        _ = 0 := by rw [h01, zero_mul]
    exact ae_restrict_of_ae_restrict_of_subset hB_R_sub_B₃ hB₃_z
  have hlim0 := tendsto_setIntegral_abs_spatialComm_sub_grad hR hR₃ 0 w0 hg
  have hlim1 := tendsto_setIntegral_abs_spatialComm_sub_grad hR hR₃ 1 w1 hg
  have hsum_lim : Tendsto (fun r : ℝ ↦
      (∫ x in B_R,
        |(if hr : 0 < r then spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x else 0) -
          inner ℝ (TauCeti.W1p.gradient w0 x) (single 0 1) * g x|) +
      (∫ x in B_R,
        |(if hr : 0 < r then spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x else 0) -
          inner ℝ (TauCeti.W1p.gradient w1 x) (single 1 1) * g x|)) (𝓝[>] 0) (nhds 0) := by
    simpa only [add_zero] using hlim0.add hlim1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hR₃)] with r ⟨hr, _hrR⟩
  simp only [hr, ↓reduceDIte]
  have hc0 : spatialComm B₃ hr 0 (fun y ↦ w y 0) g =ᵐ[volume.restrict B_R]
      spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g :=
    spatialComm_ae_eq_of_ae_eq hB₃_meas hr 0 hw0_v.symm hB_R_sub_B₃
  have hc1 : spatialComm B₃ hr 1 (fun y ↦ w y 1) g =ᵐ[volume.restrict B_R]
      spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g :=
    spatialComm_ae_eq_of_ae_eq hB₃_meas hr 1 hw1_v.symm hB_R_sub_B₃
  have hB_R_meas : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB₃_fin : IsFiniteMeasure (volume.restrict B₃) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤
    rw [euclidBall_def]; exact measure_ball_lt_top⟩
  have hB_R_fin : IsFiniteMeasure (volume.restrict B_R) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (euclidBall (0 : Vec3) R) < ⊤
    rw [euclidBall_def]; exact measure_ball_lt_top⟩
  have hint_lhs : IntegrableOn (fun x ↦
      |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x + spatialComm B₃ hr 1 (fun y ↦ w y 1) g x|)
      B_R volume := by
    have hcon : (fun x ↦ |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x +
          spatialComm B₃ hr 1 (fun y ↦ w y 1) g x|) =ᵐ[volume.restrict B_R]
        fun x ↦ |spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x +
          spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x| := by
      filter_upwards [hc0, hc1] with x hx0 hx1; rw [hx0, hx1]
    have hm_w (j : Fin 3) (wj : TauCeti.W1p volume ⟨B₃, hB₃_open⟩ 2) :
        IntegrableOn (fun x ↦ spatialComm B₃ hr j (TauCeti.W1p.value wj) g x) B_R volume :=
      integrableOn_spatialComm_memLp hR₃ hr j (Lp.memLp (TauCeti.W1p.value wj)) hg
    exact IntegrableOn.congr_fun_ae (((hm_w 0 w0).add (hm_w 1 w1)).abs) hcon.symm
  have hint_rhs (j : Fin 3) (wj : TauCeti.W1p volume ⟨B₃, hB₃_open⟩ 2) :
      IntegrableOn (fun x ↦ |spatialComm B₃ hr j (TauCeti.W1p.value wj) g x -
        inner ℝ (TauCeti.W1p.gradient wj x) (single j 1) * g x|) B_R volume := by
    have hi1 :
        IntegrableOn (fun x ↦ spatialComm B₃ hr j (TauCeti.W1p.value wj) g x) B_R volume :=
      integrableOn_spatialComm_memLp hR₃ hr j (Lp.memLp (TauCeti.W1p.value wj)) hg
    have hi2 : IntegrableOn (fun x ↦ inner ℝ (TauCeti.W1p.gradient wj x) (single j 1) * g x)
        B_R volume := by
      have hg_wj : MemLp (fun x ↦ inner ℝ (TauCeti.W1p.gradient wj x) (single j 1)) 2
          (volume.restrict B_R) := by
        have hgd : MemLp (TauCeti.W1p.gradient wj : Vec3 → Vec3) 2 (volume.restrict B_R) :=
          (Lp.memLp (TauCeti.W1p.gradient wj)).mono_measure
            (Measure.restrict_mono hB_R_sub_B₃ le_rfl)
        refine hgd.mono (hgd.aestronglyMeasurable.inner aestronglyMeasurable_const)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        calc |inner ℝ (TauCeti.W1p.gradient wj x) (single j 1)|
            ≤ ‖TauCeti.W1p.gradient wj x‖ * ‖single j (1 : ℝ)‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖(TauCeti.W1p.gradient wj : Vec3 → Vec3) x‖ := by simp
      exact hg_wj.integrable_mul (hg.mono_measure (Measure.restrict_mono hB_R_sub_B₃ le_rfl))
    exact (hi1.sub hi2).abs
  rw [← integral_add (hint_rhs 0 w0) (hint_rhs 1 w1)]
  refine integral_mono_ae hint_lhs ((hint_rhs 0 w0).add (hint_rhs 1 w1)) ?_
  filter_upwards [hc0, hc1, hgrad_sum_z] with x hx0 hx1 hgz
  rw [hx0, hx1]
  have hgz' : inner ℝ (TauCeti.W1p.gradient w0 x) (single 0 1) * g x +
      inner ℝ (TauCeti.W1p.gradient w1 x) (single 1 1) * g x = 0 := hgz
  have heq : spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x +
      spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x =
      (spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x -
        inner ℝ (TauCeti.W1p.gradient w0 x) (single 0 1) * g x) +
      (spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x -
        inner ℝ (TauCeti.W1p.gradient w1 x) (single 1 1) * g x) := by linarith
  rw [heq]
  exact abs_add_le _ _

lemma aestronglyMeasurable_sum_spatialComm_raw {R r : ℝ} (hR₃ : R < 3 / 4)
    (hr : 0 < r) (_hrR : r < 3 / 4 - R) {v : Spacetime3 → Vec3} {g : Spacetime3 → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hg_mem : MemLp g 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hv_slice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hg_slice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ g (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    AEStronglyMeasurable (fun z : Spacetime3 ↦
      spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0) (fun y ↦ g (y, z.2)) z.1 +
      spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1) (fun y ↦ g (y, z.2)) z.1)
      ((volume.restrict (euclidBall 0 R)).prod
        (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let B_R : Set Vec3 := euclidBall 0 R
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hB_R_meas : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB_R_sub_B₃ : B_R ⊆ B₃ := euclidBall_subset_three_quarters hR₃
  let g' := (hprod₃ ▸ hg_mem.aestronglyMeasurable).mk g
  have hgg' : g =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] g' :=
    (hprod₃ ▸ hg_mem.aestronglyMeasurable).ae_eq_mk
  have hgg'_slice : ∀ᵐ t ∂volume.restrict I₃,
      ∀ᵐ y ∂volume.restrict B₃, g (y, t) = g' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hgg')
  let v' := (hprod₃ ▸ hv_meas).mk v
  have hvv' : v =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] v' :=
    (hprod₃ ▸ hv_meas).ae_eq_mk
  have hvv'_slice : ∀ᵐ t ∂volume.restrict I₃,
      ∀ᵐ y ∂volume.restrict B₃, v (y, t) = v' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hvv')
  let G_sm : Spacetime3 → ℝ := fun z ↦
    (∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single 0 1) *
        (v' (y, z.2) 0 * g' (y, z.2))) -
      v' z 0 *
        (∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single 0 1) * g' (y, z.2)) +
    ((∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single 1 1) *
        (v' (y, z.2) 1 * g' (y, z.2))) -
      v' z 1 *
        (∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single 1 1) * g' (y, z.2)))
  have hsm_k (j : Fin 3) : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      fderiv ℝ (spatialKer hr) (p.1.1 - p.2) (single j 1) *
        (v' (p.2, p.1.2) j * g' (p.2, p.1.2))) := by
    have hk : Continuous (fun p : Spacetime3 × Vec3 ↦
        fderiv ℝ (spatialKer hr) (p.1.1 - p.2) (single j 1)) :=
      (((contDiff_spatialKer hr).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)
    have hv_sm : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦ v' (p.2, p.1.2) j) :=
      ((EuclideanSpace.proj j).continuous.comp_stronglyMeasurable
        ((hprod₃ ▸ hv_meas).stronglyMeasurable_mk.comp_measurable
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    have hg_sm : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦ g' (p.2, p.1.2)) :=
      (hprod₃ ▸ hg_mem.aestronglyMeasurable).stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hk.stronglyMeasurable.mul (hv_sm.mul hg_sm)
  have hsm_kg (j : Fin 3) : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      fderiv ℝ (spatialKer hr) (p.1.1 - p.2) (single j 1) * g' (p.2, p.1.2)) := by
    have hk : Continuous (fun p : Spacetime3 × Vec3 ↦
        fderiv ℝ (spatialKer hr) (p.1.1 - p.2) (single j 1)) :=
      (((contDiff_spatialKer hr).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)
    have hg_sm : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦ g' (p.2, p.1.2)) :=
      (hprod₃ ▸ hg_mem.aestronglyMeasurable).stronglyMeasurable_mk.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hk.stronglyMeasurable.mul hg_sm
  have hsm_G : StronglyMeasurable G_sm := by
    have h0a := (hsm_k 0).integral_prod_right' (ν := volume.restrict B₃)
    have h0b := ((EuclideanSpace.proj 0).continuous.comp_stronglyMeasurable
      (hprod₃ ▸ hv_meas).stronglyMeasurable_mk).mul
      ((hsm_kg 0).integral_prod_right' (ν := volume.restrict B₃))
    have h1a := (hsm_k 1).integral_prod_right' (ν := volume.restrict B₃)
    have h1b := ((EuclideanSpace.proj 1).continuous.comp_stronglyMeasurable
      (hprod₃ ▸ hv_meas).stronglyMeasurable_mk).mul
      ((hsm_kg 1).integral_prod_right' (ν := volume.restrict B₃))
    exact (h0a.sub h0b).add (h1a.sub h1b)
  refine hsm_G.aestronglyMeasurable.congr ?_
  have : IsFiniteMeasure (volume.restrict B₃) :=
    ⟨by
      dsimp [B₃]
      rw [Measure.restrict_apply_univ, euclidBall_def]
      exact measure_ball_lt_top⟩
  have hvv'_R : v =ᵐ[(volume.restrict B_R).prod (volume.restrict I₃)] v' :=
    ae_mono (Measure.prod_mono (Measure.restrict_mono hB_R_sub_B₃ le_rfl) le_rfl) hvv'
  have hprod_slices : ∀ᵐ z ∂(volume.restrict B_R).prod (volume.restrict I₃),
      z.1 ∈ B_R ∧ (MemLp (fun x ↦ v (x, z.2)) 2 (volume.restrict B₃) ∧
        MemLp (fun x ↦ g (x, z.2)) 2 (volume.restrict B₃) ∧
        (∀ᵐ y ∂volume.restrict B₃, v (y, z.2) = v' (y, z.2)) ∧
        (∀ᵐ y ∂volume.restrict B₃, g (y, z.2) = g' (y, z.2))) := by
    have h1 : ∀ᵐ z ∂(volume.restrict B_R).prod (volume.restrict I₃), z.1 ∈ B_R :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict B_R)
        (ν := volume.restrict I₃)).ae (ae_restrict_mem hB_R_meas)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict B_R)
      (ν := volume.restrict I₃)).ae
      (hv_slice.and (hg_slice.and (hvv'_slice.and hgg'_slice)))
    exact h1.and h2
  filter_upwards [hvv'_R, hprod_slices] with z hzv ⟨_hz1, hv_m, hg_m, hvy, hgy⟩
  dsimp only [G_sm]
  have hcomm_eq (j : Fin 3) :
      spatialComm (euclidBall 0 (3 / 4)) hr j (fun y ↦ v (y, z.2) j) (fun y ↦ g (y, z.2)) z.1 =
        (∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single j 1) *
          (v' (y, z.2) j * g' (y, z.2))) -
        v' z j *
          (∫ y in B₃, fderiv ℝ (spatialKer hr) (z.1 - y) (single j 1) * g' (y, z.2)) := by
    have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
    have hvj_m : MemLp (fun y ↦ v (y, z.2) j) 2 (volume.restrict B₃) :=
      (memLp_piLp_iff.mp hv_m) j
    have hvjg_int : IntegrableOn (fun y ↦ v (y, z.2) j * g (y, z.2)) B₃ volume :=
      hvj_m.integrable_mul hg_m
    change spatialComm B₃ hr j (fun y ↦ v (y, z.2) j) (fun y ↦ g (y, z.2)) z.1 = _
    rw [spatialComm_def,
      fderiv_spatialMollifyOn_apply hB₃_meas hr
        (hvjg_int.integrable_indicator hB₃_meas).locallyIntegrable z.1 (single j 1),
      fderiv_spatialMollifyOn_apply hB₃_meas hr
        (IntegrableOn.integrable_indicator (hg_m.integrable one_le_two) hB₃_meas).locallyIntegrable
        z.1 (single j 1),
      hzv]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hvy, hgy] with y hy1 hy2
      rw [neg_fderiv_spatialKer_sub hr z.1 y (single j 1), hy1, hy2]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [hgy] with y hy2
      rw [neg_fderiv_spatialKer_sub hr z.1 y (single j 1), hy2]
  rw [hcomm_eq 0, hcomm_eq 1]

lemma aestronglyMeasurable_sum_spatialComm {R r : ℝ} (hR₃ : R < 3 / 4)
    (hr : 0 < r) (hrR : r < 3 / 4 - R) {v : Spacetime3 → Vec3} {g : Spacetime3 → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hg_mem : MemLp g 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hv_slice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hg_slice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ g (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    AEStronglyMeasurable (fun z : Spacetime3 ↦
      |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0) (fun y ↦ g (y, z.2)) z.1 +
       spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1) (fun y ↦ g (y, z.2)) z.1|)
      ((volume.restrict (euclidBall 0 R)).prod
        (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0))) :=
  continuous_abs.comp_aestronglyMeasurable
    (aestronglyMeasurable_sum_spatialComm_raw hR₃ hr hrR hv_meas hg_mem hv_slice hg_slice)

lemma setIntegral_abs_sum_spatialComm_slice_le {R r : ℝ} (_hR : 0 < R) (hR₃ : R < 3 / 4)
    (hr : 0 < r) (hrR : r < 3 / 4 - R)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} {g : Vec3 → ℝ}
    (hw : HasWeakVelGradOn (euclidBall 0 (3 / 4)) w G)
    (hw_mem : MemLp w 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hG_mem : ∀ i j : Fin 3,
      MemLp (fun x ↦ G x i j) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hg : MemLp g 2 (volume.restrict (euclidBall 0 (3 / 4)))) :
    IntegrableOn (fun x ↦
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ w y 0) g x +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ w y 1) g x|)
      (euclidBall 0 R) volume ∧
    ∫ x in euclidBall 0 R,
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ w y 0) g x +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ w y 1) g x| ≤
      volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
        ((∫ x in euclidBall 0 (3 / 4), velGradNormSq (G x)) +
          ∫ x in euclidBall 0 (3 / 4), ‖g x‖ ^ 2) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let B_R : Set Vec3 := euclidBall 0 R
  have hB₃_open : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  have hB₃_meas : MeasurableSet B₃ := hB₃_open.measurableSet
  have hB_R_meas : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB₃_fin : IsFiniteMeasure (volume.restrict B₃) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤
    rw [euclidBall_def]; exact measure_ball_lt_top⟩
  have hB_R_sub_B₃ : B_R ⊆ B₃ := euclidBall_subset_three_quarters hR₃
  have hC₀_nn : 0 ≤ volume.real (ball (0 : Vec3) 1) * spatialKerGradBound :=
    mul_nonneg measureReal_nonneg spatialKerGradBound_nonneg
  have hm_w (j : Fin 3) :
      IntegrableOn (fun x ↦ spatialComm B₃ hr j (fun y ↦ w y j) g x) B_R volume :=
    integrableOn_spatialComm_memLp hR₃ hr j ((memLp_piLp_iff.mp hw_mem) j) hg
  have hint_lhs : IntegrableOn (fun x ↦
      |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x + spatialComm B₃ hr 1 (fun y ↦ w y 1) g x|)
      B_R volume := ((hm_w 0).add (hm_w 1)).abs
  refine ⟨hint_lhs, ?_⟩
  obtain ⟨w0, hw0_v, hw0_g⟩ := w1p_of_hasWeakVelGradOn hw hw_mem hG_mem 0
  obtain ⟨w1, hw1_v, hw1_g⟩ := w1p_of_hasWeakVelGradOn hw hw_mem hG_mem 1
  have hc0 := spatialComm_ae_eq_of_ae_eq hB₃_meas hr 0 hw0_v.symm hB_R_sub_B₃ (g := g)
  have hc1 := spatialComm_ae_eq_of_ae_eq hB₃_meas hr 1 hw1_v.symm hB_R_sub_B₃ (g := g)
  have hbd0 := setIntegral_abs_spatialComm_le hr hrR 0 w0 hg
  have hbd1 := setIntegral_abs_spatialComm_le hr hrR 1 w1 hg
  have hi_le (j : Fin 3) (wj : TauCeti.W1p volume ⟨B₃, hB₃_open⟩ 2) :
      IntegrableOn (fun x ↦ |spatialComm B₃ hr j (TauCeti.W1p.value wj) g x|) B_R volume :=
    (integrableOn_spatialComm_memLp hR₃ hr j (Lp.memLp (TauCeti.W1p.value wj)) hg).abs
  have htri_int : ∫ x in B_R,
      |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x + spatialComm B₃ hr 1 (fun y ↦ w y 1) g x| ≤
      (∫ x in B_R, |spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x|) +
      (∫ x in B_R, |spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x|) := by
    have hle_ae : (fun x ↦ |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x +
          spatialComm B₃ hr 1 (fun y ↦ w y 1) g x|) ≤ᵐ[volume.restrict B_R] fun x ↦
        |spatialComm B₃ hr 0 (TauCeti.W1p.value w0) g x| +
        |spatialComm B₃ hr 1 (TauCeti.W1p.value w1) g x| := by
      filter_upwards [hc0, hc1] with x hx0 hx1
      rw [hx0, hx1]
      exact abs_add_le _ _
    rw [← integral_add (hi_le 0 w0) (hi_le 1 w1)]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((hi_le 0 w0).add (hi_le 1 w1)) hle_ae
  have hgrad_norm_sq (i : Fin 3) (wi : TauCeti.W1p volume ⟨B₃, hB₃_open⟩ 2)
      (hwi_g : (TauCeti.W1p.gradient wi : Vec3 → Vec3) =ᵐ[volume.restrict B₃]
        fun x ↦ WithLp.toLp 2 (G x i)) :
      ‖TauCeti.W1p.gradient wi‖ ^ 2 = ∫ x in B₃, ∑ k : Fin 3, G x i k ^ 2 := by
    have hmem := Lp.memLp (TauCeti.W1p.gradient wi)
    have hsq := Lp.norm_def (TauCeti.W1p.gradient wi)
    have heLp := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [heLp, ENNReal.toReal_ofReal (by positivity)] at hsq
    simp only [ENNReal.toReal_ofNat, inv_eq_one_div] at hsq
    change ‖TauCeti.W1p.gradient wi‖ =
      (∫ x in B₃, ‖(TauCeti.W1p.gradient wi : Vec3 → Vec3) x‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) at hsq
    have hnn : 0 ≤ ∫ x in B₃, ‖(TauCeti.W1p.gradient wi : Vec3 → Vec3) x‖ ^ (2 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc ‖TauCeti.W1p.gradient wi‖ ^ 2
        = ((∫ x in B₃, ‖(TauCeti.W1p.gradient wi : Vec3 → Vec3) x‖ ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) ^ (2 : ℕ) := by rw [hsq]
      _ = (∫ x in B₃, ‖(TauCeti.W1p.gradient wi : Vec3 → Vec3) x‖ ^ (2 : ℝ)) ^
            ((1 / 2 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      _ = ∫ x in B₃, ‖(TauCeti.W1p.gradient wi : Vec3 → Vec3) x‖ ^ (2 : ℝ) := by
          norm_num
      _ = ∫ x in B₃, ∑ k : Fin 3, G x i k ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hwi_g] with x hx
          rw [hx, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
            EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
  have hg_norm_sq : ‖hg.toLp g‖ ^ 2 = ∫ x in B₃, ‖g x‖ ^ 2 := by
    have hsq := Lp.norm_toLp g hg
    have heLp := hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [heLp, ENNReal.toReal_ofReal (by positivity)] at hsq
    simp only [ENNReal.toReal_ofNat, inv_eq_one_div] at hsq
    have hnn : 0 ≤ ∫ x in B₃, ‖g x‖ ^ (2 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc ‖hg.toLp g‖ ^ 2
        = ((∫ x in B₃, ‖g x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by rw [hsq]
      _ = (∫ x in B₃, ‖g x‖ ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      _ = ∫ x in B₃, ‖g x‖ ^ 2 := by norm_num
  have hint_vel : (∫ x in B₃, ∑ k : Fin 3, G x 0 k ^ 2) +
      (∫ x in B₃, ∑ k : Fin 3, G x 1 k ^ 2) ≤ ∫ x in B₃, velGradNormSq (G x) := by
    have hiH (i : Fin 3) :
        IntegrableOn (fun x ↦ ∑ k : Fin 3, G x i k ^ 2) B₃ volume := by
      have hk (k : Fin 3) : IntegrableOn (fun x ↦ G x i k ^ 2) B₃ volume := by
        change IntegrableOn (fun x ↦ G x i k ^ 2) (euclidBall 0 (3 / 4)) volume
        simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using (hG_mem i k).integrable_sq
      simp only [Fin.sum_univ_three]
      exact ((hk 0).add (hk 1)).add (hk 2)
    rw [← integral_add (hiH 0) (hiH 1)]
    have hiH_all : IntegrableOn (fun x ↦ velGradNormSq (G x)) B₃ volume := by
      have heq : (fun x ↦ velGradNormSq (G x)) = fun x ↦
          (∑ k : Fin 3, G x 0 k ^ 2) + (∑ k : Fin 3, G x 1 k ^ 2) +
            (∑ k : Fin 3, G x 2 k ^ 2) := funext fun x ↦ by
        simp [velGradNormSq_apply, Fin.sum_univ_three]
      rw [heq]
      exact ((hiH 0).add (hiH 1)).add (hiH 2)
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hiH_all (Eventually.of_forall fun x ↦ ?_)
    simp only [velGradNormSq_apply, Fin.sum_univ_three]
    linarith [sq_nonneg (G x 2 0), sq_nonneg (G x 2 1), sq_nonneg (G x 2 2)]
  have hprod_le : (‖TauCeti.W1p.gradient w0‖ + ‖TauCeti.W1p.gradient w1‖) *
        ‖hg.toLp g‖ ≤
      ‖TauCeti.W1p.gradient w0‖ ^ 2 + ‖TauCeti.W1p.gradient w1‖ ^ 2 +
        ‖hg.toLp g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖TauCeti.W1p.gradient w0‖ - ‖hg.toLp g‖),
      sq_nonneg (‖TauCeti.W1p.gradient w1‖ - ‖hg.toLp g‖), sq_nonneg ‖hg.toLp g‖]
  calc ∫ x in B_R, |spatialComm B₃ hr 0 (fun y ↦ w y 0) g x +
        spatialComm B₃ hr 1 (fun y ↦ w y 1) g x|
      ≤ (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound) *
            ‖TauCeti.W1p.gradient w0‖ * ‖hg.toLp g‖ +
          (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound) *
            ‖TauCeti.W1p.gradient w1‖ * ‖hg.toLp g‖ :=
        htri_int.trans (add_le_add hbd0 hbd1)
    _ = (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound) *
          ((‖TauCeti.W1p.gradient w0‖ + ‖TauCeti.W1p.gradient w1‖) *
            ‖hg.toLp g‖) := by ring
    _ ≤ (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound) *
          (‖TauCeti.W1p.gradient w0‖ ^ 2 + ‖TauCeti.W1p.gradient w1‖ ^ 2 +
            ‖hg.toLp g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le hC₀_nn
    _ = (volume.real (ball (0 : Vec3) 1) * spatialKerGradBound) *
          ((∫ x in B₃, ∑ k : Fin 3, G x 0 k ^ 2) +
            (∫ x in B₃, ∑ k : Fin 3, G x 1 k ^ 2) +
            ∫ x in B₃, ‖g x‖ ^ 2) := by
        rw [hgrad_norm_sq 0 w0 hw0_g, hgrad_norm_sq 1 w1 hw1_g, hg_norm_sq]
    _ ≤ volume.real (ball (0 : Vec3) 1) * spatialKerGradBound *
          ((∫ x in B₃, velGradNormSq (G x)) + ∫ x in B₃, ‖g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hint_vel _) hC₀_nn

lemma slice_prod_memLp {H : Spacetime3 → VelGrad3} {g : Spacetime3 → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hg_mem : MemLp g 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4)))) :
    Integrable (fun t ↦ (∫ x in euclidBall 0 (3 / 4), velGradNormSq (H (x, t))) +
        ∫ x in euclidBall 0 (3 / 4), ‖g (x, t)‖ ^ 2)
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ g (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4)))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0), ∀ i j : Fin 3,
      MemLp (fun x ↦ H (x, t) i j) 2 (volume.restrict (euclidBall 0 (3 / 4)))) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hg_sq_int : Integrable (fun z : Spacetime3 ↦ g z ^ 2)
      ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rw [← hprod₃]
    exact hg_mem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hH_prod : Integrable (fun z : Spacetime3 ↦ velGradNormSq (H z))
      ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rwa [← hprod₃]
  let g' := (hprod₃ ▸ hg_mem.aestronglyMeasurable).mk g
  have hgg' : g =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] g' :=
    (hprod₃ ▸ hg_mem.aestronglyMeasurable).ae_eq_mk
  have hgg'_slice : ∀ᵐ t ∂volume.restrict I₃,
      ∀ᵐ y ∂volume.restrict B₃, g (y, t) = g' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hgg')
  let H' := (hprod₃ ▸ hH_meas).mk H
  have hHH' : H =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] H' :=
    (hprod₃ ▸ hH_meas).ae_eq_mk
  have hHH'_slice : ∀ᵐ t ∂volume.restrict I₃,
      ∀ᵐ y ∂volume.restrict B₃, H (y, t) = H' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hHH')
  have hg_slice_int := ((integrable_prod_iff' hg_sq_int.aestronglyMeasurable).mp hg_sq_int).1
  have hH_slice_int := ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).1
  have hg_slice_mem : ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ g (x, t)) 2 (volume.restrict B₃) := by
    filter_upwards [hg_slice_int, hgg'_slice] with t hst ht_ae
    have hm : AEStronglyMeasurable (fun x ↦ g (x, t)) (volume.restrict B₃) :=
      ((hprod₃ ▸ hg_mem.aestronglyMeasurable).stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm ht_ae)
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    have he := hst.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.norm_eq_abs, eNorm_pow, Real.rpow_two] using he
  have hH_slice_mem : ∀ᵐ t ∂volume.restrict I₃, ∀ i j : Fin 3,
      MemLp (fun x ↦ H (x, t) i j) 2 (volume.restrict B₃) := by
    filter_upwards [hH_slice_int, hHH'_slice] with t hst ht_ae
    intro i j
    have hm_H : AEStronglyMeasurable (fun x ↦ H (x, t)) (volume.restrict B₃) :=
      ((hprod₃ ▸ hH_meas).stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm ht_ae)
    have hm_ij : AEStronglyMeasurable (fun x ↦ H (x, t) i j) (volume.restrict B₃) :=
      ((continuous_apply j : Continuous (fun v : Fin 3 → ℝ ↦ v j)).comp
        (continuous_apply i :
          Continuous (fun M : Fin 3 → Fin 3 → ℝ ↦ M i))).comp_aestronglyMeasurable hm_H
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm_ij]
    have hle : Integrable (fun x ↦ ‖H (x, t) i j‖ ^ 2) (volume.restrict B₃) := by
      refine hst.mono' ((hm_ij.norm.pow 2)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, velGradNormSq_apply]
      have h1 : (H (x, t) i j) ^ 2 ≤ ∑ k : Fin 3, (H (x, t) i k) ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum
        (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have he := hle.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.norm_eq_abs, eNorm_pow, Real.rpow_two] using he
  have hint_sum : Integrable
      (fun t ↦ (∫ x in B₃, velGradNormSq (H (x, t))) + ∫ x in B₃, ‖g (x, t)‖ ^ 2)
      (volume.restrict I₃) := by
    have h1 : Integrable (fun t ↦ ∫ x in B₃, velGradNormSq (H (x, t)))
        (volume.restrict I₃) := by
      have h1' := ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).2
      refine h1'.congr (Eventually.of_forall fun t ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      exact Real.norm_of_nonneg (velGradNormSq_nonneg _)
    have h2 : Integrable (fun t ↦ ∫ x in B₃, ‖g (x, t)‖ ^ 2) (volume.restrict I₃) := by
      have h2' := ((integrable_prod_iff' hg_sq_int.aestronglyMeasurable).mp hg_sq_int).2
      refine h2'.congr (Eventually.of_forall fun t ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    exact h1.add h2
  exact ⟨hint_sum, hg_slice_mem, hH_slice_mem⟩

/-- Spacetime $L^1(B_R \times I_3)$ convergence to zero of the div-free zero-component
commutator. -/
theorem tendsto_setIntegral_prod_abs_sum_spatialComm_zero {R : ℝ} (hR : 0 < R) (hR₃ : R < 3 / 4)
    {v : Spacetime3 → Vec3} {H : Spacetime3 → VelGrad3} {g : Spacetime3 → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) ∧
      (fun x ↦ v (x, t) 2) =ᵐ[volume.restrict (euclidBall 0 (3 / 4))] 0)
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hg_mem : MemLp g 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4)))) :
    Tendsto (fun r : ℝ ↦ ∫ z in euclidBall 0 R ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0,
        |(if hr : 0 < r then
            spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ g (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ g (y, z.2)) z.1
          else 0)|)
      (𝓝[>] 0) (nhds 0) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let B_R : Set Vec3 := euclidBall 0 R
  have hprodR : (volume : Measure Spacetime3).restrict (B_R ×ˢ I₃) =
      (volume.restrict B_R).prod (volume.restrict I₃) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  obtain ⟨hint_sum, hg_slice_mem, hH_slice_mem⟩ := slice_prod_memLp hH_meas hH_int hg_mem
  have hslice_all : ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict B₃) ∧
      HasWeakVelGradOn B₃ (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn B₃ (fun x ↦ v (x, t)) ∧
      (fun x ↦ v (x, t) 2) =ᵐ[volume.restrict B₃] 0 ∧
      MemLp (fun x ↦ g (x, t)) 2 (volume.restrict B₃) ∧
      (∀ i j : Fin 3, MemLp (fun x ↦ H (x, t) i j) 2 (volume.restrict B₃)) := by
    filter_upwards [hslice, hg_slice_mem, hH_slice_mem] with t ⟨h1, h2, h3, h4⟩ hg_t hH_t
    exact ⟨h1, h2, h3, h4, hg_t, hH_t⟩
  let C₀ : ℝ := volume.real (ball (0 : Vec3) 1) * spatialKerGradBound
  let bound : ℝ → ℝ := fun t ↦
    C₀ * ((∫ x in B₃, velGradNormSq (H (x, t))) + ∫ x in B₃, ‖g (x, t)‖ ^ 2)
  have hbound_int : Integrable bound (volume.restrict I₃) := hint_sum.const_mul C₀
  let F : ℝ → Spacetime3 → ℝ := fun r z ↦
    |(if hr : 0 < r then
        spatialComm B₃ hr 0 (fun y ↦ v (y, z.2) 0) (fun y ↦ g (y, z.2)) z.1 +
        spatialComm B₃ hr 1 (fun y ↦ v (y, z.2) 1) (fun y ↦ g (y, z.2)) z.1
      else 0)|
  have hF_meas (r : ℝ) (hr : 0 < r) (hrR : r < 3 / 4 - R) :
      AEStronglyMeasurable (F r) ((volume.restrict B_R).prod (volume.restrict I₃)) := by
    have hm := aestronglyMeasurable_sum_spatialComm hR₃ hr hrR hv_meas hg_mem
      (hslice.mono fun _ ht ↦ ht.1) hg_slice_mem
    refine hm.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F, B₃]; simp [hr]
  have houter_meas (r : ℝ) (hr : 0 < r) (hrR : r < 3 / 4 - R) :
      AEStronglyMeasurable (fun t ↦ ∫ x in B_R, F r (x, t)) (volume.restrict I₃) :=
    (hF_meas r hr hrR).prod_swap.integral_prod_right'
  have hslice_all_r (r : ℝ) (hr : 0 < r) (hrR : r < 3 / 4 - R) :
      ∀ᵐ t ∂volume.restrict I₃, Integrable (fun x ↦ F r (x, t)) (volume.restrict B_R) ∧
        ∫ x in B_R, F r (x, t) ≤ bound t := by
    filter_upwards [hslice_all] with t ⟨hv_m, hw, _, _, hg_m, hH_t⟩
    obtain ⟨hi, hbd⟩ :=
      setIntegral_abs_sum_spatialComm_slice_le hR hR₃ hr hrR hw hv_m hH_t hg_m
    refine ⟨?_, ?_⟩
    · refine hi.congr_fun_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F, B₃]; simp [hr]
    · calc ∫ x in B_R, F r (x, t)
          = ∫ x in B_R, |spatialComm B₃ hr 0 (fun y ↦ v (y, t) 0) (fun y ↦ g (y, t)) x +
              spatialComm B₃ hr 1 (fun y ↦ v (y, t) 1) (fun y ↦ g (y, t)) x| := by
            refine setIntegral_congr_fun (isOpen_euclidBall 0 R).measurableSet fun x _ ↦ ?_
            dsimp only [F]; simp [hr]
        _ ≤ bound t := hbd
  have hint_prod (r : ℝ) (hr : 0 < r) (hrR : r < 3 / 4 - R) :
      Integrable (F r) ((volume.restrict B_R).prod (volume.restrict I₃)) := by
    refine (integrable_prod_iff' (hF_meas r hr hrR)).mpr
      ⟨(hslice_all_r r hr hrR).mono fun _ h ↦ h.1, ?_⟩
    have hm_norm : AEStronglyMeasurable (fun t ↦ ∫ x in B_R, ‖F r (x, t)‖)
        (volume.restrict I₃) := by
      refine (houter_meas r hr hrR).congr (Eventually.of_forall fun t ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]; rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine hbound_int.mono' hm_norm ?_
    filter_upwards [hslice_all_r r hr hrR] with t ⟨_, ht⟩
    have hnn : 0 ≤ ∫ x in B_R, ‖F r (x, t)‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have heq : ∫ x in B_R, ‖F r (x, t)‖ = ∫ x in B_R, F r (x, t) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]; rw [Real.norm_of_nonneg (abs_nonneg _)]
    rwa [heq]
  have hpt : ∀ᵐ t ∂volume.restrict I₃,
      Tendsto (fun r : ℝ ↦ ∫ x in B_R, F r (x, t)) (𝓝[>] 0) (nhds 0) := by
    filter_upwards [hslice_all] with t ⟨hv_m, hw, hdiv, hw2, hg_m, hH_t⟩
    have hlim := tendsto_setIntegral_abs_sum_spatialComm_zero hR hR₃ hw hdiv hv_m hH_t hw2 hg_m
    simpa only [F, B_R] using hlim
  have hlim_outer : Tendsto (fun r : ℝ ↦ ∫ t in I₃, ∫ x in B_R, F r (x, t))
      (𝓝[>] 0) (nhds 0) := by
    have hzero : ∫ _ in I₃, (0 : ℝ) = 0 := by simp
    conv_rhs => rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int hpt
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hR₃)] with r ⟨hr, hrR⟩
      exact houter_meas r hr hrR
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hR₃)] with r ⟨hr, hrR⟩
      filter_upwards [hslice_all_r r hr hrR] with t ⟨_, ht⟩
      have hnn : 0 ≤ ∫ x in B_R, F r (x, t) := integral_nonneg fun _ ↦ abs_nonneg _
      rwa [Real.norm_of_nonneg hnn]
  refine hlim_outer.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hR₃)] with r ⟨hr, hrR⟩
  rw [hprodR, integral_prod_symm _ (hint_prod r hr hrR)]

@[simp]
lemma spatialComm_zero_right {r : ℝ} (hr : 0 < r) (j : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    spatialComm (euclidBall 0 (3 / 4)) hr j f 0 x = 0 := by
  have h0 : spatialMollifyOn (euclidBall 0 (3 / 4)) hr (fun _ ↦ (0 : ℝ)) = 0 := by
    ext y
    rw [spatialMollifyOn_eq_integral (isOpen_euclidBall 0 (3 / 4)).measurableSet hr]
    simp
  have h0' : spatialMollifyOn (euclidBall 0 (3 / 4)) hr (0 : Vec3 → ℝ) = 0 := h0
  simp [spatialComm_def, h0, h0']

end IncompressibleNavierStokes

end
