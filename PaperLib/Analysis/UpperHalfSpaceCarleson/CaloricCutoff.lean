module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.DyadicTail
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Spaces

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Parabolic Cutoff Representation and Interior `L²` Cylinder Bounds

This module establishes the parabolic cutoff integral representation and the unconditional
parabolic cylinder `L²`-to-`L^∞` and spatial gradient `L²` bounds on slabs and on the open upper
half-space (`\label{lem:uhc-caloric-interior}`(i)).

## Main declarations

* `MeasureTheory.IsCaloricOnSlab`: caloric functions on finite-horizon slabs `E × (0, T)`.
* `MeasureTheory.caloric_interior_l2_bound_on_slab`,
  `MeasureTheory.caloric_interior_l2_bound`,
  `MeasureTheory.caloric_interior_grad_l2_bound`: unconditional parabolic interior `L²` bounds.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Parabolic Slabs, Cutoff Representation, and Interior Regularity -/

section SlabAndInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isOpen_slabSet (T : ℝ) :
    IsOpen {z : WithLp 2 (E × ℝ) | 0 < z.snd ∧ z.snd < T} :=
  (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).inter
    (isOpen_lt (WithLp.sndL 2 ℝ E ℝ).continuous continuous_const)

private def stdTimeCutoff (τ : ℝ) : ℝ := Real.smoothTransition ((τ + 1) * (4 / 3))

private def scaledTimeCutoff (t₀ ρ s : ℝ) : ℝ := stdTimeCutoff ((s - t₀) / ρ ^ 2)

private def stdSpatialBump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def scaledSpatialCutoff (x₀ : E) (ρ : ℝ) (y : E) : ℝ :=
  (stdSpatialBump (E := E)) (ρ⁻¹ • (y - x₀))

private lemma contDiff_stdTimeCutoff {k : ℕ∞} : ContDiff ℝ k stdTimeCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).mul contDiff_const)

private lemma contDiff_scaledTimeCutoff (t₀ ρ : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (scaledTimeCutoff t₀ ρ) :=
  contDiff_stdTimeCutoff.comp ((contDiff_id.sub contDiff_const).div_const (ρ ^ 2))

private lemma contDiff_scaledSpatialCutoff (x₀ : E) (ρ : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (scaledSpatialCutoff x₀ ρ) :=
  (stdSpatialBump (E := E)).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

private lemma deriv_stdTimeCutoff_zero_of_gt {τ : ℝ} (hτ : -(1 / 4 : ℝ) < τ) :
    deriv stdTimeCutoff τ = 0 := by
  have hev : stdTimeCutoff =ᶠ[𝓝 τ] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds hτ)
    fun _ hs ↦ Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hs])
  rw [hev.deriv_eq, deriv_const]

private lemma hasDerivAt_scaledTimeCutoff (t₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    HasDerivAt (scaledTimeCutoff t₀ ρ)
      (ρ ^ (-2 : ℝ) * deriv stdTimeCutoff ((s - t₀) / ρ ^ 2)) s := by
  refine (((contDiff_stdTimeCutoff (k := 1)).differentiable one_ne_zero _).hasDerivAt.comp s
    (((hasDerivAt_id s).sub_const t₀).div_const (ρ ^ 2))).congr_deriv ?_
  rw [show ρ ^ (-2 : ℝ) = (ρ ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ.le, Real.rpow_natCast]]
  simp only [id_eq, one_div]; ring

private lemma scaledSpatialCutoff_zero_of_le (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {y : E}
    (hy : ρ ≤ ‖y - x₀‖) : scaledSpatialCutoff x₀ ρ y = 0 := by
  refine (stdSpatialBump (E := E)).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
  exact (le_inv_mul_iff₀ hρ).mpr (by change ρ * (1 : ℝ) ≤ ‖y - x₀‖; linarith)

private lemma scaledSpatialCutoff_one_of_le (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {y : E}
    (hy : ‖y - x₀‖ ≤ ρ / 2) : scaledSpatialCutoff x₀ ρ y = 1 := by
  refine (stdSpatialBump (E := E)).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
  exact (inv_mul_le_iff₀ hρ).mpr (by change ‖y - x₀‖ ≤ ρ * (1 / 2 : ℝ); linarith)

private lemma continuousOn_heatKernel_prod {S : Set (ℝ × E)} {t₀ : ℝ} (z : E)
    (hpos : ∀ p ∈ S, 0 < t₀ - p.1) :
    ContinuousOn (fun p : ℝ × E ↦ TauCeti.heatKernel (t₀ - p.1) (z - p.2)) S := by
  have hsub : ContinuousOn (fun p : ℝ × E ↦ t₀ - p.1) S := continuousOn_const.sub continuousOn_fst
  rw [show (fun p : ℝ × E ↦ TauCeti.heatKernel (t₀ - p.1) (z - p.2)) = fun p ↦
    (4 * Real.pi * (t₀ - p.1)) ^ (-(finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖z - p.2‖ ^ 2 / (4 * (t₀ - p.1))) from funext fun _ ↦ TauCeti.heatKernel_apply _ _]
  exact ((continuousOn_const.mul hsub).rpow_const fun p hp ↦
      Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hpos p hp)).ne').mul
    (Real.continuous_exp.comp_continuousOn ((((continuousOn_const.sub continuousOn_snd
      ).norm.pow 2).neg).div (continuousOn_const.mul hsub)
      fun p hp ↦ (mul_pos (by norm_num) (hpos p hp)).ne'))

private lemma exists_offdiag_heatKernel_deriv_bound (k : ℕ) :
    ∃ B > 0, ∀ (τ r : ℝ), 0 < τ → 0 < r → ∀ (z : E),
      (r / 4 ≤ ‖z‖ ∨ r ^ 2 / 8 ≤ τ) →
      ‖iteratedFDeriv ℝ k (TauCeti.heatKernel τ : E → ℝ) z‖ ≤
        B * r ^ (-((finrank ℝ E : ℝ) + k)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hnk_nn : 0 ≤ n + (k : ℝ) := by positivity
  obtain ⟨C₁, _, hwt⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := E) k (α := n + k) hnk_nn
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) k
  set B₁ : ℝ := C₁ * (16 * Real.pi) ^ (-(n / 2)) * 4 ^ (n + k)
  set B₂ : ℝ := (max C₂ 0 + 1) * 8 ^ ((n + k) / 2)
  refine ⟨max B₁ B₂, by positivity, fun τ r hτ hr z hcase ↦ ?_⟩
  rcases hcase with hz | hτ_ge
  · have hK4 : TauCeti.heatKernel (4 * τ) z ≤ (16 * Real.pi) ^ (-(n / 2)) * τ ^ (-(n / 2)) :=
      (TauCeti.heatKernel_le (by positivity) z).trans_eq <| by
        rw [show 4 * Real.pi * (4 * τ) = (16 * Real.pi) * τ by ring,
          Real.mul_rpow (by positivity) hτ.le, neg_div]
    have hprod : ‖iteratedFDeriv ℝ k (TauCeti.heatKernel τ : E → ℝ) z‖ * ‖z‖ ^ (n + k) ≤
        C₁ * (16 * Real.pi) ^ (-(n / 2)) :=
      (hwt τ hτ z).trans <| by
        calc C₁ * τ ^ ((n + k - k) / 2) * TauCeti.heatKernel (4 * τ) z
          _ ≤ C₁ * τ ^ (n / 2) * ((16 * Real.pi) ^ (-(n / 2)) * τ ^ (-(n / 2))) := by
              rw [add_sub_cancel_right]; gcongr
          _ = C₁ * (16 * Real.pi) ^ (-(n / 2)) * (τ ^ (n / 2) * τ ^ (-(n / 2))) := by ring
          _ = C₁ * (16 * Real.pi) ^ (-(n / 2)) := by
              rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, mul_one]
    have hzp : 0 < ‖z‖ ^ (n + k) := Real.rpow_pos_of_pos (by linarith) _
    have hle : ‖iteratedFDeriv ℝ k (TauCeti.heatKernel τ : E → ℝ) z‖ ≤ B₁ * r ^ (-(n + k)) := by
      rw [← mul_le_mul_iff_left₀ hzp]
      calc _ ≤ C₁ * (16 * Real.pi) ^ (-(n / 2)) := hprod
        _ = B₁ * r ^ (-(n + k)) * (r / 4) ^ (n + k) := by
            dsimp only [B₁]; rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg hr.le]
            field_simp [(Real.rpow_pos_of_pos hr _).ne',
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (n + k)).ne']
        _ ≤ B₁ * r ^ (-(n + k)) * ‖z‖ ^ (n + k) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hz hnk_nn) (by positivity)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hexp : Real.exp (-‖z‖ ^ 2 / (8 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hτp : τ ^ (-(n + k) / 2) ≤ 8 ^ ((n + k) / 2) * r ^ (-(n + k)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hτ_ge (by linarith)).trans_eq <| by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * (-(n + k) / 2) = -(n + k) by
            push_cast; ring,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_div, neg_neg, mul_comm]
    calc ‖iteratedFDeriv ℝ k (TauCeti.heatKernel τ : E → ℝ) z‖
      _ ≤ (max C₂ 0 + 1) * τ ^ (-(n + k) / 2) * 1 :=
          (hC₂ τ hτ z).trans (mul_le_mul (mul_le_mul_of_nonneg_right
            (by linarith [le_max_left C₂ 0]) (by positivity)) hexp
            (Real.exp_pos _).le (by positivity))
      _ ≤ B₂ * r ^ (-(n + k)) := by
          rw [mul_one]; dsimp only [B₂]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hτp (by positivity)
      _ ≤ max B₁ B₂ * r ^ (-(n + k)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable [FiniteDimensional ℝ E]

/-- `w : E → ℝ → ℝ` is *caloric on the slab `E × (0, T)`* if `toUpperHalfSpace w` is `C²` on
`{z | 0 < z.snd ∧ z.snd < T}` and satisfies `∂_t w = Δ_x w` there. -/
def IsCaloricOnSlab (T : ℝ) (w : E → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (toUpperHalfSpace w) {z : WithLp 2 (E × ℝ) | 0 < z.snd ∧ z.snd < T} ∧
    ∀ (x : E) {t : ℝ}, 0 < t → t < T → deriv (fun s ↦ w x s) t = Δ (fun y ↦ w y t) x

theorem isCaloricOnSlab_def (T : ℝ) (w : E → ℝ → ℝ) :
    IsCaloricOnSlab T w =
      (ContDiffOn ℝ 2 (toUpperHalfSpace w) {z : WithLp 2 (E × ℝ) | 0 < z.snd ∧ z.snd < T} ∧
        ∀ (x : E) {t : ℝ}, 0 < t → t < T → deriv (fun s ↦ w x s) t = Δ (fun y ↦ w y t) x) := rfl

@[simp, grind =] theorem isCaloricOnSlab_iff {T : ℝ} {w : E → ℝ → ℝ} :
    IsCaloricOnSlab T w ↔
      ContDiffOn ℝ 2 (toUpperHalfSpace w) {z : WithLp 2 (E × ℝ) | 0 < z.snd ∧ z.snd < T} ∧
        ∀ (x : E) {t : ℝ}, 0 < t → t < T → deriv (fun s ↦ w x s) t = Δ (fun y ↦ w y t) x :=
  Iff.rfl

/-- Every caloric function on the upper half-space is caloric on every slab `E × (0, T)`. -/
theorem IsCaloricOnUpperHalfSpace.isCaloricOnSlab {w : E → ℝ → ℝ}
    (hw : IsCaloricOnUpperHalfSpace w) (T : ℝ) : IsCaloricOnSlab T w :=
  ⟨hw.1.mono fun _ hz ↦ hz.1, fun x _ ht _ ↦ hw.2 x ht⟩

private lemma contDiff_spatial_of_slab {T : ℝ} {w : E → ℝ → ℝ} (hw : IsCaloricOnSlab T w)
    {s : ℝ} (hs : 0 < s) (hsT : s < T) : ContDiff ℝ 2 (fun y ↦ w y s) :=
  contDiff_iff_contDiffAt.mpr fun y ↦
    (hw.1.contDiffAt ((isOpen_slabSet (E := E) T).mem_nhds
      (show WithLp.toLp 2 (y, s) ∈ _ from ⟨hs, hsT⟩))).comp y
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma contDiffOn_time_of_slab {T : ℝ} {w : E → ℝ → ℝ} (hw : IsCaloricOnSlab T w) (y : E) :
    ContDiffOn ℝ 2 (fun s ↦ w y s) (Ioo 0 T) :=
  hw.1.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hs ↦ hs

private lemma hasFDerivAt_heatKernel {τ : ℝ} (hτ : 0 < τ) (z : E) :
    HasFDerivAt (TauCeti.heatKernel τ : E → ℝ)
      ((-(2 * τ)⁻¹ * TauCeti.heatKernel τ z) • InnerProductSpace.toDual ℝ E z) z := by
  have hnsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • InnerProductSpace.toDual ℝ E z) z :=
    ((((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_of_eventuallyEq
      (.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)).congr_fderiv
      (by ext v; simp [real_inner_comm, two_mul]))
  have harg : HasFDerivAt (fun w : E ↦ -‖w‖ ^ 2 / (4 * τ))
      ((-(2 * τ)⁻¹) • InnerProductSpace.toDual ℝ E z) z :=
    ((hnsq.const_mul (-(4 * τ)⁻¹)).congr_of_eventuallyEq (.of_forall fun _ ↦ by ring)
      ).congr_fderiv (by ext v; simp; field_simp; ring)
  exact ((((Real.hasDerivAt_exp (-‖z‖ ^ 2 / (4 * τ))).comp_hasFDerivAt z harg).const_mul
    ((4 * Real.pi * τ) ^ (-(finrank ℝ E : ℝ) / 2))).congr_of_eventuallyEq
    (.of_forall fun w ↦ TauCeti.heatKernel_apply τ w)).congr_fderiv
    (by ext v; rw [TauCeti.heatKernel_apply]; simp; ring)

private lemma hasCompactSupport_scaledSpatialCutoff (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (scaledSpatialCutoff x₀ ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) fun y hy ↦ ?_
  have hmem : ρ⁻¹ • (y - x₀) ∈ ball (0 : E) 1 := by
    have h0 : ρ⁻¹ • (y - x₀) ∈ Function.support (stdSpatialBump (E := E)) := hy
    rwa [(stdSpatialBump (E := E)).support_eq] at h0
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
    inv_mul_lt_iff₀ hρ, mul_one] at hmem
  exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hmem.le)

private def parabolicCutoffKernel (x₀ : E) (t₀ ρ : ℝ) (x : E) (y : E) (s : ℝ) : ℝ :=
  (scaledSpatialCutoff x₀ ρ y * deriv (scaledTimeCutoff t₀ ρ) s +
      scaledTimeCutoff t₀ ρ s * Δ (scaledSpatialCutoff x₀ ρ) y) *
    TauCeti.heatKernel (t₀ - s) (x - y) -
  2 * scaledTimeCutoff t₀ ρ s *
    fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) (gradient (scaledSpatialCutoff x₀ ρ) y)

private lemma parabolicCutoffKernel_zero_inner {x₀ : E} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (x : E) {y : E} {s : ℝ} (hy : ‖y - x₀‖ < ρ / 2) (hs : t₀ - ρ ^ 2 / 4 < s) :
    parabolicCutoffKernel x₀ t₀ ρ x y s = 0 := by
  have hη1 : scaledSpatialCutoff x₀ ρ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])) fun _ hz ↦
      scaledSpatialCutoff_one_of_le x₀ hρ (by rw [mem_ball, dist_eq_norm] at hz; exact hz.le)
  have hg : gradient (scaledSpatialCutoff x₀ ρ) y = 0 := by
    rw [gradient, hη1.fderiv_eq, fderiv_const_apply, map_zero]
  have hΔ : Δ (scaledSpatialCutoff x₀ ρ) y = 0 := by
    rw [(laplacian_congr_nhds hη1).eq_of_nhds, laplacian_const]; rfl
  have hχ' : deriv (scaledTimeCutoff t₀ ρ) s = 0 := by
    rw [(hasDerivAt_scaledTimeCutoff t₀ hρ s).deriv,
      deriv_stdTimeCutoff_zero_of_gt (by rw [lt_div_iff₀ (by positivity : 0 < ρ ^ 2)]; linarith),
      mul_zero]
  simp [parabolicCutoffKernel, hg, hΔ, hχ']

private lemma parabolicCutoffKernel_zero_outer {x₀ : E} {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (x : E) {y : E} (hy : ρ < ‖y - x₀‖) (s : ℝ) :
    parabolicCutoffKernel x₀ t₀ ρ x y s = 0 := by
  have hη0 : scaledSpatialCutoff x₀ ρ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      ).mem_nhds hy) fun _ hz ↦ scaledSpatialCutoff_zero_of_le x₀ hρ hz.le
  have hg : gradient (scaledSpatialCutoff x₀ ρ) y = 0 := by
    rw [gradient, hη0.fderiv_eq, fderiv_const_apply, map_zero]
  have hΔ : Δ (scaledSpatialCutoff x₀ ρ) y = 0 := by
    rw [(laplacian_congr_nhds hη0).eq_of_nhds, laplacian_const]; rfl
  simp [parabolicCutoffKernel, hη0.self_of_nhds, hg, hΔ]

private lemma exists_parabolicCutoffKernel_bounds :
    ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ (x₀ : E) (t₀ ρ : ℝ), 0 < ρ → ∀ (x : E), ‖x - x₀‖ ≤ ρ / 4 →
        ∀ (y : E) (s : ℝ), s < t₀ →
          |parabolicCutoffKernel x₀ t₀ ρ x y s| ≤ C₀ * ρ ^ (-((finrank ℝ E : ℝ) + 2)) ∧
          DifferentiableAt ℝ (fun z ↦ parabolicCutoffKernel x₀ t₀ ρ z y s) x ∧
          ‖fderiv ℝ (fun z ↦ parabolicCutoffKernel x₀ t₀ ρ z y s) x‖ ≤
            C₁ * ρ ^ (-((finrank ℝ E : ℝ) + 3)) := by
  set n : ℝ := (finrank ℝ E : ℝ); set b : ContDiffBump (0 : E) := stdSpatialBump
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  obtain ⟨Mη1, hMη1⟩ := (hb_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨Mη2, hMη2⟩ := ((hb_cd.of_le (by simp)).continuous_laplacian
    ).bounded_above_of_compact_support b.hasCompactSupport.laplacian
  have hχ'_cs : HasCompactSupport (deriv stdTimeCutoff) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
      fun τ hτ ↦ ⟨by
        by_contra hlt; push Not at hlt
        have hev : stdTimeCutoff =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hr ↦
            Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hr])
        exact hτ (by rw [hev.deriv_eq, deriv_const]), by
        by_contra hgt; push Not at hgt; exact hτ (deriv_stdTimeCutoff_zero_of_gt (by linarith))⟩
  obtain ⟨Mχ1, hMχ1⟩ := ((contDiff_stdTimeCutoff (k := 1)).continuous_deriv le_rfl
    ).bounded_above_of_compact_support hχ'_cs
  obtain ⟨K0, _, hK0_bd⟩ := exists_offdiag_heatKernel_deriv_bound (E := E) 0
  obtain ⟨K1, _, hK1_bd⟩ := exists_offdiag_heatKernel_deriv_bound (E := E) 1
  obtain ⟨K2, _, hK2_bd⟩ := exists_offdiag_heatKernel_deriv_bound (E := E) 2
  set A1 := max Mη1 0; set A2 := max Mη2 0; set Aχ := max Mχ1 0
  set C₀ := (Aχ + A2) * K0 + 2 * A1 * K1 + 1; set C₁ := (Aχ + A2) * K1 + 2 * A1 * K2 + 1
  refine ⟨C₀, by positivity, C₁, by positivity, fun x₀ t₀ ρ hρ x hx y s hst ↦ ?_⟩
  have hts : 0 < t₀ - s := sub_pos.mpr hst
  by_cases hinner : ‖y - x₀‖ < ρ / 2 ∧ t₀ - ρ ^ 2 / 4 < s
  · have hzero : (fun z ↦ parabolicCutoffKernel x₀ t₀ ρ z y s) = fun _ ↦ (0 : ℝ) :=
      funext fun z ↦ parabolicCutoffKernel_zero_inner hρ z hinner.1 hinner.2
    rw [congrFun hzero x, abs_zero, hzero, fderiv_const_apply, norm_zero]
    exact ⟨by positivity, differentiableAt_const _, by positivity⟩
  have hcase : ρ / 4 ≤ ‖x - y‖ ∨ ρ ^ 2 / 8 ≤ t₀ - s := by
    rw [not_and_or, not_lt, not_lt] at hinner
    rcases hinner with hy | hs
    · left; have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
      rw [norm_sub_rev y x] at htri; linarith
    · right; linarith
  have hη_le : |scaledSpatialCutoff x₀ ρ y| ≤ 1 := by
    change |b (ρ⁻¹ • (y - x₀))| ≤ 1; rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hχ_le : |scaledTimeCutoff t₀ ρ s| ≤ 1 := by
    simp only [scaledTimeCutoff, stdTimeCutoff]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hχ'_le : |deriv (scaledTimeCutoff t₀ ρ) s| ≤ Aχ * ρ ^ (-2 : ℝ) := by
    rw [(hasDerivAt_scaledTimeCutoff t₀ hρ s).deriv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hρ _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((show |deriv stdTimeCutoff _| ≤ Mχ1 from hMχ1 _).trans
      (le_max_left _ _)) (by positivity)
  have hgradη_le : ‖gradient (scaledSpatialCutoff x₀ ρ) y‖ ≤ A1 * ρ ^ (-1 : ℝ) := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    have hfd : HasFDerivAt (scaledSpatialCutoff x₀ ρ) (ρ⁻¹ • fderiv ℝ b (ρ⁻¹ • (y - x₀))) y :=
      (((hb_cd.differentiable (by simp)) _).hasFDerivAt.comp y
        (((hasFDerivAt_id y).sub_const x₀).const_smul ρ⁻¹)).congr_fderiv (by ext v; simp)
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, ← Real.rpow_neg_one ρ,
      mul_comm]
    exact mul_le_mul_of_nonneg_right ((hMη1 _).trans (le_max_left _ _)) (by positivity)
  have hΔη_le : |Δ (scaledSpatialCutoff x₀ ρ) y| ≤ A2 * ρ ^ (-2 : ℝ) := by
    have heq : scaledSpatialCutoff x₀ ρ = fun z ↦ (fun u ↦ (b : E → ℝ) (ρ⁻¹ • u)) (z + (-x₀)) :=
      funext fun z ↦ by simp only [scaledSpatialCutoff, b, sub_eq_add_neg]
    rw [heq, TauCeti.laplacian_comp_add_right (fun u ↦ (b : E → ℝ) (ρ⁻¹ • u)) (-x₀),
      TauCeti.laplacian_comp_smul_right]; dsimp only
    rw [smul_eq_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hρ, show (ρ⁻¹) ^ 2 = ρ ^ (-2 : ℝ) by
      rw [inv_pow, ← Real.rpow_natCast ρ 2, ← Real.rpow_neg hρ.le]; norm_num, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((show |Δ (b : E → ℝ) _| ≤ Mη2 from hMη2 _).trans (le_max_left _ _)) (by positivity)
  have hK0' : |TauCeti.heatKernel (t₀ - s) (x - y)| ≤ K0 * ρ ^ (-n) := by
    have h0 := hK0_bd (t₀ - s) ρ hts hρ (x - y) hcase
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at h0; exact h0
  have hK1' : ‖fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y)‖ ≤ K1 * ρ ^ (-(n + 1)) := by
    simpa [norm_iteratedFDeriv_one] using hK1_bd (t₀ - s) ρ hts hρ (x - y) hcase
  have hK2' : ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y)‖ ≤
      K2 * ρ ^ (-(n + 2)) := by
    simpa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] using
      hK2_bd (t₀ - s) ρ hts hρ (x - y) hcase
  set c_s := scaledSpatialCutoff x₀ ρ y * deriv (scaledTimeCutoff t₀ ρ) s +
    scaledTimeCutoff t₀ ρ s * Δ (scaledSpatialCutoff x₀ ρ) y
  set v_vec := gradient (scaledSpatialCutoff x₀ ρ) y
  have hc_le : |c_s| ≤ (Aχ + A2) * ρ ^ (-2 : ℝ) := by
    have h1 := (abs_add_le (scaledSpatialCutoff x₀ ρ y * deriv (scaledTimeCutoff t₀ ρ) s)
      (scaledTimeCutoff t₀ ρ s * Δ (scaledSpatialCutoff x₀ ρ) y)).trans_eq
        (by rw [abs_mul, abs_mul])
    have h2 := add_le_add (mul_le_mul hη_le hχ'_le (abs_nonneg _) zero_le_one)
      (mul_le_mul hχ_le hΔη_le (abs_nonneg _) zero_le_one)
    dsimp only [c_s]; linarith
  have hrp (p q : ℝ) : ρ ^ p * ρ ^ q = ρ ^ (p + q) := (Real.rpow_add hρ p q).symm
  have hd_all : HasFDerivAt (fun z ↦ parabolicCutoffKernel x₀ t₀ ρ z y s)
      (c_s • fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) -
        (2 * scaledTimeCutoff t₀ ρ s) •
          (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y)).flip v_vec) x := by
    have hd1 : HasFDerivAt (fun z : E ↦ TauCeti.heatKernel (t₀ - s) (z - y))
        (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y)) x :=
      ((((TauCeti.contDiff_heatKernel (t₀ - s) (k := 1)).differentiable one_ne_zero _
        ).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by ext w; simp)
    have hd2 : HasFDerivAt
        (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (z - y) v_vec)
        ((fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y)).flip v_vec) x :=
      ((ContinuousLinearMap.apply ℝ ℝ v_vec).hasFDerivAt.comp x
        (((((TauCeti.contDiff_heatKernel (t₀ - s) (k := 2)).fderiv_right (m := 1)
          (by norm_num)).differentiable one_ne_zero _).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub_const y))).congr_fderiv (by ext w; simp)
    exact (hd1.const_mul c_s).fun_sub (hd2.const_mul (2 * scaledTimeCutoff t₀ ρ s))
  refine ⟨?_, hd_all.differentiableAt, ?_⟩
  · have ht1 : |c_s * TauCeti.heatKernel (t₀ - s) (x - y)| ≤ (Aχ + A2) * K0 * ρ ^ (-(n + 2)) := by
      rw [abs_mul]; refine (mul_le_mul hc_le hK0' (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (Aχ + A2) * ρ ^ (-2 : ℝ) * (K0 * ρ ^ (-n)) =
        (Aχ + A2) * K0 * (ρ ^ (-2 : ℝ) * ρ ^ (-n)) by ring, hrp]; congr 2; ring
    have ht2 : |2 * scaledTimeCutoff t₀ ρ s *
          fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) v_vec| ≤
        2 * A1 * K1 * ρ ^ (-(n + 2)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, ← Real.norm_eq_abs]
      refine ((mul_le_mul (mul_le_mul_of_nonneg_left hχ_le zero_le_two)
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK1' hgradη_le (norm_nonneg _)
          (by positivity))) (norm_nonneg _) (by positivity))).trans_eq ?_
      rw [show 2 * 1 * (K1 * ρ ^ (-(n + 1)) * (A1 * ρ ^ (-1 : ℝ))) =
        2 * A1 * K1 * (ρ ^ (-1 : ℝ) * ρ ^ (-(n + 1))) by ring, hrp]; congr 2; ring
    have := (abs_sub _ _).trans (add_le_add ht1 ht2)
    dsimp only [parabolicCutoffKernel, c_s, v_vec, C₀] at this ⊢
    nlinarith [Real.rpow_pos_of_pos hρ (-(n + 2))]
  · rw [hd_all.fderiv]
    have hflip : ‖(fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y)).flip
        v_vec‖ ≤ K2 * ρ ^ (-(n + 2)) * ‖v_vec‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        simp only [ContinuousLinearMap.flip_apply]
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y) u‖ * ‖v_vec‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K2 * ρ ^ (-(n + 2)) * ‖u‖) * ‖v_vec‖ := mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hK2'
                (norm_nonneg _))) (norm_nonneg _)
          _ = K2 * ρ ^ (-(n + 2)) * ‖v_vec‖ * ‖u‖ := by ring
    have hsum : ‖c_s • fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) -
        (2 * scaledTimeCutoff t₀ ρ s) •
          (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ)) (x - y)).flip v_vec‖ ≤
        ((Aχ + A2) * K1 + 2 * A1 * K2) * ρ ^ (-(n + 3)) := by
      refine ((norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
        (by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]))).trans ?_
      refine (add_le_add (mul_le_mul hc_le hK1' (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hχ_le zero_le_two)
          (hflip.trans (mul_le_mul_of_nonneg_left hgradη_le (by positivity)))
          (norm_nonneg _) (by positivity))).trans_eq ?_
      have h1 : ρ ^ (-2 : ℝ) * ρ ^ (-(n + 1)) = ρ ^ (-(n + 3)) := by rw [hrp]; congr 1; ring
      have h2 : ρ ^ (-1 : ℝ) * ρ ^ (-(n + 2)) = ρ ^ (-(n + 3)) := by rw [hrp]; congr 1; ring
      linear_combination ((Aχ + A2) * K1) * h1 + (2 * A1 * K2) * h2
    dsimp only [C₁]; nlinarith [Real.rpow_pos_of_pos hρ (-(n + 3))]

variable [MeasurableSpace E] [BorelSpace E]

private lemma hasDerivAt_backwardHeatPairing {T : ℝ} {w : E → ℝ → ℝ} (hw : IsCaloricOnSlab T w)
    {x₀ x : E} {t₀ ρ : ℝ} (hρ : 0 < ρ) (hρt₀ : ρ ^ 2 < t₀) (ht₀T : t₀ < T) {s : ℝ}
    (hs_lo : t₀ - ρ ^ 2 ≤ s) (hs_hi : s < t₀) :
    HasDerivAt (fun τ ↦ ∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) *
        (scaledSpatialCutoff x₀ ρ y * scaledTimeCutoff t₀ ρ τ * w y τ))
      (∫ y : E, parabolicCutoffKernel x₀ t₀ ρ x y s * w y s) s := by
  have hs_pos : 0 < s := by linarith
  have hts : 0 < t₀ - s := sub_pos.mpr hs_hi
  set η := scaledSpatialCutoff x₀ ρ; set χ := scaledTimeCutoff t₀ ρ
  set δ := min (s / 2) ((t₀ - s) / 2); have hδ : 0 < δ := lt_min (half_pos hs_pos) (half_pos hts)
  set K_cpt : Set (ℝ × E) := closedBall s (δ / 2) ×ˢ closedBall x₀ ρ
  set F : ℝ → E → ℝ := fun τ y ↦ TauCeti.heatKernel (t₀ - τ) (x - y) * (η y * χ τ * w y τ)
  set F' : ℝ → E → ℝ := fun τ y ↦
    -Δ (TauCeti.heatKernel (t₀ - τ) : E → ℝ) (x - y) * (η y * χ τ * w y τ) +
      TauCeti.heatKernel (t₀ - τ) (x - y) *
        (η y * (deriv χ τ * w y τ + χ τ * deriv (fun r ↦ w y r) τ))
  have hτ_bds : ∀ τ ∈ closedBall s (δ / 2), 0 < τ ∧ 0 < t₀ - τ := fun τ hτ ↦ by
    have h1 : |τ - s| ≤ δ / 2 := by simpa [Real.dist_eq] using hτ
    exact ⟨by linarith [(abs_le.mp h1).1, min_le_left (s / 2) ((t₀ - s) / 2)],
      by linarith [(abs_le.mp h1).2, min_le_right (s / 2) ((t₀ - s) / 2)]⟩
  have hF_deriv : ∀ y : E, ∀ τ ∈ ball s (δ / 2), HasDerivAt (fun r ↦ F r y) (F' τ y) τ := by
    intro y τ hτ; obtain ⟨hτ_pos, htτ_pos⟩ := hτ_bds τ (ball_subset_closedBall hτ)
    have hK_d : HasDerivAt (fun r ↦ TauCeti.heatKernel (t₀ - r) (x - y))
        (-Δ (TauCeti.heatKernel (t₀ - τ) : E → ℝ) (x - y)) τ :=
      ((TauCeti.hasDerivAt_heatKernel htτ_pos (x - y)).comp τ
        ((hasDerivAt_const τ t₀).sub (hasDerivAt_id τ))).congr_deriv (by ring)
    have hχ_d := ((contDiff_scaledTimeCutoff t₀ ρ (k := 1)).differentiable one_ne_zero τ).hasDerivAt
    have hw_d := (((contDiffOn_time_of_slab hw y).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨hτ_pos, by linarith⟩)).differentiableAt (by norm_num)).hasDerivAt
    exact (hK_d.fun_mul ((hχ_d.fun_mul hw_d).const_mul (η y))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by simp only [F]; ring) |>.congr_deriv (by simp only [F']; ring)
  have hF'_cont : ContinuousOn (Function.uncurry F') K_cpt := by
    have hK_c := continuousOn_heatKernel_prod (S := K_cpt) (t₀ := t₀) x
      fun p hp ↦ (hτ_bds p.1 hp.1).2
    have hsub : ContinuousOn (fun p : ℝ × E ↦ t₀ - p.1) K_cpt :=
      continuousOn_const.sub continuousOn_fst
    have hΔK_c : ContinuousOn
        (fun p : ℝ × E ↦ Δ (TauCeti.heatKernel (t₀ - p.1) : E → ℝ) (x - p.2)) K_cpt := by
      rw [show (fun p : ℝ × E ↦ Δ (TauCeti.heatKernel (t₀ - p.1) : E → ℝ) (x - p.2)) = fun p ↦
        (‖x - p.2‖ ^ 2 / (4 * (t₀ - p.1) ^ 2) - (finrank ℝ E : ℝ) / (2 * (t₀ - p.1))) *
          TauCeti.heatKernel (t₀ - p.1) (x - p.2) from
        funext fun _ ↦ TauCeti.laplacian_heatKernel _ _]
      exact ((((continuousOn_const.sub continuousOn_snd).norm.pow 2).div
        (continuousOn_const.mul (hsub.pow 2))
        fun p hp ↦ (mul_pos (by norm_num) (sq_pos_of_pos (hτ_bds p.1 hp.1).2)).ne').sub
        (continuousOn_const.div (continuousOn_const.mul hsub)
        fun p hp ↦ (mul_pos (by norm_num) (hτ_bds p.1 hp.1).2).ne')).mul hK_c
    have hmap_sub : MapsTo (fun p : ℝ × E ↦ WithLp.toLp 2 (p.2, p.1)) K_cpt
        {z : WithLp 2 (E × ℝ) | 0 < z.snd ∧ z.snd < T} := fun p hp ↦
      show 0 < p.1 ∧ p.1 < T from ⟨(hτ_bds p.1 hp.1).1, by linarith [(hτ_bds p.1 hp.1).2]⟩
    have hmap_c : Continuous (fun p : ℝ × E ↦ WithLp.toLp 2 (p.2, p.1)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)
    have hw_c : ContinuousOn (fun p : ℝ × E ↦ w p.2 p.1) K_cpt :=
      hw.1.continuousOn.comp hmap_c.continuousOn hmap_sub
    have hwt_c : ContinuousOn (fun p : ℝ × E ↦ deriv (fun r ↦ w p.2 r) p.1) K_cpt := by
      have hfd_c : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (toUpperHalfSpace w)
          (WithLp.toLp 2 (p.2, p.1)) (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) K_cpt :=
        ((hw.1.continuousOn_fderiv_of_isOpen (isOpen_slabSet T) (by norm_num)).comp
          hmap_c.continuousOn hmap_sub).clm_apply continuousOn_const
      refine hfd_c.congr fun p hp ↦ ?_
      have hd := (hw.1.contDiffAt ((isOpen_slabSet T).mem_nhds (hmap_sub hp))).differentiableAt
        (by norm_num)
      let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        |>.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E ℝ)
      have hjt : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (p.2, r))
          (WithLp.toLp 2 ((0 : E), (1 : ℝ))) p.1 := by
        have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (p.2, (0 : ℝ))) p.1).fun_add
          (jt.hasFDerivAt (x := p.1))).hasDerivAt
        have hfun : (fun r ↦ WithLp.toLp 2 (p.2, (0 : ℝ)) + jt r) =
            fun r ↦ WithLp.toLp 2 (p.2, r) := funext fun r ↦ by
          apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp [jt]
        rw [hfun] at h1; simpa [jt] using h1
      exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hjt).deriv
    exact (hΔK_c.neg.mul ((((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.comp
        continuous_snd).continuousOn.mul (((contDiff_scaledTimeCutoff t₀ ρ (k := 0)).continuous.comp
        continuous_fst).continuousOn)).mul hw_c)).add
      (hK_c.mul (((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.comp
        continuous_snd).continuousOn.mul
        (((((contDiff_scaledTimeCutoff t₀ ρ (k := 1)).continuous_deriv le_rfl).comp
          continuous_fst).continuousOn.mul hw_c).add
        ((((contDiff_scaledTimeCutoff t₀ ρ (k := 0)).continuous.comp
          continuous_fst).continuousOn).mul hwt_c))))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s (δ / 2)).prod (isCompact_closedBall x₀ ρ)
    ).exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ τ ∈ ball s (δ / 2), AEStronglyMeasurable (F τ) volume := fun τ hτ ↦
    (((TauCeti.contDiff_heatKernel (t₀ - τ) (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.mul continuous_const).mul
        (contDiff_spatial_of_slab hw (hτ_bds τ (ball_subset_closedBall hτ)).1
          (by linarith [(hτ_bds τ (ball_subset_closedBall hτ)).2])).continuous)
      ).aestronglyMeasurable
  have hF_int : Integrable (F s) volume :=
    (((TauCeti.contDiff_heatKernel (t₀ - s) (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).mul
      (((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.mul continuous_const).mul
        (contDiff_spatial_of_slab hw hs_pos (hs_hi.trans ht₀T)).continuous)
      ).integrable_of_hasCompactSupport
        ((hasCompactSupport_scaledSpatialCutoff x₀ hρ).mul_right.mul_right.mul_left)
  have hF'_meas : AEStronglyMeasurable (F' s) volume := by
    have h1 : ContinuousOn (fun y : E ↦ Function.uncurry F' (s, y)) (closedBall x₀ ρ) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        ⟨mem_closedBall_self (by positivity), hy⟩
    refine ((aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
      (h1.aestronglyMeasurable measurableSet_closedBall)).congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall x₀ ρ
    · rw [indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem hy]
      have hη0 : η y = 0 := scaledSpatialCutoff_zero_of_le x₀ hρ
        (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)
      simp [F', hη0]
  have hderiv_le : ∀ᵐ y : E ∂volume, ∀ τ ∈ ball s (δ / 2),
      ‖F' τ y‖ ≤ (closedBall x₀ ρ).indicator (fun _ ↦ max B 0) y := .of_forall fun y τ hτ ↦ by
    by_cases hy : y ∈ closedBall x₀ ρ
    · rw [indicator_of_mem hy]
      exact (hB (τ, y) ⟨ball_subset_closedBall hτ, hy⟩).trans (le_max_left B 0)
    · rw [indicator_of_notMem hy]
      have hη0 : η y = 0 := scaledSpatialCutoff_zero_of_le x₀ hρ
        (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)
      simp [F', hη0]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s (half_pos hδ))
    (Filter.eventually_of_mem (ball_mem_nhds s (half_pos hδ)) hF_meas) hF_int hF'_meas hderiv_le
    ((integrableOn_const (C := max B 0) measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall) (.of_forall fun y τ hτ ↦ hF_deriv y τ hτ)).2
  refine hmain.congr_deriv ?_
  set Kx : E → ℝ := fun y ↦ TauCeti.heatKernel (t₀ - s) (x - y)
  have hKx_inf : ContDiff ℝ (⊤ : ℕ∞) Kx :=
    (TauCeti.contDiff_heatKernel (t₀ - s)).comp (contDiff_const.sub contDiff_id)
  have hη_inf : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_scaledSpatialCutoff x₀ ρ
  have hη_cs : HasCompactSupport η := hasCompactSupport_scaledSpatialCutoff x₀ hρ
  have hw_cd : ContDiff ℝ 2 (fun y ↦ w y s) := contDiff_spatial_of_slab hw hs_pos (hs_hi.trans ht₀T)
  have hΔKx (y : E) : Δ Kx y = Δ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) := by
    have heq : Kx = fun z ↦ TauCeti.heatKernel (t₀ - s) (z + (-x)) := funext fun z ↦ by
      rw [show z + (-x) = -(x - z) by abel, TauCeti.heatKernel_neg]
    rw [heq, TauCeti.laplacian_comp_add_right]; dsimp only
    rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel,
      show y + (-x) = -(x - y) by abel, norm_neg, TauCeti.heatKernel_neg]
  let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
    ⟨fun y ↦ Kx y * η y, hKx_inf.mul hη_inf, hη_cs.mul_left, subset_univ _⟩
  have hgreen : ∫ y : E, (Kx y * η y) * Δ (fun z ↦ w z s) y =
      ∫ y : E, Δ (fun z ↦ Kx z * η z) y * w y s := by
    have hg := (hw_cd.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := volume) φ).symm
    change ∫ y : E, (Kx y * η y) • Δ (fun z ↦ w z s) y =
      ∫ y : E, Δ (fun z ↦ Kx z * η z) y • w y s at hg
    simpa only [smul_eq_mul] using hg
  have hA : Integrable (fun y : E ↦ χ s * (-(Δ Kx y * (η y * w y s))) +
      (η y * deriv χ s * Kx y) * w y s) volume :=
    ((((hKx_inf.of_le (by simp)).continuous_laplacian.mul
        (hη_inf.continuous.mul hw_cd.continuous)).neg.const_mul (χ s)).add
      (((hη_inf.continuous.mul continuous_const).mul hKx_inf.continuous).mul hw_cd.continuous)
      ).integrable_of_hasCompactSupport
        (((hη_cs.mul_right.mul_left.neg).mul_left).add (hη_cs.mul_right.mul_right.mul_right))
  have hB_int : Integrable (fun y : E ↦ (Kx y * η y) * Δ (fun z ↦ w z s) y) volume :=
    ((hKx_inf.continuous.mul hη_inf.continuous).mul hw_cd.continuous_laplacian
      ).integrable_of_hasCompactSupport (hη_cs.mul_left.mul_right)
  have hC_int : Integrable (fun y : E ↦ Δ (fun z ↦ Kx z * η z) y * w y s) volume :=
    (((hKx_inf.mul hη_inf).of_le (by simp)).continuous_laplacian.mul hw_cd.continuous
      ).integrable_of_hasCompactSupport (hη_cs.mul_left.laplacian.mul_right)
  calc ∫ y : E, F' s y
    _ = ∫ y : E, ((χ s * (-(Δ Kx y * (η y * w y s))) + (η y * deriv χ s * Kx y) * w y s) +
          χ s * ((Kx y * η y) * Δ (fun z ↦ w z s) y)) :=
        integral_congr_ae (.of_forall fun y ↦ by
          simp only [F', Kx, hΔKx, hw.2 y hs_pos (hs_hi.trans ht₀T)]; ring)
    _ = (∫ y : E, (χ s * (-(Δ Kx y * (η y * w y s))) + (η y * deriv χ s * Kx y) * w y s)) +
          ∫ y : E, χ s * (Δ (fun z ↦ Kx z * η z) y * w y s) := by
        rw [integral_add hA (hB_int.const_mul (χ s)), integral_const_mul, hgreen,
          ← integral_const_mul]
    _ = ∫ y : E, parabolicCutoffKernel x₀ t₀ ρ x y s * w y s := by
        rw [← integral_add hA (hC_int.const_mul (χ s))]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        have hmul := (hKx_inf.of_le (by simp)).contDiffAt.laplacian_fun_mul
          (hη_inf.of_le (by simp)).contDiffAt (x := y)
        have hinner : ⟪gradient Kx y, gradient η y⟫_ℝ =
            -fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y) (gradient η y) := by
          have hfd : HasFDerivAt Kx (-fderiv ℝ (TauCeti.heatKernel (t₀ - s) : E → ℝ) (x - y)) y :=
            ((((TauCeti.contDiff_heatKernel (t₀ - s) (k := 1)).differentiable one_ne_zero _
              ).hasFDerivAt).comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
              ).congr_fderiv (by ext v; simp)
          rw [gradient, hfd.fderiv, map_neg, inner_neg_left, InnerProductSpace.toDual_symm_apply]
        rw [hmul, hinner]; simp only [parabolicCutoffKernel, η, χ, Kx]; ring

private lemma caloric_cutoff_representation [Nontrivial E] {T : ℝ} {w : E → ℝ → ℝ}
    (hw : IsCaloricOnSlab T w) {x₀ x : E} {t₀ ρ : ℝ} (hρ : 0 < ρ) (hρt₀ : ρ ^ 2 < t₀)
    (ht₀T : t₀ < T) (hx : ‖x - x₀‖ ≤ ρ / 4) :
    w x t₀ = ∫ s in Ioo (t₀ - ρ ^ 2) t₀,
      ∫ y in ball x₀ ρ, parabolicCutoffKernel x₀ t₀ ρ x y s * w y s := by
  have ht_lo : t₀ - ρ ^ 2 < t₀ := by linarith [sq_pos_of_pos hρ]
  have ht_pos : 0 < t₀ := by linarith
  set η := scaledSpatialCutoff x₀ ρ; set χ := scaledTimeCutoff t₀ ρ
  set g : ℝ → ℝ := fun τ ↦ ∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) * (η y * χ τ * w y τ)
  set h : ℝ → ℝ := fun s ↦ ∫ y : E, parabolicCutoffKernel x₀ t₀ ρ x y s * w y s
  have hg_lo : g (t₀ - ρ ^ 2) = 0 := by
    have hχ0 : χ (t₀ - ρ ^ 2) = 0 := by
      simp only [χ, scaledTimeCutoff, stdTimeCutoff, sub_sub_cancel_left, neg_div,
        div_self (sq_pos_of_pos hρ).ne']
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [g, hχ0]
  obtain ⟨C₀, _, _, _, hP_bd⟩ := exists_parabolicCutoffKernel_bounds (E := E)
  have hw_c : ContinuousOn (fun p : E × ℝ ↦ w p.1 p.2)
      (closedBall x₀ ρ ×ˢ Icc (t₀ - ρ ^ 2) t₀) :=
    hw.1.continuousOn.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun (p : E × ℝ) hp ↦ show 0 < p.2 ∧ p.2 < T from ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall x₀ ρ).prod isCompact_Icc).exists_bound_of_continuousOn
    hw_c
  have hP_int_eq (s : ℝ) : h s = ∫ y in ball x₀ ρ, parabolicCutoffKernel x₀ t₀ ρ x y s * w y s := by
    rw [setIntegral_congr_set (ball_ae_eq_closedBall x₀ ρ)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      rw [parabolicCutoffKernel_zero_outer hρ x hy s, zero_mul]).symm
  have hg_tendsto_t : Tendsto g (𝓝[<] t₀) (𝓝 (w x t₀)) := by
    have hηx : η x = 1 := scaledSpatialCutoff_one_of_le x₀ hρ (by linarith)
    set φ : E → ℝ := fun y ↦ η y * w y t₀
    have hφ_c : Continuous φ :=
      (contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.mul
        (contDiff_spatial_of_slab hw ht_pos ht₀T).continuous
    obtain ⟨Mφ, hMφ⟩ := hφ_c.bounded_above_of_compact_support
      ((hasCompactSupport_scaledSpatialCutoff x₀ hρ).mul_right)
    have hterm1 : Tendsto (fun τ ↦ ∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) * φ y)
        (𝓝[<] t₀) (𝓝 (w x t₀)) := by
      have hsub : Tendsto (fun τ : ℝ ↦ (t₀ - τ, x)) (𝓝[<] t₀) (𝓝[>] 0 ×ˢ 𝓝 x) :=
        Tendsto.prodMk (tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [sub_self] using (tendsto_const_nhds (x := t₀).sub
              (tendsto_id (x := 𝓝 t₀))).mono_left (nhdsWithin_le_nhds (s := Iio t₀)),
            eventually_nhdsWithin_of_forall fun _ hτ ↦ sub_pos.mpr hτ⟩) tendsto_const_nhds
      have hconv := (TauCeti.tendsto_heatKernel_convolution (E := E) (F := ℝ)
        hφ_c.aestronglyMeasurable (.of_forall hMφ) (x₀ := x) hφ_c.continuousAt).comp hsub
      rw [show φ x = w x t₀ by simp [φ, hηx]] at hconv
      exact hconv.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp only [Function.comp_apply, convolution_lsmul_swap, smul_eq_mul])
    have hterm2 : Tendsto (fun τ ↦ ∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) *
        (η y * (w y τ - w y t₀))) (𝓝[<] t₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_closedBall x₀ ρ).prod isCompact_Icc).uniformContinuousOn_of_continuous hw_c)
        (ε / 2) (half_pos hε)
      filter_upwards [Ioo_mem_nhdsLT (max_lt (by linarith [sq_pos_of_pos hρ] : t₀ - ρ ^ 2 / 4 < t₀)
        (by linarith : t₀ - δ < t₀))] with τ hτ
      have hts : 0 < t₀ - τ := sub_pos.mpr hτ.2
      rw [Real.dist_eq, sub_zero]
      have hbound : ∀ y : E, ‖TauCeti.heatKernel (t₀ - τ) (x - y) * (η y * (w y τ - w y t₀))‖ ≤
          TauCeti.heatKernel (t₀ - τ) (x - y) * (ε / 2) := fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hts _).le]
        refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hts _).le
        by_cases hy : y ∈ closedBall x₀ ρ
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hη1 : |η y| ≤ 1 := by
            change |(stdSpatialBump (E := E)) _| ≤ 1
            rw [abs_of_nonneg (stdSpatialBump (E := E)).nonneg]
            exact (stdSpatialBump (E := E)).le_one
          have hdiff : |w y τ - w y t₀| < ε / 2 := by
            simpa [Real.dist_eq] using hδ_uc (y, τ)
              ⟨hy, by linarith [le_max_left (t₀ - ρ ^ 2 / 4) (t₀ - δ), hτ.1, sq_pos_of_pos hρ],
                hτ.2.le⟩
              (y, t₀) ⟨hy, ht_lo.le, le_rfl⟩
              (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
                  exact abs_lt.mpr ⟨by linarith [le_max_right (t₀ - ρ ^ 2 / 4) (t₀ - δ), hτ.1],
                    by linarith [hτ.2]⟩)
          exact (mul_le_mul hη1 hdiff.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · have hη0 : η y = 0 := scaledSpatialCutoff_zero_of_le x₀ hρ
            (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)
          simp [hη0, (half_pos hε).le]
      calc |∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) * (η y * (w y τ - w y t₀))|
        _ ≤ ∫ y : E, TauCeti.heatKernel (t₀ - τ) (x - y) * (ε / 2) :=
            norm_integral_le_of_norm_le
              (((TauCeti.integrable_heatKernel hts).comp_sub_left x).mul_const _)
              (.of_forall hbound)
        _ = ε / 2 := by
            rw [integral_mul_const, integral_sub_left_eq_self _ volume x,
              TauCeti.integral_heatKernel hts, one_mul]
        _ < ε := half_lt_self hε
    refine (by simpa using hterm1.add hterm2 : Tendsto _ (𝓝[<] t₀) (𝓝 (w x t₀))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [sq_pos_of_pos hρ] : t₀ - ρ ^ 2 / 4 < t₀)] with τ hτ
    have hχ1 : χ τ = 1 := Real.smoothTransition.one_of_one_le (by
      have : -(1 / 4 : ℝ) ≤ (τ - t₀) / ρ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hρ)]; linarith [hτ.1]
      linarith)
    have hτ_pos : 0 < τ := by linarith [hτ.1, hρt₀, sq_nonneg ρ]
    have hi1 : Integrable (fun y : E ↦ TauCeti.heatKernel (t₀ - τ) (x - y) * φ y) volume :=
      (((TauCeti.contDiff_heatKernel (t₀ - τ) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).mul hφ_c).integrable_of_hasCompactSupport
        ((hasCompactSupport_scaledSpatialCutoff x₀ hρ).mul_right.mul_left)
    have hi2 : Integrable (fun y : E ↦ TauCeti.heatKernel (t₀ - τ) (x - y) *
        (η y * (w y τ - w y t₀))) volume :=
      (((TauCeti.contDiff_heatKernel (t₀ - τ) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).mul
        ((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.mul
          ((contDiff_spatial_of_slab hw hτ_pos (hτ.2.trans ht₀T)).continuous.sub
            (contDiff_spatial_of_slab hw ht_pos ht₀T).continuous))).integrable_of_hasCompactSupport
        ((hasCompactSupport_scaledSpatialCutoff x₀ hρ).mul_right.mul_left)
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [φ, hχ1]; ring)
  have hh_ioo : IntegrableOn h (Ioo (t₀ - ρ ^ 2) t₀) volume := by
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ioo (t₀ - ρ ^ 2) t₀)) :=
      (aestronglyMeasurable_deriv g _).congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        (hasDerivAt_backwardHeatPairing hw hρ hρt₀ ht₀T hs.1.le hs.2).deriv)
    refine (integrableOn_const (C := C₀ * ρ ^ (-((finrank ℝ E : ℝ) + 2)) * max Mw 0 *
        volume.real (ball x₀ ρ)) measure_Ioo_lt_top.ne).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hP_int_eq s]
    exact norm_setIntegral_le_of_norm_le_const
      (C := C₀ * ρ ^ (-((finrank ℝ E : ℝ) + 2)) * max Mw 0)
      measure_ball_lt_top fun y hy ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hP_bd x₀ t₀ ρ hρ x hx y s hs.2).1
          ((hMw (y, s) ⟨ball_subset_closedBall hy, hs.1.le, hs.2.le⟩).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
  have hg_tendsto_lo : Tendsto g (𝓝[>] (t₀ - ρ ^ 2)) (𝓝 0) := by
    rw [← hg_lo]
    exact (hasDerivAt_backwardHeatPairing hw hρ hρt₀ ht₀T le_rfl ht_lo).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_lo
    (fun s hs ↦ hasDerivAt_backwardHeatPairing hw hρ hρt₀ ht₀T hs.1.le hs.2)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_lo.le).mpr hh_ioo) hg_tendsto_lo hg_tendsto_t
  rw [sub_zero, intervalIntegral.integral_of_le ht_lo.le, integral_Ioc_eq_integral_Ioo] at hftc
  rw [← hftc]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hP_int_eq s

private lemma caloric_interior_l2_and_grad_bound_on_slab [Nontrivial E] :
    ∃ C > 0, ∀ {T : ℝ} {w : E → ℝ → ℝ}, IsCaloricOnSlab T w →
      ∀ (x₀ : E) {t₀ ρ : ℝ}, 0 < ρ → ρ ^ 2 < t₀ → t₀ < T →
        |w x₀ t₀| ^ 2 ≤ C * ρ ^ (-((finrank ℝ E : ℝ) + 2)) *
          (∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2) ∧
        spatialGradNormSq w x₀ t₀ ≤ C * ρ ^ (-((finrank ℝ E : ℝ) + 4)) *
          (∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, _, C₁, _, hP_bd⟩ := exists_parabolicCutoffKernel_bounds (E := E)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨max (C₀ ^ 2 * ω) (C₁ ^ 2 * ω), by positivity, fun {T w} hw x₀ {t₀ ρ} hρ hρt₀ ht₀T ↦ ?_⟩
  set Q : Set (ℝ × E) := Ioo (t₀ - ρ ^ 2) t₀ ×ˢ ball x₀ ρ
  set μ : Measure (ℝ × E) := (volume : Measure ℝ).prod (volume : Measure E)
  have hw_c : ContinuousOn (fun p : ℝ × E ↦ w p.2 p.1) (Icc (t₀ - ρ ^ 2) t₀ ×ˢ closedBall x₀ ρ) :=
    hw.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
      (continuous_snd.prodMk continuous_fst)).continuousOn
      fun (p : ℝ × E) hp ↦ show 0 < p.1 ∧ p.1 < T from ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hw1 : IntegrableOn (fun p : ℝ × E ↦ |w p.2 p.1|) Q μ :=
    (hw_c.abs.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall x₀ ρ))).mono_set
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  have hw2 : IntegrableOn (fun p : ℝ × E ↦ |w p.2 p.1| ^ 2) Q μ :=
    ((hw_c.abs.pow 2).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall x₀ ρ))).mono_set
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  set I1 : ℝ := ∫ p in Q, |w p.2 p.1| ∂μ; set I2 : ℝ := ∫ p in Q, |w p.2 p.1| ^ 2 ∂μ
  have hI2_eq : I2 = ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2 := by
    dsimp only [I2, Q, μ]; rw [← Measure.prod_restrict]
    exact integral_prod _ (by rwa [Measure.prod_restrict])
  have hcs : I1 ^ 2 ≤ ω * ρ ^ (n + 2) * I2 := by
    have hvolQ : μ.real Q = ω * ρ ^ (n + 2) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, Real.volume_real_Ioo_of_le (by nlinarith : t₀ - ρ ^ 2 ≤ t₀),
        sub_sub_cancel, measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hρ,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
        Real.rpow_add hρ, Real.rpow_two, Real.rpow_natCast]; ring
    have hQ_fin : μ Q ≠ ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_ball_lt_top.ne
    have hV_pos : 0 < μ.real Q := by rw [hvolQ]; positivity
    have h0 : 0 ≤ ∫ p in Q, (|w p.2 p.1| - I1 / μ.real Q) ^ 2 ∂μ :=
      setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_ball) fun _ _ ↦ sq_nonneg _
    have hexp : ∫ p in Q, (|w p.2 p.1| - I1 / μ.real Q) ^ 2 ∂μ = I2 - I1 ^ 2 / μ.real Q := by
      have h1 := integral_add (hw2.sub (hw1.const_mul (2 * (I1 / μ.real Q))))
        (integrableOn_const (C := (I1 / μ.real Q) ^ 2) hQ_fin)
      have h2 := integral_sub hw2 (hw1.const_mul (2 * (I1 / μ.real Q)))
      rw [show (fun p : ℝ × E ↦ (|w p.2 p.1| - I1 / μ.real Q) ^ 2) = fun p ↦
        (|w p.2 p.1| ^ 2 - (2 * (I1 / μ.real Q)) * |w p.2 p.1|) + (I1 / μ.real Q) ^ 2 from
        funext fun _ ↦ by ring]
      simp only [Pi.sub_apply] at h1 h2
      rw [h1, h2, integral_const_mul, setIntegral_const, smul_eq_mul]
      change I2 - 2 * (I1 / μ.real Q) * I1 + μ.real Q * (I1 / μ.real Q) ^ 2 = I2 - I1 ^ 2 / μ.real Q
      field_simp [hV_pos.ne']; ring
    rw [hexp] at h0; rw [← hvolQ, mul_comm, ← div_le_iff₀ hV_pos]; linarith
  have hP_cont (z : E) :
      ContinuousOn (fun p : ℝ × E ↦ parabolicCutoffKernel x₀ t₀ ρ z p.2 p.1) Q := by
    have hK_c := continuousOn_heatKernel_prod (S := Q) (t₀ := t₀) z fun p hp ↦ sub_pos.mpr hp.1.2
    have hfd_c : ContinuousOn (fun p : ℝ × E ↦
        fderiv ℝ (TauCeti.heatKernel (t₀ - p.1) : E → ℝ) (z - p.2)
          (gradient (scaledSpatialCutoff x₀ ρ) p.2)) Q := by
      have hinv : ContinuousOn (fun p : ℝ × E ↦ (2 * (t₀ - p.1))⁻¹) Q :=
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).inv₀
          fun p hp ↦ (mul_pos two_pos (sub_pos.mpr hp.1.2)).ne'
      have hbase : ContinuousOn (fun p : ℝ × E ↦
          (-(2 * (t₀ - p.1))⁻¹ * TauCeti.heatKernel (t₀ - p.1) (z - p.2)) *
            ⟪z - p.2, gradient (scaledSpatialCutoff x₀ ρ) p.2⟫_ℝ) Q :=
        (hinv.neg.mul hK_c).mul (((continuousOn_const (c := z)).sub continuousOn_snd).inner
          (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((contDiff_scaledSpatialCutoff x₀ ρ (k := 1)).continuous_fderiv one_ne_zero)).comp
            continuous_snd).continuousOn)
      refine hbase.congr fun p hp ↦ ?_
      rw [(hasFDerivAt_heatKernel (sub_pos.mpr hp.1.2) (z - p.2)).fderiv]; simp
    exact (((((contDiff_scaledSpatialCutoff x₀ ρ (k := 0)).continuous.comp continuous_snd
        ).continuousOn.mul (((contDiff_scaledTimeCutoff t₀ ρ (k := 1)).continuous_deriv le_rfl
        ).comp continuous_fst).continuousOn).add ((((contDiff_scaledTimeCutoff t₀ ρ (k := 0)
        ).continuous.comp continuous_fst).continuousOn).mul (((contDiff_scaledSpatialCutoff x₀ ρ
        (k := 2)).continuous_laplacian.comp continuous_snd).continuousOn))).mul hK_c).sub
      ((continuousOn_const.mul (((contDiff_scaledTimeCutoff t₀ ρ (k := 0)).continuous.comp
        continuous_fst).continuousOn)).mul hfd_c)
  have hint_Q (z : E) (hz : ‖z - x₀‖ ≤ ρ / 4) :
      IntegrableOn (fun p : ℝ × E ↦ parabolicCutoffKernel x₀ t₀ ρ z p.2 p.1 * w p.2 p.1) Q μ := by
    refine (hw1.const_mul (C₀ * ρ ^ (-(n + 2)))).mono'
      (((hP_cont z).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)).mul
        ((hw_c.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_ball))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hP_bd x₀ t₀ ρ hρ z hz p.2 p.1 hp.1.2).1 (abs_nonneg _)
  have hrep_Q (z : E) (hz : ‖z - x₀‖ ≤ ρ / 4) :
      w z t₀ = ∫ p in Q, parabolicCutoffKernel x₀ t₀ ρ z p.2 p.1 * w p.2 p.1 ∂μ := by
    rw [caloric_cutoff_representation hw hρ hρt₀ ht₀T hz]
    dsimp only [Q, μ]; rw [← Measure.prod_restrict]
    exact (integral_prod (fun p : ℝ × E ↦ parabolicCutoffKernel x₀ t₀ ρ z p.2 p.1 * w p.2 p.1)
      (by rw [Measure.prod_restrict]; exact hint_Q z hz)).symm
  have hx0_le : ‖x₀ - x₀‖ ≤ ρ / 4 := by rw [sub_self, norm_zero]; positivity
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_ball)
    fun _ _ ↦ sq_nonneg _
  constructor
  · have habs : |w x₀ t₀| ≤ C₀ * ρ ^ (-(n + 2)) * I1 := by
      rw [hrep_Q x₀ hx0_le, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hw1.const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with p hp
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hP_bd x₀ t₀ ρ hρ x₀ hx0_le p.2 p.1 hp.1.2).1 (abs_nonneg _)
    have hpow : (ρ ^ (-(n + 2))) ^ 2 * ρ ^ (n + 2) = ρ ^ (-(n + 2)) := by
      rw [sq, mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [← hI2_eq]
    calc |w x₀ t₀| ^ 2 ≤ (C₀ * ρ ^ (-(n + 2)) * I1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ C₀ ^ 2 * (ρ ^ (-(n + 2))) ^ 2 * (ω * ρ ^ (n + 2) * I2) := by
          rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (C₀ ^ 2 * ω) * ((ρ ^ (-(n + 2))) ^ 2 * ρ ^ (n + 2)) * I2 := by ring
      _ ≤ max (C₀ ^ 2 * ω) (C₁ ^ 2 * ω) * ρ ^ (-(n + 2)) * I2 := by
          rw [hpow]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hI2_nn
  · have hlip : ∀ z ∈ ball x₀ (ρ / 4),
        |w z t₀ - w x₀ t₀| ≤ C₁ * ρ ^ (-(n + 3)) * I1 * ‖z - x₀‖ := by
      intro z hz; have hz_le : ‖z - x₀‖ ≤ ρ / 4 := by rw [mem_ball, dist_eq_norm] at hz; exact hz.le
      rw [hrep_Q z hz_le, hrep_Q x₀ hx0_le, ← integral_sub (hint_Q z hz_le) (hint_Q x₀ hx0_le),
        show C₁ * ρ ^ (-(n + 3)) * I1 * ‖z - x₀‖ = (C₁ * ρ ^ (-(n + 3)) * ‖z - x₀‖) * I1 by ring,
        ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hw1.const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with p hp
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hmvt : |parabolicCutoffKernel x₀ t₀ ρ z p.2 p.1 -
          parabolicCutoffKernel x₀ t₀ ρ x₀ p.2 p.1| ≤ C₁ * ρ ^ (-(n + 3)) * ‖z - x₀‖ := by
        simpa only [Real.norm_eq_abs] using (convex_closedBall x₀ (ρ / 4)
          ).norm_image_sub_le_of_norm_fderiv_le
          (fun u hu ↦ (hP_bd x₀ t₀ ρ hρ u (by rwa [mem_closedBall, dist_eq_norm] at hu)
            p.2 p.1 hp.1.2).2.1)
          (fun u hu ↦ (hP_bd x₀ t₀ ρ hρ u (by rwa [mem_closedBall, dist_eq_norm] at hu)
            p.2 p.1 hp.1.2).2.2)
          (mem_closedBall_self (by positivity))
          (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz_le))
      exact mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
    have hnorm_fd : ‖fderiv ℝ (fun z ↦ w z t₀) x₀‖ ≤ C₁ * ρ ^ (-(n + 3)) * I1 := by
      have hI_nn : 0 ≤ I1 := setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_ball)
        fun _ _ ↦ abs_nonneg _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      have hfd := ((contDiff_spatial_of_slab hw (by linarith [sq_pos_of_pos hρ]) ht₀T
        ).differentiable (by norm_num) x₀).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ x₀ + r • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hderiv : HasDerivAt (fun r : ℝ ↦ w (x₀ + r • v) t₀)
          (fderiv ℝ (fun z ↦ w z t₀) x₀ v) (0 : ℝ) := by
        have hfd0 : HasFDerivAt (fun z ↦ w z t₀) (fderiv ℝ (fun z ↦ w z t₀) x₀)
            (x₀ + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hfd
        exact hfd0.comp_hasDerivAt 0 hline
      have hlim : Tendsto (fun r : ℝ ↦ r⁻¹ * (w (x₀ + r • v) t₀ - w x₀ t₀)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ (fun z ↦ w z t₀) x₀ v)) := by
        simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
      have hle_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
          |r⁻¹ * (w (x₀ + r • v) t₀ - w x₀ t₀)| ≤ C₁ * ρ ^ (-(n + 3)) * I1 * ‖v‖ := by
        filter_upwards [Ioo_mem_nhdsGT (div_pos (by positivity : 0 < ρ / 4) (norm_pos_iff.mpr hv))]
          with r hr
        have hmem : x₀ + r • v ∈ ball x₀ (ρ / 4) := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp hr.2
        rw [abs_mul, abs_inv, abs_of_pos hr.1]
        have hl := hlip (x₀ + r • v) hmem
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le] at hl
        calc r⁻¹ * |w (x₀ + r • v) t₀ - w x₀ t₀|
          _ ≤ r⁻¹ * (C₁ * ρ ^ (-(n + 3)) * I1 * (r * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hr.1.le)
          _ = C₁ * ρ ^ (-(n + 3)) * I1 * ‖v‖ := by field_simp [hr.1.ne']
      simpa only [Real.norm_eq_abs] using le_of_tendsto hlim.abs hle_ev
    have hpow : (ρ ^ (-(n + 3))) ^ 2 * ρ ^ (n + 2) = ρ ^ (-(n + 4)) := by
      rw [sq, mul_assoc, ← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; ring
    rw [spatialGradNormSq_def, ← hI2_eq]
    calc ‖fderiv ℝ (fun z ↦ w z t₀) x₀‖ ^ 2 ≤ (C₁ * ρ ^ (-(n + 3)) * I1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_fd 2
      _ ≤ C₁ ^ 2 * (ρ ^ (-(n + 3))) ^ 2 * (ω * ρ ^ (n + 2) * I2) := by
          rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (C₁ ^ 2 * ω) * ((ρ ^ (-(n + 3))) ^ 2 * ρ ^ (n + 2)) * I2 := by ring
      _ ≤ max (C₀ ^ 2 * ω) (C₁ ^ 2 * ω) * ρ ^ (-(n + 4)) * I2 := by
          rw [hpow]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hI2_nn

/-- **Slab parabolic interior `L²`-to-`L^∞` bound**. -/
theorem caloric_interior_l2_bound_on_slab [Nontrivial E] :
    ∃ C > 0, ∀ {T : ℝ} {w : E → ℝ → ℝ}, IsCaloricOnSlab T w →
      ∀ (x₀ : E) {t₀ ρ : ℝ}, 0 < ρ → ρ ^ 2 < t₀ → t₀ < T →
        |w x₀ t₀| ^ 2 ≤ C * ρ ^ (-((finrank ℝ E : ℝ) + 2)) *
          ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2 := by
  obtain ⟨C, hC, h⟩ := caloric_interior_l2_and_grad_bound_on_slab (E := E)
  exact ⟨C, hC, fun {_ _} hw x₀ {_ _} hρ hρt₀ ht₀T ↦ (h hw x₀ hρ hρt₀ ht₀T).1⟩

/-- **Unconditional parabolic interior `L²`-to-`L^∞` bound** (`lem:uhc-caloric-interior`(i)). -/
theorem caloric_interior_l2_bound [Nontrivial E] :
    ∃ C > 0, ∀ {w : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace w →
      ∀ (x₀ : E) {t₀ ρ : ℝ}, 0 < ρ → ρ ^ 2 < t₀ →
        |w x₀ t₀| ^ 2 ≤ C * ρ ^ (-((finrank ℝ E : ℝ) + 2)) *
          ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2 := by
  obtain ⟨C, hC, h⟩ := caloric_interior_l2_and_grad_bound_on_slab (E := E)
  exact ⟨C, hC, fun {_} hw x₀ {t₀ _} hρ hρt₀ ↦
    (h (hw.isCaloricOnSlab (t₀ + 1)) x₀ hρ hρt₀ (lt_add_one t₀)).1⟩

/-- **Unconditional parabolic interior gradient `L²` bound** (`lem:uhc-caloric-interior`(i)). -/
theorem caloric_interior_grad_l2_bound [Nontrivial E] :
    ∃ C > 0, ∀ {w : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace w →
      ∀ (x₀ : E) {t₀ ρ : ℝ}, 0 < ρ → ρ ^ 2 < t₀ →
        spatialGradNormSq w x₀ t₀ ≤ C * ρ ^ (-((finrank ℝ E : ℝ) + 4)) *
          ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |w y s| ^ 2 := by
  obtain ⟨C, hC, h⟩ := caloric_interior_l2_and_grad_bound_on_slab (E := E)
  exact ⟨C, hC, fun {_} hw x₀ {t₀ _} hρ hρt₀ ↦
    (h (hw.isCaloricOnSlab (t₀ + 1)) x₀ hρ hρt₀ (lt_add_one t₀)).2⟩

end SlabAndInterior

end MeasureTheory
