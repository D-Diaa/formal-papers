module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowShadowing

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Local Flow-Box Projection and All-Time Shadowing Uniqueness

This module develops the local transverse geometry on a hyperbolic basic set `Λ`:

1. **Uniform flow Lipschitz bounds** (`exists_flow_lipschitz`): uniform spatial Lipschitz control
   on a neighborhood of `Λ` over `[-T, T]` and global time-Lipschitz control on `Λ`.
2. **Flow-box transverse projection** (`transDiskOpen`, `diskCoord`, `timeToDisk`, `projToDisk`):
   continuity, Lipschitz bounds, exact evaluation on flow-box points, local flow-box injectivity
   with quantitative transverse separation (`dist_on_transDisk_le_of_flow_shift`), and openness of
   local flow tubes (`isOpen_flowTube_transDiskOpen`, `isOpen_flowTube_in_Lambda`).
3. **Windowed & all-time shadowing uniqueness** (`dist_flow_shift_le_of_shadow_window`,
   `dist_on_transDisk_le_of_shadow_window`, `eq_on_disk_of_shadow_all_time`): used both to
   characterize the local flow bracket and for Bowen's Diamond Lemma.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Uniform Flow Space- and Time-Lipschitz Bounds -/

section FlowLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

private lemma flowBoxChart_apply
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (w : E) :
    flowBoxChart h 𝒜 a x w = 𝒜.chart a (flowBox h 𝒜 a x w) := rfl

omit [FiniteDimensional ℝ E] in
private lemma chart_inner_mid_src
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M}
    (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a) :
    p ∈ 𝒜.innerSet a ∧ p ∈ 𝒜.midSet a ∧ p ∈ (𝒜.chart a).source := by
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp_in
  exact ⟨hp_in, hp_mid, 𝒜.midSet_sub_source a hp_mid⟩

/-- Uniform spatial Lipschitz constant on a neighborhood of `Λ` over `[-T, T]` and global
time-Lipschitz constant on `Λ`. -/
public theorem exists_flow_lipschitz
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ δ₀ Lsp Ltm : ℝ, 0 < δ₀ ∧ 0 < Lsp ∧ 0 < Ltm ∧
      (∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Λ, ∀ y₁ y₂ : M,
        dist y₁ x ≤ δ₀ → dist y₂ x ≤ δ₀ → dist (φ t y₁) (φ t y₂) ≤ Lsp * dist y₁ y₂) ∧
      (∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Λ, ∀ y ∈ Λ, dist (φ t x) (φ t y) ≤ Lsp * dist x y) ∧
      (∀ x ∈ Λ, ∀ t₁ t₂ : ℝ, dist (φ t₁ x) (φ t₂ x) ≤ Ltm * |t₁ - t₂|) := by
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  obtain ⟨KA, hKA_pos, hKA⟩ := exists_chartFlowDeriv_bound h 𝒜 T
  obtain ⟨ρFlow, hρFlow_pos, _, hflow⟩ := exists_chartFlow_deriv_close h 𝒜 T (ε := 1) one_pos
  obtain ⟨BCh, hBCh_pos, hBCh⟩ := exists_chartSplitting_bounds h 𝒜
  obtain ⟨rBox, hrBox_pos, hrBox_le, hbox⟩ := exists_flowBox_params h 𝒜 (η := 1 / 4) (by norm_num)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨δW, hδW_pos, W, hWc, hW⟩ := exists_compact_thickening_of_isCompact h.2.1
  have hcomp : IsCompact (Set.Icc (-T) T ×ˢ W) := isCompact_Icc.prod hWc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous h.1.contMDiff.continuous.continuousOn)
  obtain ⟨δu, hδu_pos, hδu⟩ := huc (𝒜.δAt / 2) (half_pos 𝒜.δAt_pos)
  let δ₀ : ℝ := min (min (𝒜.δAt / 2) (𝒜.cDist * ρFlow)) (min (δW / 2) (δu / 2))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min (half_pos 𝒜.δAt_pos) (mul_pos 𝒜.cDist_pos hρFlow_pos))
      (lt_min (half_pos hδW_pos) (half_pos hδu_pos))
  let Lloc : ℝ := 𝒜.CNorm * (KA + 1) / 𝒜.cDist
  have hLloc_pos : 0 < Lloc := div_pos (mul_pos hCNorm_pos (by linarith)) 𝒜.cDist_pos
  have hloc_lip : ∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Λ, ∀ y₁ y₂ : M,
      dist y₁ x ≤ δ₀ → dist y₂ x ≤ δ₀ → dist (φ t y₁) (φ t y₂) ≤ Lloc * dist y₁ y₂ := by
    intro t ht x hx y₁ y₂ hy₁ hy₂
    obtain ⟨a, ha⟩ := 𝒜.lebesgue x hx
    obtain ⟨b, hb⟩ := 𝒜.lebesgue (φ t x) (h.mem_of_flow t hx)
    have hxin : x ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
    have hφxin : φ t x ∈ 𝒜.innerSet b := hb (Metric.mem_ball_self 𝒜.δAt_pos)
    have hy₁_in : y₁ ∈ 𝒜.innerSet a := ha (by
      rw [Metric.mem_ball]
      exact hy₁.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt
        (half_lt_self 𝒜.δAt_pos)))
    have hy₂_in : y₂ ∈ 𝒜.innerSet a := ha (by
      rw [Metric.mem_ball]
      exact hy₂.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt
        (half_lt_self 𝒜.δAt_pos)))
    have hy₁_mid : y₁ ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hy₁_in
    have hy₂_mid : y₂ ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hy₂_in
    have hx_mid : x ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hxin
    have hu₁_cb : 𝒜.chart a y₁ ∈ Metric.closedBall (𝒜.chart a x) ρFlow := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := (𝒜.dist_bounds_pts hy₁_mid hx_mid).1
      have h2 : δ₀ ≤ 𝒜.cDist * ρFlow := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : 𝒜.cDist * ‖𝒜.chart a y₁ - 𝒜.chart a x‖ ≤ 𝒜.cDist * ρFlow := h1.trans (hy₁.trans h2)
      exact le_of_mul_le_mul_left h3 𝒜.cDist_pos
    have hu₂_cb : 𝒜.chart a y₂ ∈ Metric.closedBall (𝒜.chart a x) ρFlow := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := (𝒜.dist_bounds_pts hy₂_mid hx_mid).1
      have h2 : δ₀ ≤ 𝒜.cDist * ρFlow := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : 𝒜.cDist * ‖𝒜.chart a y₂ - 𝒜.chart a x‖ ≤ 𝒜.cDist * ρFlow := h1.trans (hy₂.trans h2)
      exact le_of_mul_le_mul_left h3 𝒜.cDist_pos
    have hφy_mid : ∀ y : M, dist y x ≤ δ₀ → φ t y ∈ 𝒜.midSet b := fun y hy ↦ by
      have hxW : x ∈ W := hW x hx (Metric.mem_ball_self hδW_pos)
      have hyW : y ∈ W := hW x hx (by
        rw [Metric.mem_ball]
        exact hy.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
          (half_lt_self hδW_pos)))
      have hdist : dist (t, y) (t, x) < δu := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hy.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hδu_pos))
      have hφd : dist (φ t y) (φ t x) < 𝒜.δAt / 2 := hδu (t, y) ⟨ht, hyW⟩ (t, x) ⟨ht, hxW⟩ hdist
      exact 𝒜.innerSet_sub_midSet b (hb (by
        rw [Metric.mem_ball]; exact hφd.trans (half_lt_self 𝒜.δAt_pos)))
    have hfl := (hflow a b t ht x hx hxin (𝒜.innerSet_sub_midSet b hφxin)
      (𝒜.chart a y₁) hu₁_cb (𝒜.chart a y₂) hu₂_cb).2
    rw [(𝒜.chart a).left_inv (𝒜.midSet_sub_source a hy₁_mid),
      (𝒜.chart a).left_inv (𝒜.midSet_sub_source a hy₂_mid), one_mul] at hfl
    have hfl' : ‖(𝒜.chart b (φ t y₁) - 𝒜.chart b (φ t y₂)) -
        chartFlowDeriv 𝒜 φ a b t x (𝒜.chart a y₁ - 𝒜.chart a y₂)‖ ≤
        ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ := hfl
    have hKA_ab : ‖chartFlowDeriv 𝒜 φ a b t x‖ ≤ KA :=
      hKA a b t ht x hx (𝒜.midSet_sub_outerSet a hx_mid)
        (𝒜.midSet_sub_outerSet b (𝒜.innerSet_sub_midSet b hφxin))
    have hdiff_le : ‖𝒜.chart b (φ t y₁) - 𝒜.chart b (φ t y₂)‖ ≤
        (KA + 1) * ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ := by
      have htri := norm_add_le
        ((𝒜.chart b (φ t y₁) - 𝒜.chart b (φ t y₂)) -
          chartFlowDeriv 𝒜 φ a b t x (𝒜.chart a y₁ - 𝒜.chart a y₂))
        (chartFlowDeriv 𝒜 φ a b t x (𝒜.chart a y₁ - 𝒜.chart a y₂))
      rw [sub_add_cancel] at htri
      have hlin : ‖chartFlowDeriv 𝒜 φ a b t x (𝒜.chart a y₁ - 𝒜.chart a y₂)‖ ≤
          KA * ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ :=
        ((chartFlowDeriv 𝒜 φ a b t x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hKA_ab (norm_nonneg _))
      linarith
    have hchart_le : ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ ≤ dist y₁ y₂ / 𝒜.cDist := by
      rw [le_div_iff₀' 𝒜.cDist_pos]
      exact (𝒜.dist_bounds_pts hy₁_mid hy₂_mid).1
    calc dist (φ t y₁) (φ t y₂)
        ≤ 𝒜.CNorm * ‖𝒜.chart b (φ t y₁) - 𝒜.chart b (φ t y₂)‖ :=
          (𝒜.dist_bounds_pts (hφy_mid y₁ hy₁) (hφy_mid y₂ hy₂)).2
      _ ≤ 𝒜.CNorm * ((KA + 1) * (dist y₁ y₂ / 𝒜.cDist)) :=
          mul_le_mul_of_nonneg_left
            (hdiff_le.trans (mul_le_mul_of_nonneg_left hchart_le (by positivity))) hCNorm_pos.le
      _ = Lloc * dist y₁ y₂ := by dsimp only [Lloc]; ring
  let q0 : M := 𝒜.q ⟨0, 𝒜.L_pos⟩
  obtain ⟨D, hD_bd⟩ := h.2.1.isBounded.subset_closedBall_lt 0 q0
  have hD_nn : ∀ u ∈ Λ, ∀ v ∈ Λ, dist u v ≤ 2 * max D 1 := fun u hu v hv ↦ by
    have h1 : dist u q0 ≤ max D 1 :=
      (Metric.mem_closedBall.mp (hD_bd.2 hu)).trans (le_max_left D 1)
    have h2 : dist v q0 ≤ max D 1 :=
      (Metric.mem_closedBall.mp (hD_bd.2 hv)).trans (le_max_left D 1)
    calc dist u v ≤ dist u q0 + dist q0 v := dist_triangle _ _ _
      _ = dist u q0 + dist v q0 := by rw [dist_comm v]
      _ ≤ 2 * max D 1 := by linarith
  let D0 : ℝ := 2 * max D 1
  have hD0_pos : 0 < D0 := by dsimp only [D0]; positivity
  let Lsp : ℝ := max Lloc (D0 / δ₀)
  have hLsp_pos : 0 < Lsp := lt_of_lt_of_le hLloc_pos (le_max_left _ _)
  let δt : ℝ := min (rBox / (2 * BCh)) (𝒜.rCh / (2 * BCh))
  have hδt_pos : 0 < δt := lt_min (div_pos hrBox_pos (by positivity))
    (div_pos 𝒜.rCh_pos (by positivity))
  let Ltm : ℝ := max (2 * 𝒜.CNorm * BCh) (D0 / δt)
  have hLtm_pos : 0 < Ltm := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨δ₀, Lsp, Ltm, hδ₀_pos, hLsp_pos, hLtm_pos, ?_, ?_, ?_⟩
  · intro t ht x hx y₁ y₂ hy₁ hy₂
    exact (hloc_lip t ht x hx y₁ y₂ hy₁ hy₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro t ht x hx y hy
    by_cases hxy : dist y x ≤ δ₀
    · rw [dist_comm x y]
      exact (hloc_lip t ht x hx x y (by simp [hδ₀_pos.le]) hxy).trans
        (by rw [dist_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · have hgt : δ₀ < dist x y := by rw [dist_comm]; exact lt_of_not_ge hxy
      calc dist (φ t x) (φ t y) ≤ D0 := hD_nn _ (h.mem_of_flow t hx) _ (h.mem_of_flow t hy)
        _ = (D0 / δ₀) * δ₀ := (div_mul_cancel₀ D0 hδ₀_pos.ne').symm
        _ ≤ (D0 / δ₀) * dist x y := mul_le_mul_of_nonneg_left hgt.le (by positivity)
        _ ≤ Lsp * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · intro x hx t₁ t₂
    let z : M := φ t₂ x
    let s : ℝ := t₁ - t₂
    have hzΛ : z ∈ Λ := h.mem_of_flow t₂ hx
    have hφeq : φ t₁ x = φ s z := by
      dsimp only [z, s]; rw [← h.1.add_apply, sub_add_cancel]
    rw [hφeq]
    by_cases hs : |s| ≤ δt
    · obtain ⟨a, ha⟩ := 𝒜.lebesgue z hzΛ
      have hzin : z ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
      have hzmid : z ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hzin
      have hzsrc : z ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hzmid
      have hXbd : ‖chartX 𝒜 X a z‖ ≤ BCh :=
        (hBCh a z hzΛ (𝒜.midSet_sub_outerSet a hzmid)).2.2.2.2
      let w : E := s • chartX 𝒜 X a z
      have hwnorm : ‖w‖ ≤ BCh * |s| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hXbd (abs_nonneg s)
      have hw_rBox : w ∈ Metric.closedBall (0 : E) rBox := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs1 : |s| ≤ rBox / (2 * BCh) := hs.trans (min_le_left _ _)
        calc ‖w‖ ≤ BCh * (rBox / (2 * BCh)) := hwnorm.trans
              (mul_le_mul_of_nonneg_left hs1 hBCh_pos.le)
          _ = rBox / 2 := by field_simp [hBCh_pos.ne']
          _ ≤ rBox := by linarith
      have hφs_eq : flowBox h 𝒜 a z w = φ s z := by
        simpa only [w, zero_add, flowBox_zero h 𝒜 hzsrc] using
          flowBox_add_smul_chartX h 𝒜 hzΛ hzsrc 0 s
      have hfwd := (banach_forward_bounds
        (fun u hu ↦ (hbox a z hzΛ hzmid u hu).2.1)
        (fun u hu ↦ (hbox a z hzΛ hzmid u hu).2.2)
        hw_rBox (Metric.mem_closedBall_self hrBox_pos.le)).2.2
      rw [sub_zero, flowBoxChart_apply, flowBoxChart_zero h 𝒜 hzsrc, hφs_eq] at hfwd
      have hch_le : ‖𝒜.chart a (φ s z) - 𝒜.chart a z‖ ≤ 2 * BCh * |s| := by
        have h1 : (1 + (1 / 4 : ℝ)) * ‖w‖ ≤ 2 * (BCh * |s|) := by nlinarith [norm_nonneg w]
        linarith
      have hch_rCh : ‖𝒜.chart a (φ s z) - 𝒜.chart a z‖ ≤ 𝒜.rCh := by
        have hs2 : |s| ≤ 𝒜.rCh / (2 * BCh) := hs.trans (min_le_right _ _)
        calc ‖𝒜.chart a (φ s z) - 𝒜.chart a z‖ ≤ 2 * BCh * (𝒜.rCh / (2 * BCh)) :=
              hch_le.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
          _ = 𝒜.rCh := by field_simp [hBCh_pos.ne']
      have hφs_src : φ s z ∈ (𝒜.chart a).source := by
        rw [← hφs_eq]; exact (hbox a z hzΛ hzmid w hw_rBox).1
      have hφs_mid : φ s z ∈ 𝒜.midSet a := by
        refine ⟨𝒜.chart a (φ s z), ?_, (𝒜.chart a).left_inv hφs_src⟩
        have := 𝒜.add_mem_mid_of_inner hzin hch_rCh
        rwa [add_sub_cancel] at this
      calc dist (φ s z) z ≤ 𝒜.CNorm * ‖𝒜.chart a (φ s z) - 𝒜.chart a z‖ :=
            (𝒜.dist_bounds_pts hφs_mid hzmid).2
        _ ≤ 𝒜.CNorm * (2 * BCh * |s|) := mul_le_mul_of_nonneg_left hch_le hCNorm_pos.le
        _ = (2 * 𝒜.CNorm * BCh) * |s| := by ring
        _ ≤ Ltm * |s| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg s)
    · have hgt : δt < |s| := lt_of_not_ge hs
      calc dist (φ s z) z ≤ D0 := hD_nn _ (h.mem_of_flow s hzΛ) _ hzΛ
        _ = (D0 / δt) * δt := (div_mul_cancel₀ D0 hδt_pos.ne').symm
        _ ≤ (D0 / δt) * |s| := mul_le_mul_of_nonneg_left hgt.le (by positivity)
        _ ≤ Ltm * |s| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg s)

end FlowLipschitz

/-! ### 2. Open Transverse Disks, Flow-Box Projection, and Open Flow Tubes -/

section FlowBoxProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Open local transverse disk of Euclidean radius `ρ` at `p` in chart `a`. -/
@[expose] public noncomputable def transDiskOpen
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (p : M) (ρ : ℝ) : Set M :=
  (fun v : E ↦ (𝒜.chart a).symm (𝒜.chart a p + v)) ''
    {v : E | chartTimeForm h 𝒜 a p v = 0 ∧ ‖v‖ < ρ}

/-- Transverse flow-box coordinate of `y` relative to `(a, p)` with radius `rBox`. -/
@[expose] public noncomputable def diskCoord
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) : E :=
  chartProjH h 𝒜 a p (flowBoxInv h 𝒜 a p rBox (𝒜.chart a y))

/-- Local time required to flow `y` onto the transverse disk at `(a, p)`. -/
@[expose] public noncomputable def timeToDisk
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) : ℝ :=
  -chartTimeForm h 𝒜 a p (flowBoxInv h 𝒜 a p rBox (𝒜.chart a y))

/-- Flow-box projection of `y` onto the transverse disk at `(a, p)`. -/
@[expose] public noncomputable def projToDisk
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) : M :=
  flowBox h 𝒜 a p (diskCoord h 𝒜 rBox a p y)

/-- Open flow-box neighborhood around `(a, p)` where `diskCoord`, `timeToDisk`, and `projToDisk`
are defined and continuous. -/
@[expose] public noncomputable def flowBoxDomain
    (𝒜 : FlowAtlas gRiem Λ) (rBox ηBox BCh : ℝ) (a : Fin 𝒜.L) (p : M) : Set M :=
  (𝒜.chart a).source ∩
    (𝒜.chart a) ⁻¹' Metric.ball (𝒜.chart a p) ((1 - ηBox) * rBox / max BCh 1)

@[simp] public lemma diskCoord_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) :
    diskCoord h 𝒜 rBox a p y =
      chartProjH h 𝒜 a p (flowBoxInv h 𝒜 a p rBox (𝒜.chart a y)) := rfl

@[simp] public lemma timeToDisk_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) :
    timeToDisk h 𝒜 rBox a p y =
      -chartTimeForm h 𝒜 a p (flowBoxInv h 𝒜 a p rBox (𝒜.chart a y)) := rfl

@[simp] public lemma projToDisk_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a : Fin 𝒜.L) (p y : M) :
    projToDisk h 𝒜 rBox a p y = flowBox h 𝒜 a p (diskCoord h 𝒜 rBox a p y) := rfl

public lemma transDiskOpen_subset_transDisk
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (p : M) (ρ : ℝ) :
    transDiskOpen h 𝒜 a p ρ ⊆ transDisk h 𝒜 a p ρ :=
  Set.image_mono fun _ hv ↦ ⟨hv.1, hv.2.le⟩

public lemma mem_transDisk_iff_flowBox
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (hpsrc : p ∈ (𝒜.chart a).source)
    {ρ : ℝ} {y : M} :
    y ∈ transDisk h 𝒜 a p ρ ↔
      ∃ v : E, chartTimeForm h 𝒜 a p v = 0 ∧ ‖v‖ ≤ ρ ∧ flowBox h 𝒜 a p v = y := by
  constructor
  · rintro ⟨v, ⟨hv0, hvn⟩, rfl⟩
    exact ⟨v, hv0, hvn, flowBox_of_timeForm_zero h 𝒜 hp hpsrc hv0⟩
  · rintro ⟨v, hv0, hvn, rfl⟩
    exact ⟨v, ⟨hv0, hvn⟩, (flowBox_of_timeForm_zero h 𝒜 hp hpsrc hv0).symm⟩

public lemma mem_transDiskOpen_iff_flowBox
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (hpsrc : p ∈ (𝒜.chart a).source)
    {ρ : ℝ} {y : M} :
    y ∈ transDiskOpen h 𝒜 a p ρ ↔
      ∃ v : E, chartTimeForm h 𝒜 a p v = 0 ∧ ‖v‖ < ρ ∧ flowBox h 𝒜 a p v = y := by
  constructor
  · rintro ⟨v, ⟨hv0, hvn⟩, rfl⟩
    exact ⟨v, hv0, hvn, flowBox_of_timeForm_zero h 𝒜 hp hpsrc hv0⟩
  · rintro ⟨v, hv0, hvn, rfl⟩
    exact ⟨v, ⟨hv0, hvn⟩, (flowBox_of_timeForm_zero h 𝒜 hp hpsrc hv0).symm⟩

public lemma transDisk_subset_midSet
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M} (hp : p ∈ 𝒜.innerSet a)
    {ρ : ℝ} (hρ : ρ ≤ 𝒜.rCh) :
    transDisk h 𝒜 a p ρ ⊆ 𝒜.midSet a := by
  rintro _ ⟨v, ⟨_, hvn⟩, rfl⟩
  exact ⟨𝒜.chart a p + v, 𝒜.add_mem_mid_of_inner hp (hvn.trans hρ), rfl⟩

public lemma transDisk_subset_closedBall
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M} (hp : p ∈ 𝒜.innerSet a)
    {ρ : ℝ} (hρ : ρ ≤ 𝒜.rCh) :
    transDisk h 𝒜 a p ρ ⊆ Metric.closedBall p (𝒜.CNorm * ρ) := by
  rintro _ ⟨v, ⟨_, hvn⟩, rfl⟩
  rw [Metric.mem_closedBall]
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hv_cb : 𝒜.chart a p + v ∈ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) :=
    𝒜.add_mem_mid_of_inner hp (hvn.trans hρ)
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp
  have hy_mid : (𝒜.chart a).symm (𝒜.chart a p + v) ∈ 𝒜.midSet a := ⟨_, hv_cb, rfl⟩
  have hch : 𝒜.chart a ((𝒜.chart a).symm (𝒜.chart a p + v)) = 𝒜.chart a p + v :=
    (𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a hv_cb)
  have hb := (𝒜.dist_bounds_pts hy_mid hp_mid).2
  rw [hch, add_sub_cancel_left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hvn hCNorm_pos.le)

public lemma isCompact_transDisk
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {p : M} (hp : p ∈ 𝒜.innerSet a)
    {ρ : ℝ} (hρ : ρ ≤ 𝒜.rCh) :
    IsCompact (transDisk h 𝒜 a p ρ) := by
  let S : Set E := {v : E | chartTimeForm h 𝒜 a p v = 0 ∧ ‖v‖ ≤ ρ}
  have hSc : IsCompact S := by
    have hcl : IsClosed {v : E | chartTimeForm h 𝒜 a p v = 0} :=
      isClosed_singleton.preimage (chartTimeForm h 𝒜 a p).continuous
    have hsub : S = {v : E | chartTimeForm h 𝒜 a p v = 0} ∩ Metric.closedBall (0 : E) ρ := by
      ext v; simp [S, Metric.mem_closedBall, dist_zero_right]
    rw [hsub]
    exact (isCompact_closedBall (0 : E) ρ).inter_left hcl
  refine hSc.image_of_continuousOn ?_
  refine (continuousOn_extChartAt_symm (𝒜.q a)).comp (continuous_const_add _).continuousOn ?_
  intro v hv
  exact 𝒜.closedBall_two_sub_target a (𝒜.add_mem_mid_of_inner hp (hv.2.trans hρ))

omit [FiniteDimensional ℝ E] in
public lemma isOpen_flowBoxDomain
    (𝒜 : FlowAtlas gRiem Λ) (rBox ηBox BCh : ℝ) (a : Fin 𝒜.L) (p : M) :
    IsOpen (flowBoxDomain 𝒜 rBox ηBox BCh a p) :=
  isOpen_extChartAt_preimage' (𝒜.q a) Metric.isOpen_ball

omit [FiniteDimensional ℝ E] in
public lemma ball_subset_flowBoxDomain
    (𝒜 : FlowAtlas gRiem Λ) {rBox ηBox BCh : ℝ} (hrBox : 0 < rBox) (hη : ηBox ≤ 1 / 4)
    {a : Fin 𝒜.L} {p : M} (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a) :
    Metric.ball p (min (𝒜.δAt / 2) (𝒜.cDist * rBox / (4 * max BCh 1))) ⊆
      flowBoxDomain 𝒜 rBox ηBox BCh a p := by
  intro y hy
  rw [Metric.mem_ball] at hy
  have hB1 : 0 < max BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hy_in : y ∈ 𝒜.innerSet a := ha (by
    rw [Metric.mem_ball]
    exact hy.trans_le ((min_le_left _ _).trans (half_le_self 𝒜.δAt_pos.le)))
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hy_mid : y ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hy_in
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp_in
  refine ⟨𝒜.midSet_sub_source a hy_mid, ?_⟩
  change 𝒜.chart a y ∈ Metric.ball (𝒜.chart a p) ((1 - ηBox) * rBox / max BCh 1)
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : 𝒜.cDist * ‖𝒜.chart a y - 𝒜.chart a p‖ ≤ dist y p := (𝒜.dist_bounds_pts hy_mid hp_mid).1
  have h2 : dist y p < 𝒜.cDist * rBox / (4 * max BCh 1) := hy.trans_le (min_le_right _ _)
  have h3 : ‖𝒜.chart a y - 𝒜.chart a p‖ < rBox / (4 * max BCh 1) := by
    have : 𝒜.cDist * ‖𝒜.chart a y - 𝒜.chart a p‖ < 𝒜.cDist * (rBox / (4 * max BCh 1)) := by
      calc 𝒜.cDist * ‖𝒜.chart a y - 𝒜.chart a p‖ ≤ dist y p := h1
        _ < 𝒜.cDist * rBox / (4 * max BCh 1) := h2
        _ = 𝒜.cDist * (rBox / (4 * max BCh 1)) := by ring
    exact lt_of_mul_lt_mul_left this 𝒜.cDist_pos.le
  have h4 : rBox / (4 * max BCh 1) < (1 - ηBox) * rBox / max BCh 1 := by
    rw [show rBox / (4 * max BCh 1) = (1 / 4) * rBox / max BCh 1 by ring]
    exact div_lt_div_of_pos_right (by nlinarith) hB1
  exact h3.trans h4

/-- Core flow-box projection identities and continuity on `flowBoxDomain`. -/
public lemma flowBoxDomain_props
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a) :
    let Ω := flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p
    (∀ y ∈ Ω,
      chartTimeForm h 𝒜 a p (diskCoord h 𝒜 P.rBox a p y) = 0 ∧
      ‖diskCoord h 𝒜 P.rBox a p y‖ < P.rBox ∧
      projToDisk h 𝒜 P.rBox a p y ∈ 𝒜.midSet a ∧
      φ (timeToDisk h 𝒜 P.rBox a p y) y = projToDisk h 𝒜 P.rBox a p y) ∧
    ContinuousOn (diskCoord h 𝒜 P.rBox a p) Ω ∧
    ContinuousOn (timeToDisk h 𝒜 P.rBox a p) Ω ∧
    ContinuousOn (projToDisk h 𝒜 P.rBox a p) Ω := by
  intro Ω
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp_in
  have hp_O : p ∈ 𝒜.outerSet a := 𝒜.midSet_sub_outerSet a hp_mid
  have hp_src : p ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hp_mid
  have hnb := P.norm_bounds a p hp hp_O
  have hbox := P.flowBox_params a p hp hp_mid
  have h0 : flowBoxChart h 𝒜 a p 0 = 𝒜.chart a p := flowBoxChart_zero h 𝒜 hp_src
  have hη1 : P.ηBox < 1 := by linarith [P.ηBox_le]
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1m_pos : 0 < 1 - P.ηBox := by linarith [P.ηBox_le]
  have hinv_cb : ∀ y ∈ Ω, 𝒜.chart a y ∈
      Metric.closedBall (𝒜.chart a p) ((1 - P.ηBox) * P.rBox) := fun y hy ↦ by
    have hlt : dist (𝒜.chart a y) (𝒜.chart a p) < (1 - P.ηBox) * P.rBox / max P.BCh 1 :=
      Metric.mem_ball.mp hy.2
    rw [Metric.mem_closedBall]
    exact hlt.le.trans (div_le_self (mul_nonneg h1m_pos.le P.rBox_pos.le) (le_max_right _ _))
  have hinv_lt : ∀ y ∈ Ω, ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y)‖ < P.rBox / max P.BCh 1 :=
    fun y hy ↦ by
      have hbd := (banachInv_bounds h0 P.rBox_pos P.ηBox_pos.le hη1
        (fun w hw ↦ (hbox w hw).2.1) (fun w hw ↦ (hbox w hw).2.2)
        (hinv_cb y hy) (Metric.mem_closedBall_self (mul_nonneg h1m_pos.le P.rBox_pos.le))).1
      rw [banachInv_center h0 P.rBox_pos P.ηBox_pos.le hη1
        (fun w hw ↦ (hbox w hw).2.1) (fun w hw ↦ (hbox w hw).2.2), sub_zero] at hbd
      have hlt : ‖𝒜.chart a y - 𝒜.chart a p‖ < (1 - P.ηBox) * P.rBox / max P.BCh 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      calc ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y)‖
          ≤ (1 - P.ηBox)⁻¹ * ‖𝒜.chart a y - 𝒜.chart a p‖ := hbd
        _ < (1 - P.ηBox)⁻¹ * ((1 - P.ηBox) * P.rBox / max P.BCh 1) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr h1m_pos)
        _ = P.rBox / max P.BCh 1 := by field_simp [h1m_pos.ne']
  have hprops : ∀ y ∈ Ω,
      chartTimeForm h 𝒜 a p (diskCoord h 𝒜 P.rBox a p y) = 0 ∧
      ‖diskCoord h 𝒜 P.rBox a p y‖ < P.rBox ∧
      projToDisk h 𝒜 P.rBox a p y ∈ 𝒜.midSet a ∧
      φ (timeToDisk h 𝒜 P.rBox a p y) y = projToDisk h 𝒜 P.rBox a p y := by
    intro y hy
    let w : E := flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y)
    have h0_dc : chartTimeForm h 𝒜 a p (diskCoord h 𝒜 P.rBox a p y) = 0 :=
      chartTimeForm_chartProjH h 𝒜 hp hp_src w
    have hdc_lt : ‖diskCoord h 𝒜 P.rBox a p y‖ < P.rBox := by
      have h1 : ‖chartProjH h 𝒜 a p w‖ ≤ P.BCh * ‖w‖ :=
        ((chartProjH h 𝒜 a p).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right hnb.2.2.2.2.1 (norm_nonneg w))
      calc ‖diskCoord h 𝒜 P.rBox a p y‖ ≤ P.BCh * ‖w‖ := h1
        _ ≤ max P.BCh 1 * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
        _ < max P.BCh 1 * (P.rBox / max P.BCh 1) :=
            mul_lt_mul_of_pos_left (hinv_lt y hy) hB1_pos
        _ = P.rBox := mul_div_cancel₀ P.rBox hB1_pos.ne'
    have hproj_mid : projToDisk h 𝒜 P.rBox a p y ∈ 𝒜.midSet a := by
      rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 hp hp_src h0_dc]
      exact ⟨𝒜.chart a p + diskCoord h 𝒜 P.rBox a p y,
        𝒜.add_mem_mid_of_inner hp_in (hdc_lt.le.trans P.rBox_le_rCh), rfl⟩
    have hw_mem : w ∈ Metric.closedBall (0 : E) P.rBox :=
      banachInv_mem h0 P.rBox_pos P.ηBox_pos.le hη1
        (fun u hu ↦ (hbox u hu).2.1) (fun u hu ↦ (hbox u hu).2.2) (hinv_cb y hy)
    have hFw : flowBoxChart h 𝒜 a p w = 𝒜.chart a y :=
      apply_banachInv h0 P.rBox_pos P.ηBox_pos.le hη1
        (fun u hu ↦ (hbox u hu).2.1) (fun u hu ↦ (hbox u hu).2.2) (hinv_cb y hy)
    have hbox_eq : flowBox h 𝒜 a p w = y := by
      have h1 := congrArg (𝒜.chart a).symm hFw
      rw [flowBoxChart_apply, (𝒜.chart a).left_inv (hbox w hw_mem).1,
        (𝒜.chart a).left_inv hy.1] at h1
      exact h1
    have hdecomp : w = diskCoord h 𝒜 P.rBox a p y +
        (-timeToDisk h 𝒜 P.rBox a p y) • chartX 𝒜 X a p := by
      simpa only [diskCoord_eq, timeToDisk_eq, neg_neg] using (chart_decomp h 𝒜 hp hp_src w).symm
    have hshift : φ (-timeToDisk h 𝒜 P.rBox a p y) (projToDisk h 𝒜 P.rBox a p y) = y := by
      rw [projToDisk_eq, ← flowBox_add_smul_chartX h 𝒜 hp hp_src, ← hdecomp, hbox_eq]
    have hφ : φ (timeToDisk h 𝒜 P.rBox a p y) y = projToDisk h 𝒜 P.rBox a p y := by
      have h1 := congrArg (φ (timeToDisk h 𝒜 P.rBox a p y)) hshift
      rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply] at h1
      exact h1.symm
    exact ⟨h0_dc, hdc_lt, hproj_mid, hφ⟩
  have hcont_inv : ContinuousOn (fun y : M ↦ flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y)) Ω := by
    have hcont_ch : ContinuousOn (𝒜.chart a) Ω :=
      (continuousOn_extChartAt (𝒜.q a)).mono fun _ hy ↦ by
        simpa only [FlowAtlas.chart_eq, extChartAt_source] using hy.1
    have hlip_inv : ContinuousOn (flowBoxInv h 𝒜 a p P.rBox)
        (Metric.closedBall (𝒜.chart a p) ((1 - P.ηBox) * P.rBox)) := by
      refine Metric.continuousOn_iff.mpr fun z hz ε hε ↦
        ⟨(1 - P.ηBox) * ε, mul_pos h1m_pos hε, fun z' hz' hdz ↦ ?_⟩
      rw [dist_eq_norm] at hdz ⊢
      have hbd := (banachInv_bounds h0 P.rBox_pos P.ηBox_pos.le hη1
        (fun w hw ↦ (hbox w hw).2.1) (fun w hw ↦ (hbox w hw).2.2) hz' hz).1
      calc ‖flowBoxInv h 𝒜 a p P.rBox z' - flowBoxInv h 𝒜 a p P.rBox z‖
          ≤ (1 - P.ηBox)⁻¹ * ‖z' - z‖ := hbd
        _ < (1 - P.ηBox)⁻¹ * ((1 - P.ηBox) * ε) := mul_lt_mul_of_pos_left hdz (inv_pos.mpr h1m_pos)
        _ = ε := inv_mul_cancel_left₀ h1m_pos.ne' ε
    exact hlip_inv.comp hcont_ch hinv_cb
  have hcont_dc : ContinuousOn (diskCoord h 𝒜 P.rBox a p) Ω :=
    (chartProjH h 𝒜 a p).continuous.comp_continuousOn hcont_inv
  have hcont_tm : ContinuousOn (timeToDisk h 𝒜 P.rBox a p) Ω :=
    ((chartTimeForm h 𝒜 a p).continuous.comp_continuousOn hcont_inv).neg
  have hcont_pr : ContinuousOn (projToDisk h 𝒜 P.rBox a p) Ω := by
    have hcomp : ContinuousOn (fun y : M ↦ (𝒜.chart a).symm
        (𝒜.chart a p + diskCoord h 𝒜 P.rBox a p y)) Ω :=
      (continuousOn_extChartAt_symm (𝒜.q a)).comp (continuousOn_const.add hcont_dc) fun y hy ↦
        𝒜.closedBall_two_sub_target a
          (𝒜.add_mem_mid_of_inner hp_in ((hprops y hy).2.1.le.trans P.rBox_le_rCh))
    exact hcomp.congr fun y hy ↦ by
      rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 hp hp_src (hprops y hy).1]
  exact ⟨hprops, hcont_dc, hcont_tm, hcont_pr⟩

/-- Quantitative Lipschitz and size estimates for `diskCoord`, `timeToDisk`, and `projToDisk` on
`ball p (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)))`. -/
public lemma projToDisk_lipschitz_on_ball
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {y₁ y₂ : M}
    (hy₁ : y₁ ∈ Metric.ball p (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))))
    (hy₂ : y₂ ∈ Metric.ball p (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)))) :
    ‖diskCoord h 𝒜 P.rBox a p y₁ - diskCoord h 𝒜 P.rBox a p y₂‖ ≤
      (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ ∧
    |timeToDisk h 𝒜 P.rBox a p y₁ - timeToDisk h 𝒜 P.rBox a p y₂| ≤
      (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ ∧
    dist (projToDisk h 𝒜 P.rBox a p y₁) (projToDisk h 𝒜 P.rBox a p y₂) ≤
      (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_mid : p ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hp_in
  have hp_O : p ∈ 𝒜.outerSet a := 𝒜.midSet_sub_outerSet a hp_mid
  have hp_src : p ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hp_mid
  have hnb := P.norm_bounds a p hp hp_O
  have hbox := P.flowBox_params a p hp hp_mid
  have h0 : flowBoxChart h 𝒜 a p 0 = 𝒜.chart a p := flowBoxChart_zero h 𝒜 hp_src
  have hη1 : P.ηBox < 1 := by linarith [P.ηBox_le]
  have h1m_pos : 0 < 1 - P.ηBox := by linarith [P.ηBox_le]
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hΩ₁ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le ha hy₁
  have hΩ₂ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le ha hy₂
  have hcb : ∀ y, y ∈ flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p →
      𝒜.chart a y ∈ Metric.closedBall (𝒜.chart a p) ((1 - P.ηBox) * P.rBox) := fun y hy ↦ by
    rw [Metric.mem_closedBall]
    exact (Metric.mem_ball.mp hy.2).le.trans
      (div_le_self (mul_nonneg h1m_pos.le P.rBox_pos.le) (le_max_right _ _))
  have hy₁_mid : y₁ ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a (ha (by
    rw [Metric.mem_ball] at hy₁ ⊢
    exact hy₁.trans_le ((min_le_left _ _).trans (half_le_self 𝒜.δAt_pos.le))))
  have hy₂_mid : y₂ ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a (ha (by
    rw [Metric.mem_ball] at hy₂ ⊢
    exact hy₂.trans_le ((min_le_left _ _).trans (half_le_self 𝒜.δAt_pos.le))))
  have hinv_bd := (banachInv_bounds h0 P.rBox_pos P.ηBox_pos.le hη1
    (fun w hw ↦ (hbox w hw).2.1) (fun w hw ↦ (hbox w hw).2.2)
    (hcb y₁ hΩ₁) (hcb y₂ hΩ₂)).1
  have hinv2 : (1 - P.ηBox)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1m_pos (by norm_num)]; linarith [P.ηBox_le]
  have hch_d : ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ ≤ dist y₁ y₂ / 𝒜.cDist := by
    rw [le_div_iff₀' 𝒜.cDist_pos]; exact (𝒜.dist_bounds_pts hy₁_mid hy₂_mid).1
  have hw_d : ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
      flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂)‖ ≤ (2 / 𝒜.cDist) * dist y₁ y₂ := by
    calc ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) - flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂)‖
        ≤ (1 - P.ηBox)⁻¹ * ‖𝒜.chart a y₁ - 𝒜.chart a y₂‖ := hinv_bd
      _ ≤ 2 * (dist y₁ y₂ / 𝒜.cDist) := mul_le_mul hinv2 hch_d (norm_nonneg _) (by norm_num)
      _ = (2 / 𝒜.cDist) * dist y₁ y₂ := by ring
  have hdc : ‖diskCoord h 𝒜 P.rBox a p y₁ - diskCoord h 𝒜 P.rBox a p y₂‖ ≤
      (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by
    rw [diskCoord_eq, diskCoord_eq, ← map_sub]
    calc ‖chartProjH h 𝒜 a p (flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
            flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂))‖
        ≤ P.BCh * ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
            flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂)‖ :=
          ((chartProjH h 𝒜 a p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hnb.2.2.2.2.1 (norm_nonneg _))
      _ ≤ P.BCh * ((2 / 𝒜.cDist) * dist y₁ y₂) := mul_le_mul_of_nonneg_left hw_d P.BCh_pos.le
      _ = (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by ring
  have htm : |timeToDisk h 𝒜 P.rBox a p y₁ - timeToDisk h 𝒜 P.rBox a p y₂| ≤
      (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by
    rw [timeToDisk_eq, timeToDisk_eq, show -chartTimeForm h 𝒜 a p
        (flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁)) -
      -chartTimeForm h 𝒜 a p (flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂)) =
      -(chartTimeForm h 𝒜 a p (flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
        flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂))) by rw [map_sub]; ring, abs_neg,
      ← Real.norm_eq_abs]
    calc ‖chartTimeForm h 𝒜 a p (flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
            flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂))‖
        ≤ P.BCh * ‖flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₁) -
            flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a y₂)‖ :=
          ((chartTimeForm h 𝒜 a p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hnb.2.2.2.2.2.1 (norm_nonneg _))
      _ ≤ P.BCh * ((2 / 𝒜.cDist) * dist y₁ y₂) := mul_le_mul_of_nonneg_left hw_d P.BCh_pos.le
      _ = (2 * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by ring
  have hpr_props := (flowBoxDomain_props P hp ha).1
  have hpr₁ := hpr_props y₁ hΩ₁
  have hpr₂ := hpr_props y₂ hΩ₂
  have hch_pr : ∀ y (hΩ : y ∈ flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p),
      𝒜.chart a (projToDisk h 𝒜 P.rBox a p y) = 𝒜.chart a p + diskCoord h 𝒜 P.rBox a p y := by
    intro y hΩ
    have hp' := hpr_props y hΩ
    rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 hp hp_src hp'.1]
    exact (𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a
      (𝒜.add_mem_mid_of_inner hp_in (hp'.2.1.le.trans P.rBox_le_rCh)))
  have hpr : dist (projToDisk h 𝒜 P.rBox a p y₁) (projToDisk h 𝒜 P.rBox a p y₂) ≤
      (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by
    have hb := (𝒜.dist_bounds_pts hpr₁.2.2.1 hpr₂.2.2.1).2
    rw [hch_pr y₁ hΩ₁, hch_pr y₂ hΩ₂, add_sub_add_left_eq_sub] at hb
    calc dist (projToDisk h 𝒜 P.rBox a p y₁) (projToDisk h 𝒜 P.rBox a p y₂)
        ≤ 𝒜.CNorm * ‖diskCoord h 𝒜 P.rBox a p y₁ - diskCoord h 𝒜 P.rBox a p y₂‖ := hb
      _ ≤ 𝒜.CNorm * ((2 * P.BCh / 𝒜.cDist) * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left hdc hCNorm_pos.le
      _ = (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist y₁ y₂ := by ring
  exact ⟨hdc, htm, hpr⟩

/-- Exact evaluation of `diskCoord`, `timeToDisk`, and `projToDisk` at `φ s (flowBox a p v)`. -/
public lemma projToDisk_flow_flowBox
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {v : E} (hv0 : chartTimeForm h 𝒜 a p v = 0) (hv : ‖v‖ ≤ P.rBox / 4)
    {s : ℝ} (hs : |s| ≤ P.rBox / (4 * max P.BCh 1)) :
    diskCoord h 𝒜 P.rBox a p (φ s (flowBox h 𝒜 a p v)) = v ∧
    timeToDisk h 𝒜 P.rBox a p (φ s (flowBox h 𝒜 a p v)) = -s ∧
    projToDisk h 𝒜 P.rBox a p (φ s (flowBox h 𝒜 a p v)) = flowBox h 𝒜 a p v := by
  obtain ⟨hp_in, hp_mid, hp_src⟩ := chart_inner_mid_src 𝒜 ha
  have hnb := P.norm_bounds a p hp (𝒜.midSet_sub_outerSet a hp_mid)
  have hbox := P.flowBox_params a p hp hp_mid
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let w : E := v + s • chartX 𝒜 X a p
  have hw_le : ‖w‖ ≤ P.rBox / 2 := by
    have hX : ‖s • chartX 𝒜 X a p‖ ≤ P.rBox / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖chartX 𝒜 X a p‖ ≤ (P.rBox / (4 * max P.BCh 1)) * max P.BCh 1 :=
            mul_le_mul hs (hnb.2.2.2.2.2.2.trans (le_max_left _ _)) (norm_nonneg _)
              (by positivity [P.rBox_pos])
        _ = P.rBox / 4 := by field_simp [hB1_pos.ne']
    calc ‖w‖ ≤ ‖v‖ + ‖s • chartX 𝒜 X a p‖ := norm_add_le _ _
      _ ≤ P.rBox / 4 + P.rBox / 4 := add_le_add hv hX
      _ = P.rBox / 2 := by ring
  have hw_cb : w ∈ Metric.closedBall (0 : E) P.rBox := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [P.rBox_pos]
  have h0 : flowBoxChart h 𝒜 a p 0 = 𝒜.chart a p := flowBoxChart_zero h 𝒜 hp_src
  have hFw_cb : flowBoxChart h 𝒜 a p w ∈
      Metric.closedBall (𝒜.chart a p) ((1 - P.ηBox) * P.rBox) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← h0]
    have hfwd := (banach_forward_bounds (fun u hu ↦ (hbox u hu).2.1)
      (fun u hu ↦ (hbox u hu).2.2) hw_cb (Metric.mem_closedBall_self P.rBox_pos.le)).2.2
    rw [sub_zero] at hfwd
    calc ‖flowBoxChart h 𝒜 a p w - flowBoxChart h 𝒜 a p 0‖
        ≤ (1 + P.ηBox) * ‖w‖ := hfwd
      _ ≤ (5 / 4) * (P.rBox / 2) := by nlinarith [P.ηBox_le, P.rBox_pos, norm_nonneg w]
      _ ≤ (1 - P.ηBox) * P.rBox := by nlinarith [P.ηBox_le, P.rBox_pos]
  have hinv : flowBoxInv h 𝒜 a p P.rBox (𝒜.chart a (φ s (flowBox h 𝒜 a p v))) = w := by
    rw [← flowBox_add_smul_chartX h 𝒜 hp hp_src v s]
    exact banachInv_apply h0 P.rBox_pos P.ηBox_pos.le (by linarith [P.ηBox_le])
      (fun u hu ↦ (hbox u hu).2.1) (fun u hu ↦ (hbox u hu).2.2) hw_cb hFw_cb
  have hdc : diskCoord h 𝒜 P.rBox a p (φ s (flowBox h 𝒜 a p v)) = v := by
    rw [diskCoord_eq, hinv]
    simp only [w, map_add, map_smul, chartProjH_chartX h 𝒜 hp hp_src, smul_zero, add_zero,
      chartProjH_of_timeForm_zero h 𝒜 hp hp_src hv0]
  have htm : timeToDisk h 𝒜 P.rBox a p (φ s (flowBox h 𝒜 a p v)) = -s := by
    rw [timeToDisk_eq, hinv]
    simp only [w, map_add, map_smul, hv0, zero_add, chartTimeForm_chartX h 𝒜 hp hp_src,
      smul_eq_mul, mul_one]
  exact ⟨hdc, htm, by rw [projToDisk_eq, hdc]⟩

/-- Quantitative transverse separation on `transDisk a p (P.rBox / 4)` under small flow shifts. -/
public lemma dist_on_transDisk_le_of_flow_shift
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {w₁ w₂ : M} (hw₁ : w₁ ∈ transDisk h 𝒜 a p (P.rBox / 4))
    (hw₂ : w₂ ∈ transDisk h 𝒜 a p (P.rBox / 4))
    {s : ℝ} (hs : |s| ≤ P.rBox / (4 * max P.BCh 1)) :
    |s| ≤ (2 * P.BCh / 𝒜.cDist) * dist (φ s w₂) w₁ ∧
    dist w₂ w₁ ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist (φ s w₂) w₁ := by
  obtain ⟨hp_in, hp_mid, hp_src⟩ := chart_inner_mid_src 𝒜 ha
  have hnb := P.norm_bounds a p hp (𝒜.midSet_sub_outerSet a hp_mid)
  have hbox := P.flowBox_params a p hp hp_mid
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  obtain ⟨v₁, hv₁0, hv₁n, rfl⟩ := (mem_transDisk_iff_flowBox h 𝒜 hp hp_src).mp hw₁
  obtain ⟨v₂, hv₂0, hv₂n, rfl⟩ := (mem_transDisk_iff_flowBox h 𝒜 hp hp_src).mp hw₂
  let u : E := v₂ + s • chartX 𝒜 X a p
  have hu_le : ‖u‖ ≤ P.rBox / 2 := by
    have hX : ‖s • chartX 𝒜 X a p‖ ≤ P.rBox / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖chartX 𝒜 X a p‖ ≤ (P.rBox / (4 * max P.BCh 1)) * max P.BCh 1 :=
            mul_le_mul hs (hnb.2.2.2.2.2.2.trans (le_max_left _ _)) (norm_nonneg _)
              (by positivity [P.rBox_pos])
        _ = P.rBox / 4 := by field_simp [hB1_pos.ne']
    calc ‖u‖ ≤ ‖v₂‖ + ‖s • chartX 𝒜 X a p‖ := norm_add_le _ _
      _ ≤ P.rBox / 4 + P.rBox / 4 := add_le_add hv₂n hX
      _ = P.rBox / 2 := by ring
  have hu_cb : u ∈ Metric.closedBall (0 : E) P.rBox := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [P.rBox_pos]
  have hv₁_cb : v₁ ∈ Metric.closedBall (0 : E) P.rBox := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [P.rBox_pos]
  have hφ_eq : flowBox h 𝒜 a p u = φ s (flowBox h 𝒜 a p v₂) :=
    flowBox_add_smul_chartX h 𝒜 hp hp_src v₂ s
  have hfwd0 := (banach_forward_bounds (fun w hw ↦ (hbox w hw).2.1)
    (fun w hw ↦ (hbox w hw).2.2) hu_cb (Metric.mem_closedBall_self P.rBox_pos.le)).2.2
  rw [sub_zero, flowBoxChart_zero h 𝒜 hp_src, flowBoxChart_apply, hφ_eq] at hfwd0
  have hch_u : ‖𝒜.chart a (φ s (flowBox h 𝒜 a p v₂)) - 𝒜.chart a p‖ ≤ 𝒜.rCh := by
    calc ‖𝒜.chart a (φ s (flowBox h 𝒜 a p v₂)) - 𝒜.chart a p‖
        ≤ (1 + P.ηBox) * ‖u‖ := hfwd0
      _ ≤ (5 / 4) * (P.rBox / 2) := by nlinarith [P.ηBox_le, P.rBox_pos, norm_nonneg u]
      _ ≤ P.rBox := by linarith [P.rBox_pos]
      _ ≤ 𝒜.rCh := P.rBox_le_rCh
  have hφ_src : φ s (flowBox h 𝒜 a p v₂) ∈ (𝒜.chart a).source := by
    rw [← hφ_eq]; exact (hbox u hu_cb).1
  have hφ_mid : φ s (flowBox h 𝒜 a p v₂) ∈ 𝒜.midSet a := by
    refine ⟨𝒜.chart a (φ s (flowBox h 𝒜 a p v₂)), ?_, (𝒜.chart a).left_inv hφ_src⟩
    have := 𝒜.add_mem_mid_of_inner hp_in hch_u
    rwa [add_sub_cancel] at this
  have hw₁_mid : flowBox h 𝒜 a p v₁ ∈ 𝒜.midSet a :=
    transDisk_subset_midSet h 𝒜 hp_in (by linarith [P.rBox_pos, P.rBox_le_rCh]) hw₁
  have hw₂_mid : flowBox h 𝒜 a p v₂ ∈ 𝒜.midSet a :=
    transDisk_subset_midSet h 𝒜 hp_in (by linarith [P.rBox_pos, P.rBox_le_rCh]) hw₂
  have hfwd := (banach_forward_bounds (fun w hw ↦ (hbox w hw).2.1)
    (fun w hw ↦ (hbox w hw).2.2) hu_cb hv₁_cb).2.1
  rw [flowBoxChart_apply, flowBoxChart_apply, hφ_eq] at hfwd
  have h1m : (1 / 2 : ℝ) ≤ 1 - P.ηBox := by linarith [P.ηBox_le]
  have huv_le : ‖u - v₁‖ ≤ (2 / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂))
      (flowBox h 𝒜 a p v₁) := by
    have hch_d : ‖𝒜.chart a (φ s (flowBox h 𝒜 a p v₂)) - 𝒜.chart a (flowBox h 𝒜 a p v₁)‖ ≤
        dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) / 𝒜.cDist := by
      rw [le_div_iff₀' 𝒜.cDist_pos]; exact (𝒜.dist_bounds_pts hφ_mid hw₁_mid).1
    have h1 : (1 / 2) * ‖u - v₁‖ ≤ dist (φ s (flowBox h 𝒜 a p v₂))
        (flowBox h 𝒜 a p v₁) / 𝒜.cDist :=
      (mul_le_mul_of_nonneg_right h1m (norm_nonneg _)).trans (hfwd.trans hch_d)
    linarith [show (2 / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) =
      2 * (dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) / 𝒜.cDist) by ring]
  have hs_eq : chartTimeForm h 𝒜 a p (u - v₁) = s := by
    simp only [u, map_sub, map_add, map_smul, hv₁0, hv₂0, chartTimeForm_chartX h 𝒜 hp hp_src,
      zero_add, sub_zero, smul_eq_mul, mul_one]
  have hv_eq : chartProjH h 𝒜 a p (u - v₁) = v₂ - v₁ := by
    simp only [u, map_sub, map_add, map_smul, chartProjH_chartX h 𝒜 hp hp_src, smul_zero, add_zero,
      chartProjH_of_timeForm_zero h 𝒜 hp hp_src hv₁0,
      chartProjH_of_timeForm_zero h 𝒜 hp hp_src hv₂0]
  have hs_bd : |s| ≤ (2 * P.BCh / 𝒜.cDist) *
      dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) := by
    conv_lhs => rw [← hs_eq, ← Real.norm_eq_abs]
    calc ‖chartTimeForm h 𝒜 a p (u - v₁)‖ ≤ P.BCh * ‖u - v₁‖ :=
          ((chartTimeForm h 𝒜 a p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hnb.2.2.2.2.2.1 (norm_nonneg _))
      _ ≤ P.BCh * ((2 / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁)) :=
          mul_le_mul_of_nonneg_left huv_le P.BCh_pos.le
      _ = (2 * P.BCh / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) := by ring
  have hv_bd : ‖v₂ - v₁‖ ≤ (2 * P.BCh / 𝒜.cDist) *
      dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) := by
    rw [← hv_eq]
    calc ‖chartProjH h 𝒜 a p (u - v₁)‖ ≤ P.BCh * ‖u - v₁‖ :=
          ((chartProjH h 𝒜 a p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hnb.2.2.2.2.1 (norm_nonneg _))
      _ ≤ P.BCh * ((2 / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁)) :=
          mul_le_mul_of_nonneg_left huv_le P.BCh_pos.le
      _ = (2 * P.BCh / 𝒜.cDist) * dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) := by ring
  have hd_bd : dist (flowBox h 𝒜 a p v₂) (flowBox h 𝒜 a p v₁) ≤ 𝒜.CNorm * ‖v₂ - v₁‖ := by
    have hb := (𝒜.dist_bounds_pts hw₂_mid hw₁_mid).2
    have hc₁ : 𝒜.chart a (flowBox h 𝒜 a p v₁) = 𝒜.chart a p + v₁ := by
      rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₁0]
      exact (𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a
        (𝒜.add_mem_mid_of_inner hp_in (by linarith [P.rBox_pos, P.rBox_le_rCh])))
    have hc₂ : 𝒜.chart a (flowBox h 𝒜 a p v₂) = 𝒜.chart a p + v₂ := by
      rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₂0]
      exact (𝒜.chart a).right_inv (𝒜.closedBall_two_sub_target a
        (𝒜.add_mem_mid_of_inner hp_in (by linarith [P.rBox_pos, P.rBox_le_rCh])))
    rwa [hc₁, hc₂, add_sub_add_left_eq_sub] at hb
  refine ⟨hs_bd, ?_⟩
  calc dist (flowBox h 𝒜 a p v₂) (flowBox h 𝒜 a p v₁) ≤ 𝒜.CNorm * ‖v₂ - v₁‖ := hd_bd
    _ ≤ 𝒜.CNorm * ((2 * P.BCh / 𝒜.cDist) *
        dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁)) :=
        mul_le_mul_of_nonneg_left hv_bd hCNorm_pos.le
    _ = (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) *
        dist (φ s (flowBox h 𝒜 a p v₂)) (flowBox h 𝒜 a p v₁) := by ring

/-- Exact flow-tube identity and openness for `transDiskOpen a p ρ`. -/
public lemma isOpen_flowTube_transDiskOpen
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {ρ ε : ℝ} (hρ : ρ ≤ P.rBox / (4 * max P.BCh 1))
    (hε : ε ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1)) :
    (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ) =
      {z ∈ flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p |
        ‖diskCoord h 𝒜 P.rBox a p z‖ < ρ ∧ |timeToDisk h 𝒜 P.rBox a p z| < ε} ∧
    IsOpen (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ) := by
  obtain ⟨hp_in, hp_mid, hp_src⟩ := chart_inner_mid_src 𝒜 ha
  have hnb := P.norm_bounds a p hp (𝒜.midSet_sub_outerSet a hp_mid)
  have hbox := P.flowBox_params a p hp hp_mid
  have hB1_ge : 1 ≤ max P.BCh 1 := le_max_right _ _
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos hB1_ge
  have hfp := flowBoxDomain_props P hp ha
  have heq : (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ) =
      {z ∈ flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p |
        ‖diskCoord h 𝒜 P.rBox a p z‖ < ρ ∧ |timeToDisk h 𝒜 P.rBox a p z| < ε} := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨v, hv0, hvn, rfl⟩ := (mem_transDiskOpen_iff_flowBox h 𝒜 hp hp_src).mp hy
      have hs_abs : |s| < ε := abs_lt.mpr hs
      have hv_rBox : ‖v‖ ≤ P.rBox / 4 := hvn.le.trans (hρ.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [P.rBox_pos]))
      have hs_rBox : |s| ≤ P.rBox / (4 * max P.BCh 1) := hs_abs.le.trans (hε.trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 := le_mul_of_one_le_right hB1_pos.le hB1_ge
        nlinarith [P.rBox_pos]))
      have hpr := projToDisk_flow_flowBox P hp ha hv0 hv_rBox hs_rBox
      let w : E := v + s • chartX 𝒜 X a p
      have hw_lt : ‖w‖ < P.rBox / (2 * max P.BCh 1) := by
        have hX : ‖s • chartX 𝒜 X a p‖ < P.rBox / (4 * max P.BCh 1) := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |s| * ‖chartX 𝒜 X a p‖ ≤ |s| * max P.BCh 1 :=
                mul_le_mul_of_nonneg_left (hnb.2.2.2.2.2.2.trans (le_max_left _ _)) (abs_nonneg s)
            _ < ε * max P.BCh 1 := mul_lt_mul_of_pos_right hs_abs hB1_pos
            _ ≤ (P.rBox / (4 * max P.BCh 1 * max P.BCh 1)) * max P.BCh 1 :=
                mul_le_mul_of_nonneg_right hε hB1_pos.le
            _ = P.rBox / (4 * max P.BCh 1) := by field_simp [hB1_pos.ne']
        calc ‖w‖ ≤ ‖v‖ + ‖s • chartX 𝒜 X a p‖ := norm_add_le _ _
          _ < P.rBox / (4 * max P.BCh 1) + P.rBox / (4 * max P.BCh 1) :=
              add_lt_add (lt_of_lt_of_le hvn hρ) hX
          _ = P.rBox / (2 * max P.BCh 1) := by ring
      have hw_cb : w ∈ Metric.closedBall (0 : E) P.rBox := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : P.rBox / (2 * max P.BCh 1) ≤ P.rBox :=
          div_le_self P.rBox_pos.le (by linarith)
        exact hw_lt.le.trans h1
      have hφ_eq : flowBox h 𝒜 a p w = φ s (flowBox h 𝒜 a p v) :=
        flowBox_add_smul_chartX h 𝒜 hp hp_src v s
      have hfwd := (banach_forward_bounds (fun u hu ↦ (hbox u hu).2.1)
        (fun u hu ↦ (hbox u hu).2.2) hw_cb (Metric.mem_closedBall_self P.rBox_pos.le)).2.2
      rw [sub_zero, flowBoxChart_zero h 𝒜 hp_src, flowBoxChart_apply, hφ_eq] at hfwd
      have hch_lt : dist (𝒜.chart a (φ s (flowBox h 𝒜 a p v))) (𝒜.chart a p) <
          (1 - P.ηBox) * P.rBox / max P.BCh 1 := by
        rw [dist_eq_norm]
        have h1 : (1 + P.ηBox) * ‖w‖ < (5 / 4) * (P.rBox / (2 * max P.BCh 1)) := by
          have : ‖w‖ < P.rBox / (2 * max P.BCh 1) := hw_lt
          nlinarith [P.ηBox_pos, P.ηBox_le, norm_nonneg w]
        have h2 : (5 / 4) * (P.rBox / (2 * max P.BCh 1)) ≤ (1 - P.ηBox) * P.rBox / max P.BCh 1 := by
          rw [show (5 / 4) * (P.rBox / (2 * max P.BCh 1)) = (5 / 8) * P.rBox / max P.BCh 1 by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [P.ηBox_le, P.rBox_pos]) hB1_pos.le
        exact hfwd.trans_lt (h1.trans_le h2)
      refine ⟨⟨by dsimp only; rw [← hφ_eq]; exact (hbox w hw_cb).1, hch_lt⟩, ?_, ?_⟩
      · rw [hpr.1]; exact hvn
      · rw [hpr.2.1, abs_neg]; exact hs_abs
    · rintro ⟨hzΩ, hdc_lt, htm_lt⟩
      have hpy := hfp.1 z hzΩ
      refine Set.mem_iUnion₂.mpr ⟨-timeToDisk h 𝒜 P.rBox a p z, abs_lt.mp (by rwa [abs_neg]),
        projToDisk h 𝒜 P.rBox a p z, ?_, ?_⟩
      · exact (mem_transDiskOpen_iff_flowBox h 𝒜 hp hp_src).mpr
          ⟨diskCoord h 𝒜 P.rBox a p z, hpy.1, hdc_lt, rfl⟩
      · have h1 := congrArg (φ (-timeToDisk h 𝒜 P.rBox a p z)) hpy.2.2.2
        rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h1
        exact h1.symm
  refine ⟨heq, ?_⟩
  rw [heq]
  have hΩo : IsOpen (flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p) :=
    isOpen_flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p
  have h1 : IsOpen (flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p ∩
      (fun z ↦ ‖diskCoord h 𝒜 P.rBox a p z‖) ⁻¹' Set.Iio ρ) :=
    hfp.2.1.norm.isOpen_inter_preimage hΩo isOpen_Iio
  have h2 : IsOpen (flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p ∩
      (fun z ↦ |timeToDisk h 𝒜 P.rBox a p z|) ⁻¹' Set.Iio ε) :=
    hfp.2.2.1.abs.isOpen_inter_preimage hΩo isOpen_Iio
  convert h1.inter h2 using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Flow tube over an open subset `U ∩ transDiskOpen a p ρ ∩ Λ` is relatively open in `Λ`. -/
public lemma isOpen_flowTube_in_Lambda
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {ρ ε : ℝ} (hρ : ρ ≤ P.rBox / (4 * max P.BCh 1))
    (hε : ε ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1))
    {U : Set M} (hUo : IsOpen U) :
    ∃ W : Set M, IsOpen W ∧
      (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' (U ∩ transDiskOpen h 𝒜 a p ρ ∩ Λ)) = W ∩ Λ := by
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_src : p ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a (𝒜.innerSet_sub_midSet a hp_in)
  have hfp := flowBoxDomain_props P hp ha
  have htube := isOpen_flowTube_transDiskOpen P hp ha hρ hε
  let W : Set M := (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ) ∩
    (projToDisk h 𝒜 P.rBox a p) ⁻¹' U
  have hWo : IsOpen W := by
    have hsub : (⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ) ⊆
        flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh a p := by
      rw [htube.1]; exact fun _ hz ↦ hz.1
    exact (hfp.2.2.2.mono hsub).isOpen_inter_preimage htube.2 hUo
  refine ⟨W, hWo, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs, y, ⟨⟨hyU, hyD⟩, hyΛ⟩, rfl⟩ := Set.mem_iUnion₂.mp hz
    have hmem : φ s y ∈ ⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' transDiskOpen h 𝒜 a p ρ :=
      Set.mem_iUnion₂.mpr ⟨s, hs, y, hyD, rfl⟩
    obtain ⟨v, hv0, hvn, rfl⟩ := (mem_transDiskOpen_iff_flowBox h 𝒜 hp hp_src).mp hyD
    have hB1_ge : 1 ≤ max P.BCh 1 := le_max_right _ _
    have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos hB1_ge
    have hv_rBox : ‖v‖ ≤ P.rBox / 4 := hvn.le.trans (hρ.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [P.rBox_pos]))
    have hs_rBox : |s| ≤ P.rBox / (4 * max P.BCh 1) := (abs_lt.mpr hs).le.trans (hε.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 := le_mul_of_one_le_right hB1_pos.le hB1_ge
      nlinarith [P.rBox_pos]))
    have hpr := (projToDisk_flow_flowBox P hp ha hv0 hv_rBox hs_rBox).2.2
    exact ⟨⟨hmem, by simpa only [Set.mem_preimage, hpr] using hyU⟩, h.mem_of_flow s hyΛ⟩
  · rintro ⟨⟨hmem, hprU⟩, hzΛ⟩
    rw [htube.1] at hmem
    obtain ⟨hzΩ, hdc_lt, htm_lt⟩ := hmem
    have hpy := hfp.1 z hzΩ
    refine Set.mem_iUnion₂.mpr ⟨-timeToDisk h 𝒜 P.rBox a p z, abs_lt.mp (by rwa [abs_neg]),
      projToDisk h 𝒜 P.rBox a p z, ⟨⟨hprU, ?_⟩, ?_⟩, ?_⟩
    · exact (mem_transDiskOpen_iff_flowBox h 𝒜 hp hp_src).mpr
        ⟨diskCoord h 𝒜 P.rBox a p z, hpy.1, hdc_lt, rfl⟩
    · rw [← hpy.2.2.2]; exact h.mem_of_flow _ hzΛ
    · have h1 := congrArg (φ (-timeToDisk h 𝒜 P.rBox a p z)) hpy.2.2.2
      rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h1
      exact h1.symm

end FlowBoxProjection

/-! ### 3. Windowed and All-Time Shadowing Uniqueness -/

section ShadowingUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Proof-independent chart index selector from `FlowAtlas.lebesgue`. -/
@[expose] public noncomputable def atlasChartOf (𝒜 : FlowAtlas gRiem Λ) (a0 : Fin 𝒜.L) (z : M) :
    Fin 𝒜.L :=
  @dite _ (∃ a : Fin 𝒜.L, Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet a) (Classical.propDecidable _)
    (fun hex ↦ Classical.choose hex) (fun _ ↦ a0)

omit [FiniteDimensional ℝ E] in
public lemma atlasChartOf_spec (𝒜 : FlowAtlas gRiem Λ) (a0 : Fin 𝒜.L) {z : M} (hz : z ∈ Λ) :
    Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet (atlasChartOf 𝒜 a0 z) := by
  have hex : ∃ a : Fin 𝒜.L, Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet a := 𝒜.lebesgue z hz
  simp only [atlasChartOf, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Windowed exponential separation along reparametrized close orbits: if two orbits in `Λ` stay
within `δSep` over `[-N, N]` with time-step discrepancy `≤ δT`, then `w₂` shifts into an
exponentially small neighborhood of `w₁` (`≤ C * P.θ ^ N`). -/
public theorem dist_flow_shift_le_of_shadow_window
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁) :
    let δSep : ℝ := min (min (𝒜.δAt / 4)
      (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
      (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))
    let δT : ℝ := P.rBox / (8 * max P.BCh 1)
    0 < δSep ∧ 0 < δT ∧
    ∀ {N : ℕ} {w₁ w₂ : M} {σ₁ σ₂ : ℤ → ℝ},
      w₁ ∈ Λ → w₂ ∈ Λ → σ₁ 0 = 0 → σ₂ 0 = 0 →
      (∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) → σ₁ (k + 1) - σ₁ k ∈ Set.Icc t₀ t₁) →
      (∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
        |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| ≤ δT) →
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist (φ (σ₂ k) w₂) (φ (σ₁ k) w₁) ≤ δSep) →
      ∃ s : ℝ, |s| ≤ (2 * P.BCh / 𝒜.cDist) * dist w₂ w₁ ∧
        |s| ≤ P.rBox / (16 * max P.BCh 1) ∧
        dist (φ s w₂) w₁ ≤ (2 * 𝒜.CNorm * P.ρH / P.cE) * P.θ ^ N := by
  intro δSep δT
  have hB1_ge : 1 ≤ max P.BCh 1 := le_max_right _ _
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos hB1_ge
  have hCE_pos : 0 < P.CE := P.cE_pos.trans_le P.cE_le_CE
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hδSep_pos : 0 < δSep :=
    lt_min (lt_min (div_pos 𝒜.δAt_pos (by norm_num))
      (div_pos (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity)))
      (div_pos (mul_pos 𝒜.cDist_pos P.ρH_pos) (by positivity))
  have hδT_pos : 0 < δT := div_pos P.rBox_pos (by positivity)
  refine ⟨hδSep_pos, hδT_pos, ?_⟩
  intro N w₁ w₂ σ₁ σ₂ hw₁ hw₂ hσ₁0 hσ₂0 hstep hdt hclose
  let x : ℤ → M := fun k ↦ φ (σ₁ k) w₁
  let y : ℤ → M := fun k ↦ φ (σ₂ k) w₂
  let a0 : Fin 𝒜.L := ⟨0, 𝒜.L_pos⟩
  let a : ℤ → Fin 𝒜.L := fun k ↦ atlasChartOf 𝒜 a0 (x k)
  let t : ℤ → ℝ := fun k ↦ σ₁ (k + 1) - σ₁ k
  have hxΛ : ∀ k : ℤ, x k ∈ Λ := fun k ↦ h.mem_of_flow (σ₁ k) hw₁
  have ha : ∀ k : ℤ, Metric.ball (x k) 𝒜.δAt ⊆ 𝒜.innerSet (a k) := fun k ↦
    atlasChartOf_spec 𝒜 a0 (hxΛ k)
  have hδSep_ball : δSep < min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1)) := by
    refine lt_min ?_ ?_
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith [𝒜.δAt_pos])
    · have h1 : δSep ≤ 𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have h2 : 4 * max P.BCh 1 < 32 * max P.BCh 1 * max P.BCh 1 := by
        have : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 := le_mul_of_one_le_right hB1_pos.le hB1_ge
        nlinarith [hB1_pos]
      exact h1.trans_lt (div_lt_div_of_pos_left (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity) h2)
  have hy_ball : ∀ k : ℤ, |k| ≤ (N : ℤ) →
      y k ∈ Metric.ball (x k) (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
    intro k hk
    rw [Metric.mem_ball]
    exact (hclose k hk).trans_lt hδSep_ball
  have hx_ball : ∀ k : ℤ,
      x k ∈ Metric.ball (x k) (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := fun k ↦
    Metric.mem_ball_self (lt_min (half_pos 𝒜.δAt_pos)
      (div_pos (mul_pos 𝒜.cDist_pos P.rBox_pos) (by positivity)))
  let u : ℤ → E := fun k ↦ diskCoord h 𝒜 P.rBox (a k) (x k) (y k)
  let s : ℤ → ℝ := fun k ↦ timeToDisk h 𝒜 P.rBox (a k) (x k) (y k)
  have hself : ∀ k : ℤ, diskCoord h 𝒜 P.rBox (a k) (x k) (x k) = 0 ∧
      timeToDisk h 𝒜 P.rBox (a k) (x k) (x k) = 0 := fun k ↦ by
    have hxk_in : x k ∈ 𝒜.innerSet (a k) := ha k (Metric.mem_ball_self 𝒜.δAt_pos)
    have hxk_src : x k ∈ (𝒜.chart (a k)).source :=
      𝒜.midSet_sub_source (a k) (𝒜.innerSet_sub_midSet (a k) hxk_in)
    have hp := projToDisk_flow_flowBox P (hxΛ k) (ha k) (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [P.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [flowBox_zero h 𝒜 hxk_src, h.1.zero_apply, neg_zero] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hus_bd : ∀ k : ℤ, |k| ≤ (N : ℤ) →
      ‖u k‖ ≤ (2 * P.BCh / 𝒜.cDist) * dist (y k) (x k) ∧
      |s k| ≤ (2 * P.BCh / 𝒜.cDist) * dist (y k) (x k) ∧
      ‖u k‖ ≤ P.rBox / (16 * max P.BCh 1) ∧
      |s k| ≤ P.rBox / (16 * max P.BCh 1) := by
    intro k hk
    have hlip := projToDisk_lipschitz_on_ball P (hxΛ k) (ha k) (hy_ball k hk) (hx_ball k)
    rw [(hself k).1, (hself k).2, sub_zero, sub_zero] at hlip
    have hscale : (2 * P.BCh / 𝒜.cDist) * dist (y k) (x k) ≤ P.rBox / (16 * max P.BCh 1) := by
      have h1 : dist (y k) (x k) ≤ 𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1) :=
        (hclose k hk).trans ((min_le_left _ _).trans (min_le_right _ _))
      calc (2 * P.BCh / 𝒜.cDist) * dist (y k) (x k)
          ≤ (2 * max P.BCh 1 / 𝒜.cDist) *
              (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith [le_max_left P.BCh 1])
              𝒜.cDist_pos.le) h1 dist_nonneg (by positivity [𝒜.cDist_pos])
        _ = P.rBox / (16 * max P.BCh 1) := by field_simp [𝒜.cDist_pos.ne', hB1_pos.ne']; ring
    exact ⟨hlip.1, hlip.2.1, hlip.1.trans hscale, hlip.2.1.trans hscale⟩
  have hu_mem : ∀ k : ℤ, |k| ≤ (N : ℤ) →
      chartTimeForm h 𝒜 (a k) (x k) (u k) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a k) (x k) (u k) ≤ P.ρH := by
    intro k hk
    have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (ha k) (hy_ball k hk)
    have hfp := (flowBoxDomain_props P (hxΛ k) (ha k)).1 (y k) hΩ
    refine ⟨hfp.1, ?_⟩
    have hxk_O : x k ∈ 𝒜.outerSet (a k) :=
      𝒜.midSet_sub_outerSet (a k)
        (𝒜.innerSet_sub_midSet (a k) (ha k (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hCE := (P.norm_bounds (a k) (x k) (hxΛ k) hxk_O).2.1 (u k)
    have h1 : dist (y k) (x k) ≤ 𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1) :=
      (hclose k hk).trans (min_le_right _ _)
    calc chartAdapH h 𝒜 P.μ P.T (a k) (x k) (u k) ≤ P.CE * ‖u k‖ := hCE
      _ ≤ P.CE * ((2 * P.BCh / 𝒜.cDist) * dist (y k) (x k)) :=
          mul_le_mul_of_nonneg_left (hus_bd k hk).1 hCE_pos.le
      _ ≤ P.CE * ((2 * max P.BCh 1 / 𝒜.cDist) * (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (div_le_div_of_nonneg_right (by linarith [le_max_left P.BCh 1])
              𝒜.cDist_pos.le) h1 dist_nonneg (by positivity [𝒜.cDist_pos])) hCE_pos.le
      _ = P.ρH / 2 := by field_simp [𝒜.cDist_pos.ne', hCE_pos.ne', hB1_pos.ne']; ring
      _ ≤ P.ρH := by linarith [P.ρH_pos]
  have hu_step : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (u k) = u (k + 1) := by
    intro k hklo hkhi
    have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨hklo, hkhi.le⟩
    have hk1 : |k + 1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hΩk := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (ha k) (hy_ball k hk)
    have hΩk1 := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (ha (k + 1)) (hy_ball (k + 1) hk1)
    have hφk := (flowBoxDomain_props P (hxΛ k) (ha k)).1 (y k) hΩk
    have hφk1 := (flowBoxDomain_props P (hxΛ (k + 1)) (ha (k + 1))).1 (y (k + 1)) hΩk1
    let τ : ℝ := ((σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)) + s (k + 1) - s k
    have hτ_le : |-τ| ≤ P.rBox / (4 * max P.BCh 1) := by
      rw [abs_neg]
      have h1 := hdt k hklo hkhi
      have h2 := (hus_bd (k + 1) hk1).2.2.2
      have h3 := (hus_bd k hk).2.2.2
      have htri : |τ| ≤ |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| + |s (k + 1)| + |s k| := by
        calc |τ| = |(((σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)) + s (k + 1)) - s k| := rfl
          _ ≤ |((σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)) + s (k + 1)| + |s k| := abs_sub _ _
          _ ≤ |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| + |s (k + 1)| + |s k| := by
              linarith [abs_add_le ((σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)) (s (k + 1))]
      have hsum : δT + P.rBox / (16 * max P.BCh 1) + P.rBox / (16 * max P.BCh 1) =
          P.rBox / (4 * max P.BCh 1) := by dsimp only [δT]; ring
      linarith
    have hu1_rBox : ‖u (k + 1)‖ ≤ P.rBox / 4 := (hus_bd (k + 1) hk1).2.2.1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [P.rBox_pos, hB1_ge])
    have horb : φ (t k) (flowBox h 𝒜 (a k) (x k) (u k)) =
        φ (-τ) (flowBox h 𝒜 (a (k + 1)) (x (k + 1)) (u (k + 1))) := by
      have heq1 : flowBox h 𝒜 (a k) (x k) (u k) = φ (s k + σ₂ k) w₂ := by
        rw [← projToDisk_eq, ← hφk.2.2.2, h.1.add_apply]
      have heq2 : flowBox h 𝒜 (a (k + 1)) (x (k + 1)) (u (k + 1)) =
          φ (s (k + 1) + σ₂ (k + 1)) w₂ := by
        rw [← projToDisk_eq, ← hφk1.2.2.2, h.1.add_apply]
      rw [heq1, heq2, ← h.1.add_apply, ← h.1.add_apply,
        show t k + (s k + σ₂ k) = -τ + (s (k + 1) + σ₂ (k + 1)) by dsimp only [t, τ]; ring]
    rw [transStep_eq, ← diskCoord_eq, horb]
    exact (projToDisk_flow_flowBox P (hxΛ (k + 1)) (ha (k + 1))
      (hu_mem (k + 1) hk1).1 hu1_rBox hτ_le).1
  have hjump0 : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) → dist (φ (t k) (x k)) (x (k + 1)) ≤ P.δSh := by
    intro k _ _
    have h1 : φ (t k) (x k) = x (k + 1) := by
      dsimp only [t, x]; rw [← h.1.add_apply, sub_add_cancel]
    rw [h1, dist_self]
    exact P.δSh_pos.le
  have h0_step : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) 0 = 0 := by
    intro k _ _
    have hxk_src : x k ∈ (𝒜.chart (a k)).source :=
      𝒜.midSet_sub_source (a k)
        (𝒜.innerSet_sub_midSet (a k) (ha k (Metric.mem_ball_self 𝒜.δAt_pos)))
    have h1 : φ (t k) (x k) = x (k + 1) := by
      dsimp only [t, x]; rw [← h.1.add_apply, sub_add_cancel]
    rw [transStep_eq, flowBox_zero h 𝒜 hxk_src, h1, ← diskCoord_eq, (hself (k + 1)).1]
  have hsep := P.two_sided_exp_sep (N := N) (x := x) (a := a) (t := t) (v := u) (w := fun _ ↦ 0)
    (fun k _ ↦ hxΛ k) (fun k _ ↦ ha k) hstep hjump0 hu_mem
    (fun k _ ↦ ⟨map_zero _, by simp [P.ρH_pos.le]⟩) hu_step h0_step
  rw [sub_zero] at hsep
  have h0_abs : |(0 : ℤ)| ≤ (N : ℤ) := by simp
  have hx0_eq : x 0 = w₁ := by simp only [x, hσ₁0, h.1.zero_apply]
  have hy0_eq : y 0 = w₂ := by simp only [y, hσ₂0, h.1.zero_apply]
  have hu0_norm : ‖u 0‖ ≤ (2 * P.ρH / P.cE) * P.θ ^ N := by
    have hO0 : x 0 ∈ 𝒜.outerSet (a 0) :=
      𝒜.midSet_sub_outerSet (a 0)
        (𝒜.innerSet_sub_midSet (a 0) (ha 0 (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hlo := (P.norm_bounds (a 0) (x 0) (hxΛ 0) hO0).1 (u 0) (hu_mem 0 h0_abs).1
    have h1 : P.cE * ‖u 0‖ ≤ P.θ ^ N * (2 * P.ρH) := hlo.trans hsep
    rw [show (2 * P.ρH / P.cE) * P.θ ^ N = (P.θ ^ N * (2 * P.ρH)) / P.cE by ring]
    exact (le_div_iff₀' P.cE_pos).mpr h1
  have hΩ0 := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (ha 0) (hy_ball 0 h0_abs)
  have hfp0 := (flowBoxDomain_props P (hxΛ 0) (ha 0)).1 (y 0) hΩ0
  have hx0_in : x 0 ∈ 𝒜.innerSet (a 0) := ha 0 (Metric.mem_ball_self 𝒜.δAt_pos)
  have hx0_mid : x 0 ∈ 𝒜.midSet (a 0) := 𝒜.innerSet_sub_midSet (a 0) hx0_in
  have hx0_src : x 0 ∈ (𝒜.chart (a 0)).source := 𝒜.midSet_sub_source (a 0) hx0_mid
  have hdist_u0 : dist (φ (s 0) w₂) w₁ ≤ 𝒜.CNorm * ‖u 0‖ := by
    rw [← hx0_eq, ← hy0_eq]
    have hφ0 : φ (s 0) (y 0) = projToDisk h 𝒜 P.rBox (a 0) (x 0) (y 0) := hfp0.2.2.2
    rw [hφ0]
    have hb := (𝒜.dist_bounds_pts hfp0.2.2.1 hx0_mid).2
    have hch : 𝒜.chart (a 0) (projToDisk h 𝒜 P.rBox (a 0) (x 0) (y 0)) =
        𝒜.chart (a 0) (x 0) + u 0 := by
      rw [projToDisk_eq, flowBox_of_timeForm_zero h 𝒜 (hxΛ 0) hx0_src hfp0.1]
      exact (𝒜.chart (a 0)).right_inv (𝒜.closedBall_two_sub_target (a 0)
        (𝒜.add_mem_mid_of_inner hx0_in (hfp0.2.1.le.trans P.rBox_le_rCh)))
    rwa [hch, add_sub_cancel_left] at hb
  refine ⟨s 0, ?_, (hus_bd 0 h0_abs).2.2.2, ?_⟩
  · simpa only [hx0_eq, hy0_eq] using (hus_bd 0 h0_abs).2.1
  · calc dist (φ (s 0) w₂) w₁ ≤ 𝒜.CNorm * ‖u 0‖ := hdist_u0
      _ ≤ 𝒜.CNorm * ((2 * P.ρH / P.cE) * P.θ ^ N) :=
          mul_le_mul_of_nonneg_left hu0_norm hCNorm_pos.le
      _ = (2 * 𝒜.CNorm * P.ρH / P.cE) * P.θ ^ N := by ring

/-- Windowed exponential separation on a common transverse disk `transDisk a p (P.rBox / 4)`. -/
public theorem dist_on_transDisk_le_of_shadow_window
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {N : ℕ} {w₁ w₂ : M} {σ₁ σ₂ : ℤ → ℝ}
    (hw₁ : w₁ ∈ Λ) (hw₂ : w₂ ∈ Λ)
    (hw₁D : w₁ ∈ transDisk h 𝒜 a p (P.rBox / 4)) (hw₂D : w₂ ∈ transDisk h 𝒜 a p (P.rBox / 4))
    (hσ₁0 : σ₁ 0 = 0) (hσ₂0 : σ₂ 0 = 0)
    (hstep : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) → σ₁ (k + 1) - σ₁ k ∈ Set.Icc t₀ t₁)
    (hdt : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| ≤ P.rBox / (8 * max P.BCh 1))
    (hclose : ∀ k : ℤ, |k| ≤ (N : ℤ) → dist (φ (σ₂ k) w₂) (φ (σ₁ k) w₁) ≤
      min (min (𝒜.δAt / 4) (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
        (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))) :
    dist w₂ w₁ ≤ (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) * P.θ ^ N := by
  obtain ⟨_, _, hwin⟩ := dist_flow_shift_le_of_shadow_window P
  obtain ⟨s, _, hs_rBox, hdist⟩ := hwin hw₁ hw₂ hσ₁0 hσ₂0 hstep hdt hclose
  have hB1_pos : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs_le : |s| ≤ P.rBox / (4 * max P.BCh 1) := hs_rBox.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [P.rBox_pos, hB1_pos])
  have hsep := (dist_on_transDisk_le_of_flow_shift P hp ha hw₁D hw₂D hs_le).2
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  calc dist w₂ w₁ ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * dist (φ s w₂) w₁ := hsep
    _ ≤ (2 * 𝒜.CNorm * P.BCh / 𝒜.cDist) * ((2 * 𝒜.CNorm * P.ρH / P.cE) * P.θ ^ N) :=
        mul_le_mul_of_nonneg_left hdist (by positivity [P.BCh_pos, 𝒜.cDist_pos])
    _ = (4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)) * P.θ ^ N := by ring

/-- **All-Time Shadowing Uniqueness on a Transverse Disk**: if two points on the same transverse
disk `transDisk a p (P.rBox / 4)` have reparametrized bi-infinite orbits staying within the
separation threshold for all `k ∈ ℤ`, then the two points coincide. -/
public theorem eq_on_disk_of_shadow_all_time
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {a : Fin 𝒜.L} {p : M} (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {w₁ w₂ : M} {σ₁ σ₂ : ℤ → ℝ}
    (hw₁ : w₁ ∈ Λ) (hw₂ : w₂ ∈ Λ)
    (hw₁D : w₁ ∈ transDisk h 𝒜 a p (P.rBox / 4)) (hw₂D : w₂ ∈ transDisk h 𝒜 a p (P.rBox / 4))
    (hσ₁0 : σ₁ 0 = 0) (hσ₂0 : σ₂ 0 = 0)
    (hstep : ∀ k : ℤ, σ₁ (k + 1) - σ₁ k ∈ Set.Icc t₀ t₁)
    (hdt : ∀ k : ℤ, |(σ₂ (k + 1) - σ₂ k) - (σ₁ (k + 1) - σ₁ k)| ≤ P.rBox / (8 * max P.BCh 1))
    (hclose : ∀ k : ℤ, dist (φ (σ₂ k) w₂) (φ (σ₁ k) w₁) ≤
      min (min (𝒜.δAt / 4) (𝒜.cDist * P.rBox / (32 * max P.BCh 1 * max P.BCh 1)))
        (𝒜.cDist * P.ρH / (4 * P.CE * max P.BCh 1))) :
    w₁ = w₂ := by
  let K : ℝ := 4 * 𝒜.CNorm * 𝒜.CNorm * P.BCh * P.ρH / (𝒜.cDist * P.cE)
  have hbd : ∀ N : ℕ, dist w₂ w₁ ≤ K * P.θ ^ N := fun N ↦
    dist_on_transDisk_le_of_shadow_window P hp ha hw₁ hw₂ hw₁D hw₂D hσ₁0 hσ₂0
      (fun k _ _ ↦ hstep k) (fun k _ _ ↦ hdt k) (fun k _ ↦ hclose k)
  have htend : Tendsto (fun N : ℕ ↦ K * P.θ ^ N) atTop (𝓝 (K * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one P.θ_pos.le P.θ_lt_one)
  rw [mul_zero] at htend
  have hle0 : dist w₂ w₁ ≤ 0 := ge_of_tendsto' htend hbd
  exact (dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)).symm

end ShadowingUniqueness

end Dynamics

