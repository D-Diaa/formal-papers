/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CollarComparison

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize

/-!
# Boundary Collar Barrier Comparison and Continuity Theorem

Proves the boundary collar upper barrier `uSeq m ≤ vBar + A * (-Ψ)` on a neighborhood of
`frontier Ω` via Gårding superadditivity and Piola integration by parts on smooth test functions
`(max (V_j + A • Ψ_δ - 2σ - U_i) 0)^2`, and deduces
`ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω uSeq)`
(`trudingerWang_boundaryCollarContinuity`).

## Main declarations

* `TauCeti.PDE.tendstoUniformlyOn_collar_of_c2_approx`
* `TauCeti.PDE.collar_sol_le_vBar_add_barrier`
* `TauCeti.PDE.trudingerWang_boundaryCollarContinuity_aux`
* `TauCeti.PDE.trudingerWang_boundaryCollarContinuity_proof`
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

section CollarBarrierComparison

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Extension of $C^2$ Collar Uniform Convergence and Truncation Integrability -/

/-- Extending uniform convergence of a `C²` approximation sequence from
`{x ∈ closure Ω | -c_col ≤ Ψ x}` to `{x ∈ closure Ω | -c₁ ≤ Ψ x}` using continuity and
finiteness on `V_bar ∩ Ω`. -/
theorem tendstoUniformlyOn_collar_of_c2_approx
    {Ω V_bar : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hV_open : IsOpen V_bar) {Ψ : E → ℝ} (hΨ_cont : Continuous Ψ)
    (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    {c₁ : ℝ} (hcol_sub : {x ∈ closure Ω | -c₁ ≤ Ψ x} ⊆ V_bar)
    {u : E → EReal}
    (hu_fin : ∀ x ∈ V_bar ∩ Ω, u x ≠ ⊥ ∧ u x ≠ ⊤)
    (hu_cont : ContinuousOn (fun x ↦ (u x).toReal) (V_bar ∩ Ω))
    {c_col : ℝ} (hc_col : 0 < c_col)
    {φSeq : ℕ → E → ℝ} {δSeq : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δSeq j) (hδ_tendsto : Tendsto δSeq atTop (𝓝 0))
    (hφ_moll : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∀ᶠ j in atTop, ∀ x ∈ K,
        φSeq j x = pvMoll (n := n) (δSeq j)
          (Ω.indicator (fun y ↦ (max (u y) (-((j : ℝ) + 1) : EReal)).toReal)) x -
          1 / ((j : ℝ) + 1))
    (hφ_unif_col : TendstoUniformlyOn φSeq (fun x ↦ (u x).toReal) atTop
      {x ∈ closure Ω | -c_col ≤ Ψ x}) :
    TendstoUniformlyOn φSeq (fun x ↦ (u x).toReal) atTop
      {x ∈ closure Ω | -c₁ ≤ Ψ x} := by
  by_cases hc : c₁ ≤ c_col
  · refine hφ_unif_col.mono fun x hx ↦ ⟨hx.1, ?_⟩
    linarith [hx.2]
  push Not at hc
  let K₁ : Set E := {x ∈ closure Ω | -c_col ≤ Ψ x}
  let K₂ : Set E := {x ∈ closure Ω | -c₁ ≤ Ψ x ∧ Ψ x ≤ -c_col}
  have hcover : {x ∈ closure Ω | -c₁ ≤ Ψ x} ⊆ K₁ ∪ K₂ := fun x hx ↦ by
    by_cases h : -c_col ≤ Ψ x
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, hx.2, le_of_not_ge h⟩
  suffices hK₂_unif : TendstoUniformlyOn φSeq (fun x ↦ (u x).toReal) atTop K₂ by
    rw [Metric.tendstoUniformlyOn_iff] at hφ_unif_col hK₂_unif ⊢
    intro ε hε
    filter_upwards [hφ_unif_col ε hε, hK₂_unif ε hε] with j hj₁ hj₂ x hx
    rcases hcover hx with hx₁ | hx₂
    · exact hj₁ x hx₁
    · exact hj₂ x hx₂
  rcases K₂.eq_empty_or_nonempty with hK₂_emp | hK₂_ne
  · rw [hK₂_emp]
    exact tendstoUniformlyOn_empty
  have hK₂_closed : IsClosed K₂ :=
    isClosed_closure.inter ((isClosed_Ici.preimage hΨ_cont).inter (isClosed_Iic.preimage hΨ_cont))
  have hK₂_comp : IsCompact K₂ :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset hK₂_closed (fun _ hx ↦ hx.1)
  have hK₂_sub_Ω : K₂ ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx.1, hxΩ⟩
    linarith [hΨ_zero x hfr, hx.2.2]
  have hK₂_sub_VO : K₂ ⊆ V_bar ∩ Ω :=
    fun x hx ↦ ⟨hcol_sub ⟨hx.1, hx.2.1⟩, hK₂_sub_Ω hx⟩
  have hr₀_ex :
      ∃ r₀ : ℝ, 0 < r₀ ∧ {x : E | Metric.infDist x K₂ ≤ r₀} ⊆ V_bar ∩ Ω := by
    let U := V_bar ∩ Ω
    have hU_open : IsOpen U := hV_open.inter hΩ_open
    by_cases hUc : Uᶜ = ∅
    · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
      by_contra hxU
      have : x ∈ Uᶜ := hxU
      rw [hUc] at this
      exact this
    · have hUc_ne : (Uᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
      obtain ⟨x_m, hx_m, hmin⟩ :=
        hK₂_comp.exists_isMinOn hK₂_ne (Metric.continuous_infDist_pt (Uᶜ)).continuousOn
      have hr_pos : 0 < Metric.infDist x_m (Uᶜ) := by
        by_contra h0
        have hle0 : Metric.infDist x_m (Uᶜ) = 0 :=
          le_antisymm (not_lt.mp h0) Metric.infDist_nonneg
        have hmem : x_m ∈ closure (Uᶜ) := (Metric.mem_closure_iff_infDist_zero hUc_ne).mpr hle0
        rw [hU_open.isClosed_compl.closure_eq] at hmem
        exact hmem (hK₂_sub_VO hx_m)
      refine ⟨Metric.infDist x_m (Uᶜ) / 2, half_pos hr_pos, fun x hx ↦ ?_⟩
      by_contra hxU
      have hlt : Metric.infDist x K₂ < Metric.infDist x_m (Uᶜ) :=
        lt_of_le_of_lt hx (half_lt_self hr_pos)
      obtain ⟨y, hyK, hyx⟩ := (Metric.infDist_lt_iff hK₂_ne).mp hlt
      have hle : Metric.infDist x_m (Uᶜ) ≤ dist y x :=
        (hmin hyK).trans (Metric.infDist_le_dist_of_mem hxU)
      linarith [dist_comm x y ▸ hyx]
  obtain ⟨r₀, hr₀_pos, hK_nbhd_sub⟩ := hr₀_ex
  let K_nbhd : Set E := {x : E | Metric.infDist x K₂ ≤ r₀}
  have hK_nbhd_comp : IsCompact K_nbhd := by
    obtain ⟨R_K, hRK⟩ := hK₂_comp.isBounded.subset_closedBall (0 : E)
    have hsub_ball : K_nbhd ⊆ Metric.closedBall (0 : E) (R_K + r₀ + 1) := fun x hx ↦ by
      have hlt : Metric.infDist x K₂ < r₀ + 1 := lt_of_le_of_lt hx (lt_add_one r₀)
      obtain ⟨y, hyK, hyx⟩ := (Metric.infDist_lt_iff hK₂_ne).mp hlt
      have hy0 : dist y 0 ≤ R_K := Metric.mem_closedBall.mp (hRK hyK)
      exact Metric.mem_closedBall.mpr ((dist_triangle x y 0).trans (by linarith))
    exact (isCompact_closedBall (0 : E) (R_K + r₀ + 1)).of_isClosed_subset
      (isClosed_le (Metric.continuous_infDist_pt K₂) continuous_const) hsub_ball
  obtain ⟨M_bd, hM_bd⟩ :=
    hK_nbhd_comp.exists_bound_of_continuousOn (hu_cont.mono hK_nbhd_sub)
  set M : ℝ := max M_bd 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hu_uc : UniformContinuousOn (fun x ↦ (u x).toReal) K_nbhd :=
    hK_nbhd_comp.uniformContinuousOn_of_continuous (hu_cont.mono hK_nbhd_sub)
  have h_moll_ev := hφ_moll K₂ hK₂_comp hK₂_sub_Ω
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
  have hδ_lt_r : ∀ᶠ j in atTop, δSeq j < min r₀ δ_uc :=
    hδ_tendsto.eventually (Iio_mem_nhds (lt_min hr₀_pos hδ_uc_pos))
  have hj_large :
      ∀ᶠ j : ℕ in atTop, M + 1 ≤ (j : ℝ) ∧ 1 / ((j : ℝ) + 1) < ε / 2 := by
    have h1 : ∀ᶠ j : ℕ in atTop, M + 1 ≤ (j : ℝ) :=
      Filter.eventually_atTop.mpr ⟨Nat.ceil (max (M + 1) 0), fun j hj ↦
        (le_max_left _ _).trans (Nat.le_ceil _ |>.trans (Nat.cast_le.mpr hj))⟩
    have h2 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε / 2 :=
      Filter.eventually_atTop.mpr ⟨Nat.ceil (2 / ε) + 1, fun j hj ↦ by
        have hc' : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
        have hj' : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
        have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hε_pos : 0 < ε / 2 := half_pos hε
        calc (1 : ℝ) < 1 + ε / 2 := by linarith
          _ = (ε / 2) * (2 / ε + 1) := by field_simp
          _ ≤ (ε / 2) * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le⟩
    exact h1.and h2
  filter_upwards [h_moll_ev, hδ_lt_r, hj_large] with j hjm hδ_lt ⟨hMj, hinv_j⟩ x hx
  rw [hjm x hx]
  have hδj_pos : 0 < δSeq j := hδ_pos j
  have hδj_lt_r₀ : δSeq j < r₀ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδj_lt_uc : δSeq j < δ_uc := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  let trunc_j : E → ℝ := Ω.indicator (fun y ↦ (max (u y) (-((j : ℝ) + 1) : EReal)).toReal)
  let g_x : E → ℝ := fun y ↦
    if ‖y‖ < δSeq j then radMollifier (n := n) (δSeq j) y * (u (x - y)).toReal else 0
  have hcongr_g :
      ∀ y : E, radMollifier (n := n) (δSeq j) y * trunc_j (x - y) = g_x y := fun y ↦ by
    dsimp only [g_x]
    split_ifs with hy
    · have hxy_nbhd : x - y ∈ K_nbhd := by
        change Metric.infDist (x - y) K₂ ≤ r₀
        refine (Metric.infDist_le_dist_of_mem hx).trans ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hy.le.trans hδj_lt_r₀.le
      have hxy_VO : x - y ∈ V_bar ∩ Ω := hK_nbhd_sub hxy_nbhd
      have hxy_fin := hu_fin (x - y) hxy_VO
      have hxy_bd : |(u (x - y)).toReal| ≤ M :=
        (Real.norm_eq_abs _ ▸ hM_bd (x - y) hxy_nbhd).trans (le_max_left M_bd 0)
      have hlo : -((j : ℝ) + 1 : EReal) ≤ u (x - y) := by
        rw [← EReal.coe_toReal hxy_fin.2 hxy_fin.1]
        have : -((j : ℝ) + 1) ≤ (u (x - y)).toReal := by linarith [(abs_le.mp hxy_bd).1]
        exact_mod_cast this
      rw [show trunc_j (x - y) = (max (u (x - y)) (-((j : ℝ) + 1) : EReal)).toReal from
        indicator_of_mem hxy_VO.2 _, max_eq_left hlo]
    · rw [radMollifier_eq_zero_of_le_norm hδj_pos (not_lt.mp hy), zero_mul]
  have hrm_int : Integrable (radMollifier (n := n) (δSeq j)) volume :=
    (contDiff_radMollifier (δSeq j)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδj_pos)
  have hg_int : Integrable g_x volume := by
    have hm_g : AEStronglyMeasurable g_x volume := by
      have hc_ball : ContinuousOn
          (fun y : E ↦ radMollifier (n := n) (δSeq j) y * (u (x - y)).toReal)
          (Metric.ball (0 : E) (δSeq j)) := by
        refine (contDiff_radMollifier (δSeq j)).continuous.continuousOn.mul ?_
        refine hu_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_
        refine hK_nbhd_sub ?_
        change Metric.infDist (x - y) K₂ ≤ r₀
        refine (Metric.infDist_le_dist_of_mem hx).trans ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_ball_zero_iff.mp hy).le.trans hδj_lt_r₀.le
      have hind_eq : g_x = (Metric.ball (0 : E) (δSeq j)).indicator
          (fun y : E ↦ radMollifier (n := n) (δSeq j) y * (u (x - y)).toReal) := by
        ext y
        by_cases hy : ‖y‖ < δSeq j <;> simp [g_x, hy, dist_zero_right]
      rw [hind_eq]
      exact (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).mpr
        (hc_ball.aestronglyMeasurable isOpen_ball.measurableSet)
    refine (hrm_int.mul_const M).mono hm_g (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g_x]
    split_ifs with hy
    · have hxy_nbhd : x - y ∈ K_nbhd := by
        change Metric.infDist (x - y) K₂ ≤ r₀
        refine (Metric.infDist_le_dist_of_mem hx).trans ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hy.le.trans hδj_lt_r₀.le
      have hxy_bd : |(u (x - y)).toReal| ≤ M :=
        (Real.norm_eq_abs _ ▸ hM_bd (x - y) hxy_nbhd).trans (le_max_left M_bd 0)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (radMollifier_nonneg hδj_pos y), abs_of_nonneg (mul_nonneg
          (radMollifier_nonneg hδj_pos y) hM_nn)]
      exact mul_le_mul_of_nonneg_left hxy_bd (radMollifier_nonneg hδj_pos y)
    · rw [norm_zero, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (radMollifier_nonneg hδj_pos y) hM_nn)]
      exact mul_nonneg (radMollifier_nonneg hδj_pos y) hM_nn
  have hmoll_int : Integrable (fun y : E ↦ radMollifier (n := n) (δSeq j) y * trunc_j (x - y))
      volume := hg_int.congr (Eventually.of_forall fun y ↦ (hcongr_g y).symm)
  have hmoll_diff :
      |pvMoll (n := n) (δSeq j) trunc_j x - (u x).toReal| ≤ ε / 2 := by
    rw [mollify_apply]
    have hconst : (u x).toReal =
        ∫ y : E, radMollifier (n := n) (δSeq j) y * (u x).toReal := by
      rw [integral_mul_const, integral_radMollifier hδj_pos, one_mul]
    conv_lhs => arg 1; rhs; rw [hconst]
    rw [← integral_sub hmoll_int (hrm_int.mul_const (u x).toReal)]
    have hpt_le : ∀ y : E,
        ‖radMollifier (n := n) (δSeq j) y * trunc_j (x - y) -
          radMollifier (n := n) (δSeq j) y * (u x).toReal‖ ≤
          radMollifier (n := n) (δSeq j) y * (ε / 2) := fun y ↦ by
      rw [hcongr_g y]
      dsimp only [g_x]
      split_ifs with hy
      · rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (radMollifier_nonneg hδj_pos y)]
        have hx_nbhd : x ∈ K_nbhd := by
          change Metric.infDist x K₂ ≤ r₀
          rw [Metric.infDist_zero_of_mem hx]; exact hr₀_pos.le
        have hxy_nbhd : x - y ∈ K_nbhd := by
          change Metric.infDist (x - y) K₂ ≤ r₀
          refine (Metric.infDist_le_dist_of_mem hx).trans ?_
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.le.trans hδj_lt_r₀.le
        have hdist : dist (x - y) x < δ_uc := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.trans hδj_lt_uc
        have hu_d : |(u (x - y)).toReal - (u x).toReal| < ε / 2 := by
          simpa [Real.dist_eq] using hδ_uc (x - y) hxy_nbhd x hx_nbhd hdist
        exact mul_le_mul_of_nonneg_left hu_d.le (radMollifier_nonneg hδj_pos y)
      · rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_mul,
          radMollifier_eq_zero_of_le_norm hδj_pos (not_lt.mp hy), abs_zero, zero_mul, zero_mul]
    have h_int_sub : Integrable (fun y : E ↦
        radMollifier (n := n) (δSeq j) y * trunc_j (x - y) -
          radMollifier (n := n) (δSeq j) y * (u x).toReal) volume :=
      hmoll_int.sub (hrm_int.mul_const (u x).toReal)
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono h_int_sub.norm (hrm_int.mul_const (ε / 2)) hpt_le)
    rw [integral_mul_const, integral_radMollifier hδj_pos, one_mul, Real.norm_eq_abs] at hle
    exact hle
  rw [dist_comm, Real.dist_eq]
  have hpos_j : 0 < 1 / ((j : ℝ) + 1) := by positivity
  calc |pvMoll (n := n) (δSeq j) trunc_j x - 1 / ((j : ℝ) + 1) - (u x).toReal|
      = |(pvMoll (n := n) (δSeq j) trunc_j x - (u x).toReal) +
          (-(1 / ((j : ℝ) + 1)))| := by ring_nf
    _ ≤ |pvMoll (n := n) (δSeq j) trunc_j x - (u x).toReal| +
          |-(1 / ((j : ℝ) + 1))| := abs_add_le _ _
    _ = |pvMoll (n := n) (δSeq j) trunc_j x - (u x).toReal| + 1 / ((j : ℝ) + 1) := by
          rw [abs_neg, abs_of_pos hpos_j]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hmoll_diff hinv_j
    _ = ε := add_halves ε

private lemma locallyIntegrable_trunc {k : ℕ} (hkN : k ≤ n + 1) {Ω : Set E}
    (hΩ_open : IsOpen Ω) {u : E → EReal} (hu_sub : IsKSubharmonicOn k Ω u)
    (hu_nonpos : ∀ x ∈ Ω, u x ≤ 0) (j : ℕ) :
    LocallyIntegrable
      (Ω.indicator (fun y ↦ (max (u y) (-((j : ℝ) + 1) : EReal)).toReal)) volume := by
  let f : E → ℝ := fun y ↦ (max (u y) (-((j : ℝ) + 1) : EReal)).toReal
  have hneg : (-((j : ℝ) + 1) : EReal) = (((-((j : ℝ) + 1) : ℝ)) : EReal) := by
    rw [EReal.coe_neg, EReal.coe_add, EReal.coe_one]
  have hf_eq : ∀ x ∈ Ω, max (u x) (-((j : ℝ) + 1) : EReal) = (f x : EReal) := fun x hx ↦ by
    have hnb : max (u x) (-((j : ℝ) + 1) : EReal) ≠ ⊥ := by
      rw [hneg]; exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_right _ _))
    have hnt : max (u x) (-((j : ℝ) + 1) : EReal) ≠ ⊤ := by
      rw [hneg]
      exact ne_of_lt (max_lt ((hu_nonpos x hx).trans_lt (EReal.coe_lt_top 0))
        (EReal.coe_lt_top _))
    exact (EReal.coe_toReal hnt hnb).symm
  have hf_bdd : ∀ x ∈ Ω, |f x| ≤ (j : ℝ) + 1 := fun x hx ↦ by
    have h1 : (((-((j : ℝ) + 1) : ℝ)) : EReal) ≤ (f x : EReal) := by
      rw [← hf_eq x hx, ← hneg]; exact le_max_right _ _
    have h2 : (f x : EReal) ≤ (0 : EReal) := by
      rw [← hf_eq x hx, hneg]
      exact max_le (hu_nonpos x hx)
        (EReal.coe_le_coe_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    rw [abs_le]
    exact ⟨EReal.coe_le_coe_iff.mp h1, (EReal.coe_le_coe_iff.mp h2).trans (by positivity)⟩
  have hf_usc : UpperSemicontinuousOn f Ω := by
    have hsub := isKSubharmonicOn_max_const hkN hu_sub (-((j : ℝ) + 1))
    intro x hx c hc
    have h1 := hsub.upperSemicontinuousOn x hx (c : EReal) (by
      dsimp only; rw [← hneg, hf_eq x hx, EReal.coe_lt_coe_iff]; exact hc)
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyΩ
    rwa [← hneg, hf_eq y hyΩ, EReal.coe_lt_coe_iff] at hy
  exact locallyIntegrable_indicator_of_upperSemicontinuousOn_bdd hΩ_open hf_usc hf_bdd

private lemma continuous_kHessianOp_of_contDiff {k : ℕ} {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (kHessianOp k w) :=
  ((cont_pvElemSymm k).comp (continuousOn_univ.mp
    (continuousOn_hessianMatrix_of_contDiffOn isOpen_univ hw.contDiffOn))).congr
    fun _ ↦ (kHessianOp_def k w _).symm

private lemma setIntegral_measure_of_classical_eq {k : ℕ} (hk1 : 1 ≤ k)
    {Ω U_mid K_mid : Set E} (hΩ_open : IsOpen Ω) (hU_open : IsOpen U_mid)
    (hU_sub : U_mid ⊆ Ω) (_hK_comp : IsCompact K_mid) (hK_sub : K_mid ⊆ U_mid)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {w : E → ℝ} (hw_phi : (fun x ↦ (w x : EReal)) ∈ PhiKSubharmonic k Ω)
    (hw_c2 : ContDiff ℝ 2 w) (hw_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian w x))
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ K_mid) :
    ∫ x in Ω, φ x ∂(μOp (fun y ↦ (w y : EReal))) =
      ∫ x in U_mid, φ x * kHessianOp k w x ∂volume := by
  have hclass := hTW.classical_consistent hw_phi hw_c2.contDiffOn (fun _ _ ↦ rfl)
  have hF_cont : Continuous (kHessianOp k w) := continuous_kHessianOp_of_contDiff hw_c2
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (kHessianOp k w x))
      (volume.restrict Ω) :=
    (ENNReal.continuous_ofReal.comp hF_cont).measurable.aemeasurable.restrict
  have hint_eq : ∫ x in Ω, φ x ∂(μOp (fun y ↦ (w y : EReal))) =
      ∫ x in Ω, (ENNReal.ofReal (kHessianOp k w x)).toReal • φ x ∂volume := by
    rw [hclass]
    exact setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) φ hΩ_open.measurableSet
  rw [hint_eq]
  have hsub : ∫ x in Ω, (ENNReal.ofReal (kHessianOp k w x)).toReal • φ x ∂volume =
      ∫ x in U_mid, (ENNReal.ofReal (kHessianOp k w x)).toReal • φ x ∂volume := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hΩ_open.measurableSet.nullMeasurableSet hU_sub ?_
    filter_upwards with x hx
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hK_sub (hφ_supp h)), smul_zero]
  rw [hsub]
  refine setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ ?_
  have hnn : 0 ≤ kHessianOp k w x := by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hw_adm x (hU_sub hx))).2 k hk1 le_rfl
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]

private lemma integrableOn_mul_of_tsupport_subset {f g : E → ℝ} {K S : Set E}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S) (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ K) (hg_cont : ContinuousOn g S) :
    IntegrableOn (fun x ↦ f x * g x) S volume := by
  have hfg_cont : Continuous (fun x ↦ f x * g x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxK : x ∈ K
    · exact (hf_cont.continuousAt).mul (hg_cont.continuousAt (hS.mem_nhds (hKS hxK)))
    · have hev : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          have hy0 : f y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hf_supp h)
          simp [hy0]
      exact continuousAt_const.congr hev.symm
  have hfg_supp : HasCompactSupport (fun x ↦ f x * g x) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      hf_supp (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  exact (hfg_cont.integrable_of_hasCompactSupport hfg_supp).integrableOn

private lemma tendstoUniformlyOn_posSq_diff {fSeq : ℕ → E → ℝ} {f g : E → ℝ}
    {K : Set E} (hK : IsCompact K) (hg_cont : ContinuousOn g K)
    (hf_cont : ContinuousOn f K) (hunif : TendstoUniformlyOn fSeq f atTop K) :
    TendstoUniformlyOn (fun m x ↦ (max (g x - fSeq m x) 0) ^ 2)
      (fun x ↦ (max (g x - f x) 0) ^ 2) atTop K := by
  rcases K.eq_empty_or_nonempty with h_emp | hK_ne
  · rw [h_emp]; exact tendstoUniformlyOn_empty
  obtain ⟨M_g, hMg⟩ := hK.exists_bound_of_continuousOn hg_cont
  obtain ⟨M_f, hMf⟩ := hK.exists_bound_of_continuousOn hf_cont
  set M : ℝ := 2 * (max M_g 0 + max M_f 0 + 1) + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hunif (min 1 (ε / M)) (lt_min one_pos (by positivity)))
  refine Filter.eventually_atTop.mpr ⟨N₁, fun m hm x hx ↦ ?_⟩
  have hdf := hN₁ m hm x hx
  rw [dist_comm, Real.dist_eq] at hdf
  have hdf1 : |fSeq m x - f x| < 1 := lt_of_lt_of_le hdf (min_le_left _ _)
  have hdfε : |fSeq m x - f x| < ε / M := lt_of_lt_of_le hdf (min_le_right _ _)
  have hgx : |g x| ≤ max M_g 0 := (Real.norm_eq_abs _ ▸ hMg x hx).trans (le_max_left _ _)
  have hfx : |f x| ≤ max M_f 0 := (Real.norm_eq_abs _ ▸ hMf x hx).trans (le_max_left _ _)
  have hfmx : |fSeq m x| ≤ max M_f 0 + 1 := by
    have htri := abs_add_le (fSeq m x - f x) (f x)
    have heq : fSeq m x - f x + f x = fSeq m x := by ring
    rw [heq] at htri
    linarith
  let a : ℝ := g x - fSeq m x
  let b : ℝ := g x - f x
  have ha_bd : |a| ≤ max M_g 0 + max M_f 0 + 1 := by
    calc |g x - fSeq m x| = |g x + (-fSeq m x)| := by ring_nf
      _ ≤ |g x| + |-fSeq m x| := abs_add_le _ _
      _ = |g x| + |fSeq m x| := by rw [abs_neg]
      _ ≤ max M_g 0 + (max M_f 0 + 1) := add_le_add hgx hfmx
      _ = max M_g 0 + max M_f 0 + 1 := by ring
  have hb_bd : |b| ≤ max M_g 0 + max M_f 0 + 1 := by
    calc |g x - f x| = |g x + (-f x)| := by ring_nf
      _ ≤ |g x| + |-f x| := abs_add_le _ _
      _ = |g x| + |f x| := by rw [abs_neg]
      _ ≤ max M_g 0 + max M_f 0 := add_le_add hgx hfx
      _ ≤ max M_g 0 + max M_f 0 + 1 := by linarith
  have hma_le : max a 0 ≤ |a| := max_le (le_abs_self a) (abs_nonneg a)
  have hmb_le : max b 0 ≤ |b| := max_le (le_abs_self b) (abs_nonneg b)
  have hsum_bd : 0 ≤ max a 0 + max b 0 ∧ max a 0 + max b 0 ≤ M :=
    ⟨add_nonneg (le_max_right _ _) (le_max_right _ _), by dsimp only [M]; linarith⟩
  have hdiff_max : |max a 0 - max b 0| ≤ |a - b| := by
    have h1 : max a 0 ≤ max b 0 + |a - b| :=
      max_le (by linarith [le_max_left b 0, le_abs_self (a - b)])
        (by linarith [le_max_right b 0, abs_nonneg (a - b)])
    have h2 : max b 0 ≤ max a 0 + |a - b| :=
      max_le (by linarith [le_max_left a 0, neg_le_abs (a - b)])
        (by linarith [le_max_right a 0, abs_nonneg (a - b)])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hab_diff : |a - b| = |fSeq m x - f x| := by
    have : a - b = -(fSeq m x - f x) := by dsimp only [a, b]; ring
    rw [this, abs_neg]
  rw [dist_comm, Real.dist_eq]
  have hsq_eq : (max a 0) ^ 2 - (max b 0) ^ 2 = (max a 0 - max b 0) * (max a 0 + max b 0) := by
    ring
  change |(max a 0) ^ 2 - (max b 0) ^ 2| < ε
  rw [hsq_eq, abs_mul, abs_of_nonneg hsum_bd.1]
  calc |max a 0 - max b 0| * (max a 0 + max b 0)
      ≤ |a - b| * M := mul_le_mul hdiff_max hsum_bd.2 hsum_bd.1 (abs_nonneg _)
    _ = |fSeq m x - f x| * M := by rw [hab_diff]
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hdfε hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private lemma tendsto_setIntegral_mul_of_tendstoUniformlyOn {S K : Set E}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {φSeq : ℕ → E → ℝ} {φ F : E → ℝ}
    (hφSeq_cont : ∀ m, Continuous (φSeq m)) (hφ_cont : Continuous φ)
    (hφSeq_supp : ∀ m, tsupport (φSeq m) ⊆ K) (hφ_supp : tsupport φ ⊆ K)
    (hF_cont : Continuous F)
    (hunif : TendstoUniformlyOn φSeq φ atTop K) :
    Tendsto (fun m ↦ ∫ x in S, φSeq m x * F x ∂volume) atTop
      (𝓝 (∫ x in S, φ x * F x ∂volume)) := by
  rcases K.eq_empty_or_nonempty with h_emp | hK_ne
  · have h0 : ∀ f : E → ℝ, tsupport f ⊆ K →
        ∫ x in S, f x * F x ∂volume = 0 := fun f hf ↦ by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      have hxK : x ∉ K := by simp [h_emp]
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hf h), zero_mul]
    simp [h0 _ hφ_supp, h0 _ (hφSeq_supp _)]
  obtain ⟨M_F, hMF⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  set M : ℝ := max M_F 0 + 1
  have hM_pos : 0 < M := by positivity
  set V : ℝ := volume.real K + 1
  have hV_pos : 0 < V := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (M * V)) (by positivity))
  refine ⟨N₁, fun m hm ↦ ?_⟩
  have hi₁ : IntegrableOn (fun x ↦ φSeq m x * F x) S volume :=
    integrableOn_mul_of_tsupport_subset hS hK hKS
      (hφSeq_cont m) (hφSeq_supp m) hF_cont.continuousOn
  have hi₂ : IntegrableOn (fun x ↦ φ x * F x) S volume :=
    integrableOn_mul_of_tsupport_subset hS hK hKS hφ_cont hφ_supp hF_cont.continuousOn
  rw [Real.dist_eq, ← integral_sub hi₁ hi₂]
  have hsub_K : ∫ x in S, (φSeq m x * F x - φ x * F x) ∂volume =
      ∫ x in K, (φSeq m x * F x - φ x * F x) ∂volume := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.measurableSet.nullMeasurableSet hKS ?_
    filter_upwards with x hx
    have h1 : φSeq m x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφSeq_supp m h)
    have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφ_supp h)
    simp [h1, h2]
  rw [hsub_K]
  have hpt : ∀ x ∈ K, ‖φSeq m x * F x - φ x * F x‖ ≤ ε / V := fun x hx ↦ by
    have hd := hN₁ m hm x hx
    rw [dist_comm, Real.dist_eq] at hd
    have hFx : |F x| ≤ M :=
      (Real.norm_eq_abs _ ▸ hMF x hx).trans (by dsimp only [M]; linarith [le_max_left M_F 0])
    calc ‖φSeq m x * F x - φ x * F x‖
        = |(φSeq m x - φ x) * F x| := by rw [Real.norm_eq_abs, ← sub_mul]
      _ = |φSeq m x - φ x| * |F x| := abs_mul _ _
      _ ≤ (ε / (M * V)) * M := mul_le_mul hd.le hFx (abs_nonneg _) (by positivity)
      _ = ε / V := by field_simp [hM_pos.ne']
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume) hK.measure_lt_top hpt
  calc ‖∫ x in K, (φSeq m x * F x - φ x * F x) ∂volume‖
      ≤ (ε / V) * volume.real K := hnorm_le
    _ < (ε / V) * V := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ = ε := div_mul_cancel₀ ε hV_pos.ne'

/-! ### 2. Boundary Collar Barrier Comparison -/

private lemma ereal_toReal_neg_eq (a : EReal) : (-a).toReal = -a.toReal := by
  induction a <;> simp

private lemma ereal_neg_ne_bot {a : EReal} (ha : a ≠ ⊤) : -a ≠ ⊥ :=
  fun h ↦ ha (by simpa using congrArg Neg.neg h)

private lemma ereal_neg_ne_top {a : EReal} (ha : a ≠ ⊥) : -a ≠ ⊤ :=
  fun h ↦ ha (by simpa using congrArg Neg.neg h)

private lemma hasDerivAt_posSq_bar (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by simp [hs.le]
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hzero : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[𝓝[≠] 0]
        fun h ↦ |slope (fun s : ℝ ↦ (max s 0) ^ 2) 0 h| :=
      Eventually.of_forall fun _ ↦ abs_nonneg _
    have hbound : (fun h : ℝ ↦
        |slope (fun s : ℝ ↦ (max s 0) ^ 2) 0 h|) ≤ᶠ[𝓝[≠] 0] fun h ↦ |h| := by
      filter_upwards [self_mem_nhdsWithin] with h _
      rw [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, sub_zero, abs_div, abs_pow, sq]
      by_cases h0 : h ≤ 0
      · simp [max_eq_right h0]
      · push Not at h0
        rw [max_eq_left h0.le, abs_of_pos h0, mul_div_cancel_right₀ _ h0.ne']
    have hlim : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_abs.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.trans (by simp)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hzero hbound)
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    simpa [pow_one] using (((hasDerivAt_id t).pow 2).congr_of_eventuallyEq hev)

private lemma contDiff_posSq_bar : ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ 2) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun t ↦ (hasDerivAt_posSq_bar t).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun t : ℝ ↦ (max t 0) ^ 2) =
      fun t ↦ (2 * max t 0) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    apply ContinuousLinearMap.ext
    intro s
    rw [(hasDerivAt_posSq_bar t).hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact ((continuous_const.mul (continuous_id.max continuous_const)).smul continuous_const)

/-- **Trudinger–Wang Boundary Collar Barrier Comparison**:
given a dominating measure `νBar` with Dirichlet solution `vBar` finite and continuous on
`V_bar ∩ Ω`, there exist `c₁ > 0` and `A > 0` such that
`{x ∈ closure Ω | -c₁ ≤ Ψ x} ⊆ V_bar` and
`(uSeq m x).toReal ≤ (vBar x).toReal + A * (-Ψ x)`
for every `m` and `x ∈ Ω` with `-c₁ < Ψ x`. -/
theorem collar_sol_le_vBar_add_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω V_bar W₀ : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hV_open : IsOpen V_bar) (hfr_sub : frontier Ω ⊆ V_bar)
    {Ψ : E → ℝ} (hW₀_sub : closure Ω ⊆ W₀) (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_neg : ∀ x ∈ Ω, Ψ x < 0) (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    (hΨ_adm : ∀ x ∈ W₀, IsStrictKAdmPV k (euclidHessian Ψ x))
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure E} (hνBar : νBar Ω < ⊤) {vBar : E → EReal}
    (hvBar : IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤)
    (hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω))
    {νSeq : ℕ → Measure E} {uSeq : ℕ → E → EReal}
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m)) :
    ∃ c₁ A : ℝ, 0 < c₁ ∧ 0 < A ∧ {x ∈ closure Ω | -c₁ ≤ Ψ x} ⊆ V_bar ∧
      ∀ m, ∀ x ∈ Ω, -c₁ < Ψ x →
        (uSeq m x).toReal ≤ (vBar x).toReal + A * (-Ψ x) := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΨ_cont : Continuous Ψ := hΨ_c2.continuous
  have hc₁_ex : ∃ c₁ : ℝ, 0 < c₁ ∧ {x ∈ closure Ω | -c₁ ≤ Ψ x} ⊆ V_bar := by
    let K_out : Set E := closure Ω \ V_bar
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
      by_contra hxV
      have : x ∈ K_out := ⟨hx.1, hxV⟩
      rw [hemp] at this
      exact this
    · have hK_comp : IsCompact K_out := hΩ_bdd.isCompact_closure.diff hV_open
      obtain ⟨x_max, hx_max, hmax⟩ := hK_comp.exists_isMaxOn hne hΨ_cont.continuousOn
      have hx_Ω : x_max ∈ Ω := by
        by_contra hxΩ
        have hfr : x_max ∈ frontier Ω := by
          rw [frontier, hΩ_open.interior_eq]; exact ⟨hx_max.1, hxΩ⟩
        exact hx_max.2 (hfr_sub hfr)
      have hneg : Ψ x_max < 0 := hΨ_neg x_max hx_Ω
      refine ⟨(-Ψ x_max) / 2, by linarith, fun x hx ↦ ?_⟩
      by_contra hxV
      have hle : Ψ x ≤ Ψ x_max := hmax ⟨hx.1, hxV⟩
      have hx2 : -(-Ψ x_max / 2) ≤ Ψ x := hx.2
      linarith
  obtain ⟨c₁, hc₁_pos, hcol_sub⟩ := hc₁_ex
  let K_col : Set E := {x ∈ closure Ω | -c₁ ≤ Ψ x}
  have hK_col_comp : IsCompact K_col :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_Ici.preimage hΨ_cont)) (fun _ hx ↦ hx.1)
  let K_lvl : Set E := {x ∈ closure Ω | Ψ x = -c₁}
  have hK_lvl_comp : IsCompact K_lvl :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_singleton.preimage hΨ_cont)) (fun _ hx ↦ hx.1)
  have hK_lvl_sub : K_lvl ⊆ V_bar ∩ Ω := fun x hx ↦ by
    refine ⟨hcol_sub ⟨hx.1, by linarith [hx.2]⟩, ?_⟩
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx.1, hxΩ⟩
    linarith [hΨ_zero x hfr, hx.2]
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := uniform_upper_bound_on_compact_collar hk1 hkN hΩ hV_open
    hTW hνBar hvBar hvBar_fin hvBar_cont hdom hsol hK_lvl_comp hK_lvl_sub
  let A : ℝ := (M₁ + 2) / c₁
  have hA_pos : 0 < A := div_pos (by linarith) hc₁_pos
  refine ⟨c₁, A, hc₁_pos, hA_pos, hcol_sub, fun m x₀ hx₀ hx₀_Ψ ↦ ?_⟩
  classical
  by_contra hnot
  push Not at hnot
  set Δ : ℝ := (uSeq m x₀).toReal - ((vBar x₀).toReal + A * (-Ψ x₀))
  have hΔ_pos : 0 < Δ := sub_pos.mpr hnot
  set σ : ℝ := min (1 / 8 : ℝ) (Δ / 4)
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by linarith)
  have hσ_le_Δ : 4 * σ ≤ Δ := by linarith [min_le_right (1 / 8 : ℝ) (Δ / 4)]
  have hσ_lt_qtr : σ < 1 / 4 := by linarith [min_le_left (1 / 8 : ℝ) (Δ / 4)]
  let U : E → EReal := -(uSeq m)
  let V : E → EReal := -vBar
  have hu_unp := (isKHessianDirichletSol_iff ..).mp (hsol m)
  have hv_unp := (isKHessianDirichletSol_iff ..).mp hvBar
  have hU_phi : U ∈ PhiKSubharmonic k Ω := hu_unp.2.1
  have hV_phi : V ∈ PhiKSubharmonic k Ω := hv_unp.2.1
  have hU_sub : IsKSubharmonicOn k Ω U := (mem_phiKSubharmonic_iff U).mp hU_phi |>.1
  have hV_sub : IsKSubharmonicOn k Ω V := (mem_phiKSubharmonic_iff V).mp hV_phi |>.1
  have hU_nonpos : ∀ x ∈ Ω, U x ≤ 0 := fun x hx ↦ by
    simpa only [U, Pi.neg_apply, neg_zero] using EReal.neg_le_neg_iff.mpr (hu_unp.1 x hx)
  have hV_nonpos : ∀ x ∈ Ω, V x ≤ 0 := fun x hx ↦ by
    simpa only [V, Pi.neg_apply, neg_zero] using EReal.neg_le_neg_iff.mpr (hv_unp.1 x hx)
  have hU_bdry : ContinuousNearBoundaryZero Ω (-U) := by simpa [U] using hu_unp.2.2.1
  have hV_bdry : ContinuousNearBoundaryZero Ω (-V) := by simpa [V] using hv_unp.2.2.1
  obtain ⟨c_U, U_seq, δ_U, hcU_pos, hδU_pos, hδU_lim, hU_c2, hU_c2_np, _, hU_adm, hU_pt,
      hU_moll, hU_col_u⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero
      hΨ_adm hU_sub hU_nonpos hU_bdry
  obtain ⟨c_V, V_seq, δ_V, hcV_pos, hδV_pos, hδV_lim, hV_c2, hV_c2_np, _, hV_adm, hV_pt,
      hV_moll, hV_col_v⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero
      hΨ_adm hV_sub hV_nonpos hV_bdry
  have hu_VO := continuousOn_of_collar_sol hk1 hkN hΩ hV_open hTW hνBar hvBar hvBar_fin hvBar_cont
    hdom hsol m
  have hU_VO_fin : ∀ x ∈ V_bar ∩ Ω, U x ≠ ⊥ ∧ U x ≠ ⊤ := fun x hx ↦ by
    have h1 := hu_VO.1 x hx
    exact ⟨ereal_neg_ne_bot h1.2, ereal_neg_ne_top h1.1⟩
  have hU_VO_cont : ContinuousOn (fun x ↦ (U x).toReal) (V_bar ∩ Ω) := by
    have heq : EqOn (fun x ↦ (U x).toReal) (fun x ↦ -(uSeq m x).toReal) (V_bar ∩ Ω) :=
      fun x _ ↦ ereal_toReal_neg_eq _
    exact hu_VO.2.neg.congr heq
  have hV_VO_fin : ∀ x ∈ V_bar ∩ Ω, V x ≠ ⊥ ∧ V x ≠ ⊤ := fun x hx ↦ by
    have h1 := hvBar_fin x hx
    exact ⟨ereal_neg_ne_bot h1.2, ereal_neg_ne_top h1.1⟩
  have hV_VO_cont : ContinuousOn (fun x ↦ (V x).toReal) (V_bar ∩ Ω) := by
    have heq : EqOn (fun x ↦ (V x).toReal) (fun x ↦ -(vBar x).toReal) (V_bar ∩ Ω) :=
      fun x _ ↦ ereal_toReal_neg_eq _
    exact hvBar_cont.neg.congr heq
  have hU_unif : TendstoUniformlyOn U_seq (fun x ↦ (U x).toReal) atTop K_col :=
    tendstoUniformlyOn_collar_of_c2_approx hΩ_open hΩ_bdd hV_open hΨ_cont hΨ_zero hcol_sub
      hU_VO_fin hU_VO_cont hcU_pos hδU_pos hδU_lim hU_moll hU_col_u
  have hV_unif : TendstoUniformlyOn V_seq (fun x ↦ (V x).toReal) atTop K_col :=
    tendstoUniformlyOn_collar_of_c2_approx hΩ_open hΩ_bdd hV_open hΨ_cont hΨ_zero hcol_sub
      hV_VO_fin hV_VO_cont hcV_pos hδV_pos hδV_lim hV_moll hV_col_v
  have hU_col_cont : ContinuousOn (fun x ↦ (U x).toReal) K_col :=
    hU_unif.continuousOn
      (Eventually.of_forall fun i ↦ (hU_c2 i).continuous.continuousOn).frequently
  have hV_col_cont : ContinuousOn (fun x ↦ (V x).toReal) K_col :=
    hV_unif.continuousOn
      (Eventually.of_forall fun j ↦ (hV_c2 j).continuous.continuousOn).frequently
  let G : E → ℝ := fun x ↦ (V x).toReal + A * Ψ x - 2 * σ - (U x).toReal
  have hG_cont : ContinuousOn G K_col :=
    ((hV_col_cont.add (continuousOn_const.mul hΨ_cont.continuousOn)).sub
      continuousOn_const).sub hU_col_cont
  have hx₀_col : x₀ ∈ K_col := ⟨subset_closure hx₀, hx₀_Ψ.le⟩
  have hG_x0 : 2 * σ ≤ G x₀ := by
    have h1 : G x₀ = Δ - 2 * σ := by
      simp only [G, U, V, Δ, Pi.neg_apply, ereal_toReal_neg_eq]
      ring
    linarith
  have hU_fr : ∀ x ∈ frontier Ω, (U x).toReal = 0 := fun x hx ↦ by
    have hfr := ((continuousNearBoundaryZero_iff _ _).mp hu_unp.2.2.1).choose_spec.2.2.2.2 x hx
    simp [U, hfr]
  have hV_fr : ∀ x ∈ frontier Ω, (V x).toReal = 0 := fun x hx ↦ by
    have hfr := ((continuousNearBoundaryZero_iff _ _).mp hv_unp.2.2.1).choose_spec.2.2.2.2 x hx
    simp [V, hfr]
  have hG_fr : ∀ x ∈ frontier Ω, G x < -σ := fun x hx ↦ by
    have hval : G x = -2 * σ := by
      simp only [G, hU_fr x hx, hV_fr x hx, hΨ_zero x hx]; ring
    linarith
  have hG_lvl : ∀ x ∈ K_lvl, G x < -σ := fun x hx ↦ by
    have hx_VO := hK_lvl_sub hx
    have hVx : (V x).toReal ≤ 0 := by
      simp only [V, Pi.neg_apply, ereal_toReal_neg_eq]
      linarith [EReal.toReal_nonneg (hv_unp.1 x hx_VO.2)]
    have hUx : -(U x).toReal ≤ M₁ := by
      simp only [U, Pi.neg_apply, ereal_toReal_neg_eq, neg_neg]
      exact (EReal.toReal_le_toReal (hM₁_bd m x hx).2
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hu_unp.1 x hx_VO.2)))
        (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe M₁)
    have hAΨ : A * Ψ x = -(M₁ + 2) := by
      rw [hx.2]
      dsimp only [A]
      field_simp [hc₁_pos.ne']
    have hG_eq : G x = (V x).toReal + A * Ψ x - 2 * σ + (-(U x).toReal) := by
      dsimp only [G]; ring
    linarith
  let K_pos : Set E := {x ∈ K_col | -σ ≤ G x}
  have hK_pos_closed : IsClosed K_pos :=
    hG_cont.preimage_isClosed_of_isClosed hK_col_comp.isClosed isClosed_Ici
  have hK_pos_comp : IsCompact K_pos :=
    hK_col_comp.of_isClosed_subset hK_pos_closed (fun _ hx ↦ hx.1)
  have hx₀_Kpos : x₀ ∈ K_pos := ⟨hx₀_col, by linarith⟩
  have hK_pos_ne : K_pos.Nonempty := ⟨x₀, hx₀_Kpos⟩
  have hK_pos_Ω : K_pos ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx.1.1, hxΩ⟩
    linarith [hx.2, hG_fr x hfr]
  have hK_pos_Ψ : ∀ x ∈ K_pos, -c₁ < Ψ x ∧ Ψ x < 0 := fun x hx ↦ by
    refine ⟨lt_of_le_of_ne hx.1.2 (fun h ↦ ?_), hΨ_neg x (hK_pos_Ω hx)⟩
    have hx_lvl : x ∈ K_lvl := ⟨hx.1.1, h.symm⟩
    linarith [hx.2, hG_lvl x hx_lvl]
  obtain ⟨x_min, hx_min, hΨ_min⟩ := hK_pos_comp.exists_isMinOn hK_pos_ne hΨ_cont.continuousOn
  obtain ⟨x_max, hx_max, hΨ_max⟩ := hK_pos_comp.exists_isMaxOn hK_pos_ne hΨ_cont.continuousOn
  set m_min : ℝ := Ψ x_min
  set m_max : ℝ := Ψ x_max
  have hm_min_gt : -c₁ < m_min := (hK_pos_Ψ x_min hx_min).1
  have hm_max_lt : m_max < 0 := (hK_pos_Ψ x_max hx_max).2
  set ε₁ : ℝ := (m_min + c₁) / 2
  set ε₂ : ℝ := (-m_max) / 2
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; linarith
  let U_mid : Set E := {x ∈ Ω | -c₁ + ε₁ / 2 < Ψ x ∧ Ψ x < -ε₂ / 2}
  let K_mid : Set E := {x ∈ closure Ω | -c₁ + ε₁ ≤ Ψ x ∧ Ψ x ≤ -ε₂}
  let K_cl_mid : Set E := {x ∈ closure Ω | -c₁ + ε₁ / 3 ≤ Ψ x ∧ Ψ x ≤ -ε₂ / 3}
  have hU_mid_open : IsOpen U_mid :=
    hΩ_open.inter ((isOpen_lt continuous_const hΨ_cont).inter
      (isOpen_lt hΨ_cont continuous_const))
  have hU_mid_sub_Ω : U_mid ⊆ Ω := fun _ hx ↦ hx.1
  have hU_mid_sub_col : U_mid ⊆ K_col := fun x hx ↦
    ⟨subset_closure hx.1, by linarith [hx.2.1, hε₁_pos]⟩
  have hK_mid_comp : IsCompact K_mid :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter ((isClosed_Ici.preimage hΨ_cont).inter
        (isClosed_Iic.preimage hΨ_cont)))
      (fun _ hx ↦ hx.1)
  have hK_cl_comp : IsCompact K_cl_mid :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter ((isClosed_Ici.preimage hΨ_cont).inter
        (isClosed_Iic.preimage hΨ_cont)))
      (fun _ hx ↦ hx.1)
  have hK_cl_sub_Ω : K_cl_mid ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx.1, hxΩ⟩
    linarith [hΨ_zero x hfr, hx.2.2, hε₂_pos]
  have hK_pos_sub_mid : K_pos ⊆ K_mid := fun x hx ↦ by
    have hmin_x : Ψ x_min ≤ Ψ x := hΨ_min hx
    have hmax_x : Ψ x ≤ Ψ x_max := hΨ_max hx
    refine ⟨hx.1.1, by dsimp only [ε₁, m_min] at *; linarith,
      by dsimp only [ε₂, m_max] at *; linarith⟩
  have hK_mid_sub_U : K_mid ⊆ U_mid := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hK_cl_sub_Ω ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    exact ⟨hxΩ, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hK_mid_sub_col : K_mid ⊆ K_col := fun x hx ↦
    ⟨hx.1, by linarith [hx.2.1, hε₁_pos]⟩
  have hK_mid_sub_Ω : K_mid ⊆ Ω := hK_mid_sub_U.trans hU_mid_sub_Ω
  have hU_mid_sub_cl : U_mid ⊆ K_cl_mid := fun x hx ↦
    ⟨subset_closure hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hG_out_mid : ∀ x ∈ K_col, x ∉ K_mid → G x < -σ := fun x hx hxK ↦ by
    by_contra hnot_lt
    push Not at hnot_lt
    exact hxK (hK_pos_sub_mid ⟨hx, hnot_lt⟩)
  set η_Ψ : ℝ := σ / (8 * (A + 1))
  have hη_Ψ_pos : 0 < η_Ψ := by positivity
  obtain ⟨δ_Ψ, hδΨ_pos, hΨ_unif, hΨδ_adm⟩ :=
    mollify_strict_kSubharmonic_defining hk1 hkN hΩ_bdd hW₀_sub hΨ_c2 hΨ_adm hη_Ψ_pos
  let Ψ_δ : E → ℝ := pvMoll (n := n) δ_Ψ Ψ
  have hΨδ_c_inf : ContDiff ℝ (⊤ : ℕ∞) Ψ_δ :=
    contDiff_pvMoll hδΨ_pos hΨ_c2.continuous.locallyIntegrable
  have hΨδ_c3 : ContDiffOn ℝ 3 Ψ_δ U_mid := (hΨδ_c_inf.of_le (by norm_cast)).contDiffOn
  have hAΨ_c2 : ContDiff ℝ 2 (fun y ↦ A * Ψ_δ y) :=
    contDiff_const.mul (hΨδ_c_inf.of_le (by norm_cast))
  have hAΨ_F_cont : Continuous (kHessianOp k (fun y ↦ A * Ψ_δ y)) :=
    continuous_kHessianOp_of_contDiff hAΨ_c2
  have hAΨ_adm : ∀ x ∈ closure Ω,
      IsKAdmissibleMatrix k (euclidHessian (fun y ↦ A * Ψ_δ y) x) := fun x hx ↦ by
    have heq : euclidHessian (fun y ↦ A * Ψ_δ y) x = A • euclidHessian Ψ_δ x :=
      pv_hessian_const_mul isOpen_univ (hΨδ_c_inf.of_le (by norm_cast)).contDiffOn A (mem_univ x)
    rw [heq]
    exact (hΨδ_adm x hx).isKAdmissible.smulPV hA_pos.le
  have hU_phi_seq : ∀ i, (fun x ↦ (U_seq i x : EReal)) ∈ PhiKSubharmonic k Ω := fun i ↦
    (mem_phiKSubharmonic_iff _).mpr ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN
      hΩ_open (hU_c2 i).contDiffOn (hU_adm i),
      let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  have hV_phi_seq : ∀ j, (fun x ↦ (V_seq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j ↦
    (mem_phiKSubharmonic_iff _).mpr ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN
      hΩ_open (hV_c2 j).contDiffOn (hV_adm j),
      let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  have hμU_vague :
      TendstoVaguelyOn Ω (fun i ↦ μOp (fun x ↦ (U_seq i x : EReal))) (μOp U) :=
    hTW.tendstoVaguelyOn hU_phi_seq hU_phi
      (fun K _ hKΩ ↦ ⟨0, fun i x hx ↦ EReal.coe_le_coe_iff.mpr (hU_c2_np i x (hKΩ hx))⟩)
      ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall hU_pt))
  have hμV_vague :
      TendstoVaguelyOn Ω (fun j ↦ μOp (fun x ↦ (V_seq j x : EReal))) (μOp V) :=
    hTW.tendstoVaguelyOn hV_phi_seq hV_phi
      (fun K _ hKΩ ↦ ⟨0, fun j x hx ↦ EReal.coe_le_coe_iff.mpr (hV_c2_np j x (hKΩ hx))⟩)
      ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall hV_pt))
  obtain ⟨I_moll, hI_moll⟩ :=
    Filter.eventually_atTop.mp (hU_moll K_cl_mid hK_cl_comp hK_cl_sub_Ω)
  obtain ⟨J_moll, hJ_moll⟩ :=
    Filter.eventually_atTop.mp (hV_moll K_cl_mid hK_cl_comp hK_cl_sub_Ω)
  obtain ⟨I_unif, hI_unif⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hU_unif) (σ / 4) (by linarith))
  obtain ⟨J_unif, hJ_unif⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hV_unif) (σ / 4) (by linarith))
  set I₀ : ℕ := max I_moll I_unif
  set J₀ : ℕ := max J_moll J_unif
  have hU_c3 : ∀ i ≥ I₀, ContDiffOn ℝ 3 (U_seq i) U_mid := fun i hi ↦ by
    have heq : EqOn (U_seq i)
        (fun x ↦ pvMoll (n := n) (δ_U i)
          (Ω.indicator (fun y ↦ (max (U y) (-((i : ℝ) + 1) : EReal)).toReal)) x -
          1 / ((i : ℝ) + 1)) U_mid := fun x hx ↦
      hI_moll i ((le_max_left _ _).trans hi) x (hU_mid_sub_cl hx)
    have hsm : ContDiff ℝ 3 (fun x ↦ pvMoll (n := n) (δ_U i)
        (Ω.indicator (fun y ↦ (max (U y) (-((i : ℝ) + 1) : EReal)).toReal)) x -
        1 / ((i : ℝ) + 1)) :=
      ((contDiff_pvMoll (hδU_pos i)
        (locallyIntegrable_trunc hkN hΩ_open hU_sub hU_nonpos i)).of_le
        (by norm_cast)).sub contDiff_const
    exact hsm.contDiffOn.congr heq
  have hV_c3 : ∀ j ≥ J₀, ContDiffOn ℝ 3 (V_seq j) U_mid := fun j hj ↦ by
    have heq : EqOn (V_seq j)
        (fun x ↦ pvMoll (n := n) (δ_V j)
          (Ω.indicator (fun y ↦ (max (V y) (-((j : ℝ) + 1) : EReal)).toReal)) x -
          1 / ((j : ℝ) + 1)) U_mid := fun x hx ↦
      hJ_moll j ((le_max_left _ _).trans hj) x (hU_mid_sub_cl hx)
    have hsm : ContDiff ℝ 3 (fun x ↦ pvMoll (n := n) (δ_V j)
        (Ω.indicator (fun y ↦ (max (V y) (-((j : ℝ) + 1) : EReal)).toReal)) x -
        1 / ((j : ℝ) + 1)) :=
      ((contDiff_pvMoll (hδV_pos j)
        (locallyIntegrable_trunc hkN hΩ_open hV_sub hV_nonpos j)).of_le
        (by norm_cast)).sub contDiff_const
    exact hsm.contDiffOn.congr heq
  let W_j : ℕ → E → ℝ := fun j x ↦ V_seq j x + A * Ψ_δ x - 2 * σ
  let φ_ij : ℕ → ℕ → E → ℝ := fun i j x ↦
    if x ∈ U_mid then (max (W_j j x - U_seq i x) 0) ^ 2 else 0
  let φ_lim_j : ℕ → E → ℝ := fun j x ↦
    if x ∈ U_mid then (max (W_j j x - (U x).toReal) 0) ^ 2 else 0
  let φ : E → ℝ := fun x ↦
    if x ∈ U_mid then (max ((V x).toReal + A * Ψ_δ x - 2 * σ - (U x).toReal) 0) ^ 2 else 0
  have hAΨ_bound : ∀ x ∈ closure Ω, A * |Ψ_δ x - Ψ x| < σ / 8 := fun x hx ↦ by
    have h1 := hΨ_unif x hx
    have h2 : A * |Ψ_δ x - Ψ x| ≤ A * η_Ψ := mul_le_mul_of_nonneg_left h1.le hA_pos.le
    have h3 : A * η_Ψ < σ / 8 := by
      dsimp only [η_Ψ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h2.trans_lt h3
  have hφ_ij_supp :
      ∀ i ≥ I₀, ∀ j ≥ J₀, tsupport (φ_ij i j) ⊆ K_mid := fun i hi j hj ↦ by
    refine closure_minimal (fun x hx ↦ ?_) hK_mid_comp.isClosed
    by_contra hxK
    apply hx
    dsimp only [φ_ij]
    split_ifs with hxU
    · have hGx := hG_out_mid x (hU_mid_sub_col hxU) hxK
      have hU_d : |U_seq i x - (U x).toReal| < σ / 4 := by
        have hd := hI_unif i ((le_max_right _ _).trans hi) x (hU_mid_sub_col hxU)
        rwa [dist_comm, Real.dist_eq] at hd
      have hV_d : |V_seq j x - (V x).toReal| < σ / 4 := by
        have hd := hJ_unif j ((le_max_right _ _).trans hj) x (hU_mid_sub_col hxU)
        rwa [dist_comm, Real.dist_eq] at hd
      have hΨ_d := hAΨ_bound x (subset_closure (hU_mid_sub_Ω hxU))
      have h_le0 : W_j j x - U_seq i x ≤ 0 := by
        have hΨ_abs : |A * Ψ_δ x - A * Ψ x| < σ / 8 := by
          rw [← mul_sub, abs_mul, abs_of_pos hA_pos]; exact hΨ_d
        linarith [(abs_lt.mp hU_d).1, (abs_lt.mp hV_d).2, (abs_lt.mp hΨ_abs).2]
      rw [max_eq_right h_le0, sq, mul_zero]
    · rfl
  have hφ_lim_j_supp : ∀ j ≥ J₀, tsupport (φ_lim_j j) ⊆ K_mid := fun j hj ↦ by
    refine closure_minimal (fun x hx ↦ ?_) hK_mid_comp.isClosed
    by_contra hxK
    apply hx
    dsimp only [φ_lim_j]
    split_ifs with hxU
    · have hGx := hG_out_mid x (hU_mid_sub_col hxU) hxK
      have hV_d : |V_seq j x - (V x).toReal| < σ / 4 := by
        have hd := hJ_unif j ((le_max_right _ _).trans hj) x (hU_mid_sub_col hxU)
        rwa [dist_comm, Real.dist_eq] at hd
      have hΨ_d := hAΨ_bound x (subset_closure (hU_mid_sub_Ω hxU))
      have h_le0 : W_j j x - (U x).toReal ≤ 0 := by
        have hΨ_abs : |A * Ψ_δ x - A * Ψ x| < σ / 8 := by
          rw [← mul_sub, abs_mul, abs_of_pos hA_pos]; exact hΨ_d
        linarith [(abs_lt.mp hV_d).2, (abs_lt.mp hΨ_abs).2]
      rw [max_eq_right h_le0, sq, mul_zero]
    · rfl
  have hφ_supp : tsupport φ ⊆ K_mid := by
    refine closure_minimal (fun x hx ↦ ?_) hK_mid_comp.isClosed
    by_contra hxK
    apply hx
    dsimp only [φ]
    split_ifs with hxU
    · have hGx := hG_out_mid x (hU_mid_sub_col hxU) hxK
      have hΨ_d := hAΨ_bound x (subset_closure (hU_mid_sub_Ω hxU))
      have h_le0 : (V x).toReal + A * Ψ_δ x - 2 * σ - (U x).toReal ≤ 0 := by
        have hΨ_abs : |A * Ψ_δ x - A * Ψ x| < σ / 8 := by
          rw [← mul_sub, abs_mul, abs_of_pos hA_pos]; exact hΨ_d
        linarith [(abs_lt.mp hΨ_abs).2]
      rw [max_eq_right h_le0, sq, mul_zero]
    · rfl
  have hφ_ij_c1 :
      ∀ i ≥ I₀, ∀ j ≥ J₀, ContDiff ℝ 1 (φ_ij i j) := fun i hi j hj ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxK : x ∈ K_mid
    · have hxU : x ∈ U_mid := hK_mid_sub_U hxK
      have hev : φ_ij i j =ᶠ[𝓝 x] fun y ↦ (max (W_j j y - U_seq i y) 0) ^ 2 :=
        Filter.eventually_of_mem (hU_mid_open.mem_nhds hxU) fun y hy ↦ by
          simp only [φ_ij, hy, ↓reduceIte]
      have hW_c1 : ContDiffOn ℝ 1 (fun y ↦ W_j j y - U_seq i y) U_mid :=
        ((((hV_c3 j hj).of_le (by norm_cast)).add
          ((hΨδ_c3.of_le (by norm_cast)).const_smul A)).sub
          contDiffOn_const).sub ((hU_c3 i hi).of_le (by norm_cast))
      exact ((contDiff_posSq_bar.comp_contDiffOn hW_c1).contDiffAt
        (hU_mid_open.mem_nhds hxU)).congr_of_eventuallyEq hev
    · have hev : φ_ij i j =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK_mid_comp.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          by_contra hy0
          exact hy (hφ_ij_supp i hi j hj (subset_tsupport _ hy0))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_lim_j_cont : ∀ j ≥ J₀, Continuous (φ_lim_j j) := fun j hj ↦ by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxK : x ∈ K_mid
    · have hxU : x ∈ U_mid := hK_mid_sub_U hxK
      have hev : φ_lim_j j =ᶠ[𝓝 x] fun y ↦ (max (W_j j y - (U y).toReal) 0) ^ 2 :=
        Filter.eventually_of_mem (hU_mid_open.mem_nhds hxU) fun y hy ↦ by
          simp only [φ_lim_j, hy, ↓reduceIte]
      have hc : ContinuousOn (fun y ↦ (max (W_j j y - (U y).toReal) 0) ^ 2) U_mid := by
        have hW : ContinuousOn (W_j j) U_mid :=
          ((hV_c2 j).continuous.continuousOn.add
            (continuousOn_const.mul hΨδ_c_inf.continuous.continuousOn)).sub continuousOn_const
        exact ((hW.sub (hU_col_cont.mono hU_mid_sub_col)).sup continuousOn_const).pow 2
      exact (hc.continuousAt (hU_mid_open.mem_nhds hxU)).congr hev.symm
    · have hev : φ_lim_j j =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK_mid_comp.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          by_contra hy0
          exact hy (hφ_lim_j_supp j hj (subset_tsupport _ hy0))
      exact continuousAt_const.congr hev.symm
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxK : x ∈ K_mid
    · have hxU : x ∈ U_mid := hK_mid_sub_U hxK
      have hev :
          φ =ᶠ[𝓝 x] fun y ↦
            (max ((V y).toReal + A * Ψ_δ y - 2 * σ - (U y).toReal) 0) ^ 2 :=
        Filter.eventually_of_mem (hU_mid_open.mem_nhds hxU) fun y hy ↦ by
          simp only [φ, hy, ↓reduceIte]
      have hc : ContinuousOn
          (fun y ↦ (max ((V y).toReal + A * Ψ_δ y - 2 * σ - (U y).toReal) 0) ^ 2) U_mid := by
        have hW : ContinuousOn (fun y ↦ (V y).toReal + A * Ψ_δ y - 2 * σ) U_mid :=
          (((hV_col_cont.mono hU_mid_sub_col).add
            (continuousOn_const.mul hΨδ_c_inf.continuous.continuousOn)).sub continuousOn_const)
        exact ((hW.sub (hU_col_cont.mono hU_mid_sub_col)).sup continuousOn_const).pow 2
      exact (hc.continuousAt (hU_mid_open.mem_nhds hxU)).congr hev.symm
    · have hev : φ =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hK_mid_comp.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ by
          by_contra hy0
          exact hy (hφ_supp (subset_tsupport _ hy0))
      exact continuousAt_const.congr hev.symm
  have hstep_ij : ∀ i ≥ I₀, ∀ j ≥ J₀,
      ∫ x in U_mid, φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume +
        ∫ x in Ω, φ_ij i j x ∂(μOp (fun y ↦ (V_seq j y : EReal))) ≤
        ∫ x in Ω, φ_ij i j x ∂(μOp (fun y ↦ (U_seq i y : EReal))) := fun i hi j hj ↦ by
    have hW_c3 : ContDiffOn ℝ 3 (W_j j) U_mid :=
      (((hV_c3 j hj).add ((hΨδ_c3.const_smul A))).sub contDiffOn_const)
    have hW_hess : ∀ x ∈ U_mid, euclidHessian (W_j j) x =
        euclidHessian (V_seq j) x + euclidHessian (fun y ↦ A * Ψ_δ y) x := fun x hx ↦ by
      have hsub_c : euclidHessian (W_j j) x =
          euclidHessian (fun y ↦ V_seq j y + A * Ψ_δ y) x := by
        ext a b
        have : (fun y ↦ V_seq j y + A * Ψ_δ y - 2 * σ) =
            (fun y ↦ (V_seq j y + A * Ψ_δ y) + (-2 * σ)) := by ext y; ring
        rw [show W_j j = fun y ↦ V_seq j y + A * Ψ_δ y - 2 * σ from rfl, this]
        simp only [euclidHessian_apply, fderiv_add_const]
      rw [hsub_c]
      exact pv_hessian_add hU_mid_open ((hV_c3 j hj).of_le (by norm_num))
        ((hΨδ_c3.const_smul A).of_le (by norm_num)) hx
    have hW_adm :
        ∀ x ∈ U_mid, IsKAdmissibleMatrix k (euclidHessian (W_j j) x) := fun x hx ↦ by
      rw [hW_hess x hx]
      exact (hV_adm j x (hU_mid_sub_Ω hx)).addPV hkN
        (hAΨ_adm x (subset_closure (hU_mid_sub_Ω hx)))
    have hφ_hc : HasCompactSupport (φ_ij i j) :=
      HasCompactSupport.of_support_subset_isCompact hK_mid_comp fun x hx ↦
        hφ_ij_supp i hi j hj (subset_tsupport _ hx)
    have hibp := smooth_test_diff_kHessianOp_le_zero hk1 hkN hU_mid_open
      (hU_c3 i hi) hW_c3 (fun x hx ↦ hU_adm i x (hU_mid_sub_Ω hx)) hW_adm
      (fun x hx ↦ by simp only [φ_ij, hx, ↓reduceIte]) hφ_hc
      ((hφ_ij_supp i hi j hj).trans hK_mid_sub_U)
    have hsuper : ∀ x ∈ U_mid,
        φ_ij i j x * (kHessianOp k (V_seq j) x + kHessianOp k (fun y ↦ A * Ψ_δ y) x -
          kHessianOp k (U_seq i) x) ≤
        φ_ij i j x * (kHessianOp k (W_j j) x - kHessianOp k (U_seq i) x) := fun x hx ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ?_
      · have hsup := elemSymmMatrix_add_ge_add hk1 hkN (hV_adm j x (hU_mid_sub_Ω hx))
          (hAΨ_adm x (subset_closure (hU_mid_sub_Ω hx)))
        rw [← hW_hess x hx] at hsup
        simp only [kHessianOp_def]
        linarith
      · simp only [φ_ij, hx, ↓reduceIte]; exact sq_nonneg _
    have hV_F_cont : Continuous (kHessianOp k (V_seq j)) :=
      continuous_kHessianOp_of_contDiff (hV_c2 j)
    have hU_F_cont : Continuous (kHessianOp k (U_seq i)) :=
      continuous_kHessianOp_of_contDiff (hU_c2 i)
    have hW_F_cont : ContinuousOn (kHessianOp k (W_j j)) U_mid :=
      ((cont_pvElemSymm k).continuousOn.comp
        (continuousOn_hessianMatrix_of_contDiffOn hU_mid_open (hW_c3.of_le (by norm_num)))
        (Set.mapsTo_univ _ _)).congr fun _ _ ↦ kHessianOp_def k _ _
    have hiA : IntegrableOn (fun x ↦ φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x) U_mid
        volume := integrableOn_mul_of_tsupport_subset hU_mid_open hK_mid_comp hK_mid_sub_U
      (hφ_ij_c1 i hi j hj).continuous (hφ_ij_supp i hi j hj) hAΨ_F_cont.continuousOn
    have hiV : IntegrableOn (fun x ↦ φ_ij i j x * kHessianOp k (V_seq j) x) U_mid volume :=
      integrableOn_mul_of_tsupport_subset hU_mid_open hK_mid_comp hK_mid_sub_U
        (hφ_ij_c1 i hi j hj).continuous (hφ_ij_supp i hi j hj) hV_F_cont.continuousOn
    have hiU : IntegrableOn (fun x ↦ φ_ij i j x * kHessianOp k (U_seq i) x) U_mid volume :=
      integrableOn_mul_of_tsupport_subset hU_mid_open hK_mid_comp hK_mid_sub_U
        (hφ_ij_c1 i hi j hj).continuous (hφ_ij_supp i hi j hj) hU_F_cont.continuousOn
    have hiW : IntegrableOn (fun x ↦ φ_ij i j x * kHessianOp k (W_j j) x) U_mid volume :=
      integrableOn_mul_of_tsupport_subset hU_mid_open hK_mid_comp hK_mid_sub_U
        (hφ_ij_c1 i hi j hj).continuous (hφ_ij_supp i hi j hj) hW_F_cont
    have hV_eq := setIntegral_measure_of_classical_eq hk1 hΩ_open hU_mid_open hU_mid_sub_Ω
      hK_mid_comp hK_mid_sub_U hTW (hV_phi_seq j) (hV_c2 j) (hV_adm j) (hφ_ij_supp i hi j hj)
    have hU_eq := setIntegral_measure_of_classical_eq hk1 hΩ_open hU_mid_open hU_mid_sub_Ω
      hK_mid_comp hK_mid_sub_U hTW (hU_phi_seq i) (hU_c2 i) (hU_adm i) (hφ_ij_supp i hi j hj)
    rw [hV_eq, hU_eq]
    have hle_diff :
        ∫ x in U_mid, φ_ij i j x * (kHessianOp k (V_seq j) x +
          kHessianOp k (fun y ↦ A * Ψ_δ y) x - kHessianOp k (U_seq i) x) ∂volume ≤
        ∫ x in U_mid, φ_ij i j x * (kHessianOp k (W_j j) x -
          kHessianOp k (U_seq i) x) ∂volume := by
      refine setIntegral_mono_on ?_ ?_ hU_mid_open.measurableSet hsuper
      · exact ((hiV.add hiA).sub hiU).congr_fun
          (fun x _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) hU_mid_open.measurableSet
      · exact (hiW.sub hiU).congr_fun
          (fun x _ ↦ by simp only [Pi.sub_apply]; ring) hU_mid_open.measurableSet
    have h1 : ∫ x in U_mid, φ_ij i j x * (kHessianOp k (V_seq j) x +
          kHessianOp k (fun y ↦ A * Ψ_δ y) x - kHessianOp k (U_seq i) x) ∂volume =
        ∫ x in U_mid, φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume +
          ∫ x in U_mid, φ_ij i j x * kHessianOp k (V_seq j) x ∂volume -
          ∫ x in U_mid, φ_ij i j x * kHessianOp k (U_seq i) x ∂volume := by
      have hsub_eq :
          (fun x ↦ φ_ij i j x * (kHessianOp k (V_seq j) x +
            kHessianOp k (fun y ↦ A * Ψ_δ y) x - kHessianOp k (U_seq i) x)) =
          (fun x ↦ (φ_ij i j x * kHessianOp k (V_seq j) x +
            φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x) -
            φ_ij i j x * kHessianOp k (U_seq i) x) := by
        ext x; ring
      have h_sub : ∫ x in U_mid, (φ_ij i j x * kHessianOp k (V_seq j) x +
            φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x) -
            φ_ij i j x * kHessianOp k (U_seq i) x ∂volume =
          (∫ x in U_mid, φ_ij i j x * kHessianOp k (V_seq j) x +
            φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume) -
            ∫ x in U_mid, φ_ij i j x * kHessianOp k (U_seq i) x ∂volume :=
        integral_sub (hiV.add hiA) hiU
      have h_add : ∫ x in U_mid, φ_ij i j x * kHessianOp k (V_seq j) x +
            φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume =
          ∫ x in U_mid, φ_ij i j x * kHessianOp k (V_seq j) x ∂volume +
            ∫ x in U_mid, φ_ij i j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume :=
        integral_add hiV hiA
      rw [hsub_eq, h_sub, h_add, add_comm]
    have h2 : ∫ x in U_mid, φ_ij i j x * (kHessianOp k (W_j j) x -
          kHessianOp k (U_seq i) x) ∂volume ≤ 0 := by
      simpa only [mul_sub] using hibp
    linarith [hle_diff.trans h2]
  have hstep_j : ∀ j ≥ J₀,
      ∫ x in U_mid, φ_lim_j j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume +
        ∫ x in Ω, φ_lim_j j x ∂(μOp (fun y ↦ (V_seq j y : EReal))) ≤
        ∫ x in Ω, φ_lim_j j x ∂(μOp U) := fun j hj ↦ by
    have hφ_unif_i : TendstoUniformlyOn (fun i ↦ φ_ij i j) (φ_lim_j j) atTop K_mid := by
      have h_eq : TendstoUniformlyOn (fun i x ↦ (max (W_j j x - U_seq i x) 0) ^ 2)
          (fun x ↦ (max (W_j j x - (U x).toReal) 0) ^ 2) atTop K_mid :=
        tendstoUniformlyOn_posSq_diff hK_mid_comp
          ((hV_c2 j).continuous.continuousOn.add
            (continuousOn_const.mul hΨδ_c_inf.continuous.continuousOn) |>.sub continuousOn_const)
          (hU_col_cont.mono hK_mid_sub_col) (hU_unif.mono hK_mid_sub_col)
      refine h_eq.congr_right (fun x hx ↦ ?_) |>.congr (Eventually.of_forall fun i x hx ↦ ?_)
      · simp only [φ_lim_j, hK_mid_sub_U hx, ↓reduceIte]
      · simp only [φ_ij, hK_mid_sub_U hx, ↓reduceIte]
    have hφ_ij_cont_ev : ∀ i, Continuous (if i ≥ I₀ then φ_ij i j else 0) := fun i ↦ by
      split_ifs with hi
      · exact (hφ_ij_c1 i hi j hj).continuous
      · exact continuous_zero
    have hφ_ij_supp_ev :
        ∀ i, tsupport (if i ≥ I₀ then φ_ij i j else 0) ⊆ K_mid := fun i ↦ by
      split_ifs with hi
      · exact hφ_ij_supp i hi j hj
      · simp [tsupport_zero]
    have hφ_unif_i_ev :
        TendstoUniformlyOn (fun i ↦ if i ≥ I₀ then φ_ij i j else 0)
          (φ_lim_j j) atTop K_mid := by
      rw [Metric.tendstoUniformlyOn_iff] at hφ_unif_i ⊢
      intro ε hε
      filter_upwards [hφ_unif_i ε hε, Filter.eventually_ge_atTop I₀] with i hi1 hi2 x hx
      simp only [hi2, ↓reduceIte]; exact hi1 x hx
    have hlim_A :
        Tendsto (fun i ↦ ∫ x in U_mid, (if i ≥ I₀ then φ_ij i j else 0) x *
            kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume)
          atTop
          (𝓝 (∫ x in U_mid,
            φ_lim_j j x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume)) :=
      tendsto_setIntegral_mul_of_tendstoUniformlyOn hU_mid_open hK_mid_comp hK_mid_sub_U
        hφ_ij_cont_ev (hφ_lim_j_cont j hj) hφ_ij_supp_ev (hφ_lim_j_supp j hj)
        hAΨ_F_cont hφ_unif_i_ev
    have hlim_V :
        Tendsto (fun i ↦ ∫ x in Ω, (if i ≥ I₀ then φ_ij i j else 0) x ∂
            (μOp (fun y ↦ (V_seq j y : EReal))))
          atTop (𝓝 (∫ x in Ω, φ_lim_j j x ∂(μOp (fun y ↦ (V_seq j y : EReal))))) :=
      tendsto_integral_of_tendstoUniformlyOn_vaguely hΩ_open hU_mid_open hU_mid_sub_Ω
        hK_mid_comp hK_mid_sub_U
        (fun _ K hK hKΩ ↦ hTW.measure_compact_lt_top (hV_phi_seq j) hK hKΩ)
        (tendstoVaguelyOn_const _ _) hφ_ij_cont_ev (hφ_lim_j_cont j hj)
        hφ_ij_supp_ev (hφ_lim_j_supp j hj) hφ_unif_i_ev
    have hlim_U :
        Tendsto (fun i ↦ ∫ x in Ω, (if i ≥ I₀ then φ_ij i j else 0) x ∂
            (μOp (fun y ↦ (U_seq i y : EReal))))
          atTop (𝓝 (∫ x in Ω, φ_lim_j j x ∂(μOp U))) :=
      tendsto_integral_of_tendstoUniformlyOn_vaguely hΩ_open hU_mid_open hU_mid_sub_Ω
        hK_mid_comp hK_mid_sub_U
        (fun i K hK hKΩ ↦ hTW.measure_compact_lt_top (hU_phi_seq i) hK hKΩ)
        hμU_vague hφ_ij_cont_ev (hφ_lim_j_cont j hj)
        hφ_ij_supp_ev (hφ_lim_j_supp j hj) hφ_unif_i_ev
    refine le_of_tendsto_of_tendsto' (hlim_A.add hlim_V) hlim_U fun i ↦ ?_
    by_cases hi : i ≥ I₀
    · simp only [hi, ↓reduceIte]; exact hstep_ij i hi j hj
    · simp only [hi, ↓reduceIte, Pi.zero_apply, zero_mul, integral_zero, add_zero, le_refl]
  have hstep_lim :
      ∫ x in U_mid, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume +
        ∫ x in Ω, φ x ∂(μOp V) ≤ ∫ x in Ω, φ x ∂(μOp U) := by
    have hφ_unif_j : TendstoUniformlyOn φ_lim_j φ atTop K_mid := by
      have h_eq : TendstoUniformlyOn
          (fun j x ↦ (max ((A * Ψ_δ x - 2 * σ - (U x).toReal) - (-V_seq j x)) 0) ^ 2)
          (fun x ↦ (max ((A * Ψ_δ x - 2 * σ - (U x).toReal) - (-(V x).toReal)) 0) ^ 2)
          atTop K_mid :=
        tendstoUniformlyOn_posSq_diff hK_mid_comp
          ((continuousOn_const.mul hΨδ_c_inf.continuous.continuousOn).sub continuousOn_const
            |>.sub (hU_col_cont.mono hK_mid_sub_col))
          (hV_col_cont.mono hK_mid_sub_col).neg
          ((hV_unif.mono hK_mid_sub_col).neg)
      refine h_eq.congr_right (fun x hx ↦ ?_) |>.congr (Eventually.of_forall fun j x hx ↦ ?_)
      · simp only [φ, hK_mid_sub_U hx, ↓reduceIte]
        congr 1
        ring_nf
      · simp only [φ_lim_j, W_j, hK_mid_sub_U hx, ↓reduceIte]
        congr 1
        ring_nf
    have hφ_lim_cont_ev : ∀ j, Continuous (if j ≥ J₀ then φ_lim_j j else 0) := fun j ↦ by
      split_ifs with hj
      · exact hφ_lim_j_cont j hj
      · exact continuous_zero
    have hφ_lim_supp_ev :
        ∀ j, tsupport (if j ≥ J₀ then φ_lim_j j else 0) ⊆ K_mid := fun j ↦ by
      split_ifs with hj
      · exact hφ_lim_j_supp j hj
      · simp [tsupport_zero]
    have hφ_unif_j_ev :
        TendstoUniformlyOn (fun j ↦ if j ≥ J₀ then φ_lim_j j else 0) φ atTop K_mid := by
      rw [Metric.tendstoUniformlyOn_iff] at hφ_unif_j ⊢
      intro ε hε
      filter_upwards [hφ_unif_j ε hε, Filter.eventually_ge_atTop J₀] with j hj1 hj2 x hx
      simp only [hj2, ↓reduceIte]; exact hj1 x hx
    have hlim_A :
        Tendsto (fun j ↦ ∫ x in U_mid, (if j ≥ J₀ then φ_lim_j j else 0) x *
            kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume)
          atTop (𝓝 (∫ x in U_mid, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume)) :=
      tendsto_setIntegral_mul_of_tendstoUniformlyOn hU_mid_open hK_mid_comp hK_mid_sub_U
        hφ_lim_cont_ev hφ_cont hφ_lim_supp_ev hφ_supp hAΨ_F_cont hφ_unif_j_ev
    have hlim_V :
        Tendsto (fun j ↦ ∫ x in Ω, (if j ≥ J₀ then φ_lim_j j else 0) x ∂
            (μOp (fun y ↦ (V_seq j y : EReal))))
          atTop (𝓝 (∫ x in Ω, φ x ∂(μOp V))) :=
      tendsto_integral_of_tendstoUniformlyOn_vaguely hΩ_open hU_mid_open hU_mid_sub_Ω
        hK_mid_comp hK_mid_sub_U
        (fun j K hK hKΩ ↦ hTW.measure_compact_lt_top (hV_phi_seq j) hK hKΩ)
        hμV_vague hφ_lim_cont_ev hφ_cont hφ_lim_supp_ev hφ_supp hφ_unif_j_ev
    have hlim_U :
        Tendsto (fun j ↦ ∫ x in Ω, (if j ≥ J₀ then φ_lim_j j else 0) x ∂(μOp U))
          atTop (𝓝 (∫ x in Ω, φ x ∂(μOp U))) :=
      tendsto_integral_of_tendstoUniformlyOn_vaguely hΩ_open hU_mid_open hU_mid_sub_Ω
        hK_mid_comp hK_mid_sub_U
        (fun _ K hK hKΩ ↦ hTW.measure_compact_lt_top hU_phi hK hKΩ)
        (tendstoVaguelyOn_const _ _) hφ_lim_cont_ev hφ_cont hφ_lim_supp_ev hφ_supp hφ_unif_j_ev
    refine le_of_tendsto_of_tendsto' (hlim_A.add hlim_V) hlim_U fun j ↦ ?_
    by_cases hj : j ≥ J₀
    · simp only [hj, ↓reduceIte]; exact hstep_j j hj
    · simp only [hj, ↓reduceIte, Pi.zero_apply, zero_mul, integral_zero, add_zero, le_refl]
  have hmeas_le : (μOp U).restrict Ω ≤ (μOp V).restrict Ω := by
    change (μOp (-(uSeq m))).restrict Ω ≤ (μOp (-vBar)).restrict Ω
    rw [hu_unp.2.2.2, hv_unp.2.2.2]
    exact hdom m
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ by
    dsimp only [φ]; split_ifs <;> positivity
  have hφ_int_V : Integrable φ ((μOp V).restrict Ω) := by
    obtain ⟨M0, hM0⟩ := hφ_cont.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hK_mid_comp fun x hx ↦
        hφ_supp (subset_tsupport _ hx))
    set C : ℝ := max M0 0
    refine ⟨hφ_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt :
        ∀ x : E, ‖φ x‖ₑ ≤ K_mid.indicator (fun _ ↦ ENNReal.ofReal C) x := fun x ↦ by
      by_cases hx : x ∈ K_mid
      · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hM0 x).trans (le_max_left _ _))
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_supp h),
          eNorm_zero]
    refine ((lintegral_mono_set (subset_univ Ω)).trans (lintegral_mono hpt)).trans_lt ?_
    rw [lintegral_indicator hK_mid_comp.measurableSet, setLIntegral_const, Measure.restrict_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hTW.measure_compact_lt_top hV_phi hK_mid_comp hK_mid_sub_Ω)
  have hint_le : ∫ x in Ω, φ x ∂(μOp U) ≤ ∫ x in Ω, φ x ∂(μOp V) :=
    integral_mono_measure hmeas_le (Eventually.of_forall hφ_nn) hφ_int_V
  have hAΨ_int_le :
      ∫ x in U_mid, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume ≤ 0 := by
    linarith
  have hx₀_Umid : x₀ ∈ U_mid := hK_mid_sub_U (hK_pos_sub_mid hx₀_Kpos)
  have hφ_x0_pos : 0 < φ x₀ := by
    simp only [φ, hx₀_Umid, ↓reduceIte]
    have hΨ_d := hAΨ_bound x₀ (subset_closure hx₀)
    have hΨ_abs : |A * Ψ_δ x₀ - A * Ψ x₀| < σ / 8 := by
      rw [← mul_sub, abs_mul, abs_of_pos hA_pos]; exact hΨ_d
    have harg : σ < (V x₀).toReal + A * Ψ_δ x₀ - 2 * σ - (U x₀).toReal := by
      linarith [(abs_lt.mp hΨ_abs).1, hG_x0]
    rw [max_eq_left (by linarith)]
    exact pow_pos (by linarith) 2
  have hF_x0_pos : 0 < kHessianOp k (fun y ↦ A * Ψ_δ y) x₀ := by
    rw [kHessianOp_def]
    have heq : euclidHessian (fun y ↦ A * Ψ_δ y) x₀ = A • euclidHessian Ψ_δ x₀ :=
      pv_hessian_const_mul isOpen_univ (hΨδ_c_inf.of_le (by norm_cast)).contDiffOn A
        (mem_univ x₀)
    rw [heq]
    exact ((hΨδ_adm x₀ (subset_closure hx₀)).smul hA_pos).2 k hk1 le_rfl
  set c₀ : ℝ := (φ x₀ * kHessianOp k (fun y ↦ A * Ψ_δ y) x₀) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hprod_cont : Continuous (fun x ↦ φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x) :=
    hφ_cont.mul hAΨ_F_cont
  have hnbhd : ∀ᶠ x in 𝓝 x₀,
      x ∈ U_mid ∧ c₀ ≤ φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x :=
    Filter.Eventually.and (hU_mid_open.mem_nhds hx₀_Umid)
      (hprod_cont.continuousAt.eventually
        (le_mem_nhds (half_lt_self (mul_pos hφ_x0_pos hF_x0_pos))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnbhd
  have hr_Umid : Metric.ball x₀ r ⊆ U_mid := fun x hx ↦ (hr_sub x hx).1
  have hr_ge : ∀ x ∈ Metric.ball x₀ r,
      c₀ ≤ φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x := fun x hx ↦ (hr_sub x hx).2
  have hi_A_all :
      IntegrableOn (fun x ↦ φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x) U_mid volume :=
    integrableOn_mul_of_tsupport_subset hU_mid_open hK_mid_comp hK_mid_sub_U
      hφ_cont hφ_supp hAΨ_F_cont.continuousOn
  have h_nn_U :
      ∀ x ∈ U_mid, 0 ≤ φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x := fun x hx ↦ by
    refine mul_nonneg (hφ_nn x) ?_
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp
      (hAΨ_adm x (subset_closure (hU_mid_sub_Ω hx)))).2 k hk1 le_rfl
  have h_ball_fin : volume (Metric.ball x₀ r) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have h_ball_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne' h_ball_fin.ne
  have h_c₀_le_ball :
      volume.real (Metric.ball x₀ r) * c₀ ≤
        ∫ x in Metric.ball x₀ r, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume := by
    have hconst :
        ∫ x in Metric.ball x₀ r, c₀ ∂volume = volume.real (Metric.ball x₀ r) * c₀ := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := h_ball_fin.ne))
      (hi_A_all.mono_set hr_Umid) isOpen_ball.measurableSet hr_ge
  have h_ball_le_U :
      ∫ x in Metric.ball x₀ r, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume ≤
        ∫ x in U_mid, φ x * kHessianOp k (fun y ↦ A * Ψ_δ y) x ∂volume :=
    setIntegral_mono_set hi_A_all
      ((ae_restrict_iff' hU_mid_open.measurableSet).mpr (Eventually.of_forall h_nn_U))
      (Eventually.of_forall hr_Umid)
  linarith [mul_pos h_ball_pos hc₀_pos]

end CollarBarrierComparison

/-! ### 3. Proof of `trudingerWang_boundaryCollarContinuity` -/

section BoundaryCollarTheorem

/-- Dimension-shifted proof of `trudingerWang_boundaryCollarContinuity` in dimension `n + 1`. -/
theorem trudingerWang_boundaryCollarContinuity_aux {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μOp : (EuclideanSpace ℝ (Fin (n + 1)) → EReal) →
      Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {νBar : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n₁ : ℕ⦄, m ≤ n₁ → ∀ x ∈ Ω, uSeq m x ≤ uSeq n₁ x) :
    ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω uSeq) := by
  obtain ⟨vBar, hvBar⟩ := hνBar_sol
  have hv_unp := (isKHessianDirichletSol_iff ..).mp hvBar
  obtain ⟨V_bar, hV_open, hfr_sub, hvBar_fin_cl, hvBar_cont_cl, hvBar_fr_zero⟩ :=
    (continuousNearBoundaryZero_iff Ω vBar).mp hv_unp.2.2.1
  have hvBar_fin : ∀ x ∈ V_bar ∩ Ω, vBar x ≠ ⊥ ∧ vBar x ≠ ⊤ := fun x hx ↦
    hvBar_fin_cl x ⟨hx.1, subset_closure hx.2⟩
  have hvBar_cont : ContinuousOn (fun x ↦ (vBar x).toReal) (V_bar ∩ Ω) := by
    refine (EReal.continuousOn_toReal.comp (hvBar_cont_cl.mono (inter_subset_inter_right V_bar
      subset_closure)) ?_).congr (fun _ _ ↦ rfl)
    intro x hx hbot_or_top
    rcases hbot_or_top with hbot | htop
    · exact (hvBar_fin x hx).1 hbot
    · exact (hvBar_fin x hx).2 htop
  obtain ⟨W₀, Ψ, _, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨c₁, A, hc₁_pos, hA_pos, hcol_sub, hbound⟩ :=
    collar_sol_le_vBar_add_barrier hk1 hkN hΩ hV_open hfr_sub hW₀_sub hΨ_c2 hΨ_neg hΨ_zero
      hΨ_adm hTW hνBar hvBar hvBar_fin hvBar_cont hdom hsol
  have hcol_cont := continuousOn_monotoneEnvelopeOn_collar hk1 hkN hΩ hV_open hTW hνBar hvBar
    hvBar_fin hvBar_cont (fun m₁ m₂ hm x hx ↦ hmono hm x hx) hdom hsol
  let V_col : Set (EuclideanSpace ℝ (Fin (n + 1))) := V_bar ∩ {x | -c₁ < Ψ x}
  let w : EuclideanSpace ℝ (Fin (n + 1)) → EReal := monotoneEnvelopeOn Ω uSeq
  have hV_col_open : IsOpen V_col := hV_open.inter (isOpen_lt continuous_const hΨ_c2.continuous)
  have hfr_col_sub : frontier Ω ⊆ V_col := fun x hx ↦
    ⟨hfr_sub hx, by change -c₁ < Ψ x; rw [hΨ_zero x hx]; linarith⟩
  refine (continuousNearBoundaryZero_iff Ω w).mpr ⟨V_col, hV_col_open, hfr_col_sub, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hcol_cont.1 x ⟨hx.1.1, hxΩ⟩
    · dsimp only [w]
      rw [monotoneEnvelopeOn_of_notMem hxΩ]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hcont_VO :=
        hcol_cont.2.2.continuousAt ((hV_open.inter hΩ.isOpen).mem_nhds ⟨hx.1.1, hxΩ⟩)
      exact hcont_VO.continuousWithinAt
    · have hfr : x ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx.2, hxΩ⟩
      have hwx : w x = 0 := by
        dsimp only [w]; rw [monotoneEnvelopeOn_of_notMem hxΩ]
      have h_upper_lim :
          Tendsto (fun y ↦ ((vBar y).toReal + A * (-Ψ y) : EReal))
            (𝓝[V_col ∩ closure Ω] x) (𝓝 0) := by
        have hv_toReal_cl : ContinuousOn (fun y ↦ (vBar y).toReal) (V_bar ∩ closure Ω) := by
          refine (EReal.continuousOn_toReal.comp hvBar_cont_cl ?_).congr (fun _ _ ↦ rfl)
          intro y hy hbot_or_top
          rcases hbot_or_top with hbot | htop
          · exact (hvBar_fin_cl y hy).1 hbot
          · exact (hvBar_fin_cl y hy).2 htop
        have hv_x_zero : (vBar x).toReal = 0 := by rw [hvBar_fr_zero x hfr, EReal.toReal_zero]
        have hg_cont : ContinuousWithinAt (fun y ↦ (vBar y).toReal + A * (-Ψ y))
            (V_col ∩ closure Ω) x :=
          ((hv_toReal_cl x ⟨hx.1.1, hx.2⟩).mono
            (inter_subset_inter_left _ inter_subset_left)).add
            ((continuous_const.mul hΨ_c2.continuous.neg).continuousWithinAt)
        have hg_zero : (vBar x).toReal + -(A * Ψ x) = 0 := by
          rw [hv_x_zero, hΨ_zero x hfr]; ring
        have hg_tend : Tendsto (fun y ↦ (vBar y).toReal + A * (-Ψ y))
            (𝓝[V_col ∩ closure Ω] x) (𝓝 0) := by
          simpa [hg_zero, mul_neg] using hg_cont.tendsto
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp hg_tend
      have h_upper_max :
          Tendsto (fun y ↦ max (0 : EReal) (((vBar y).toReal + A * (-Ψ y) : ℝ) : EReal))
            (𝓝[V_col ∩ closure Ω] x) (𝓝 0) := by
        have h_max := (tendsto_const_nhds (x := (0 : EReal))).max h_upper_lim
        rw [max_self] at h_max
        exact h_max
      have h_lo_ev : (fun _ ↦ (0 : EReal)) ≤ᶠ[𝓝[V_col ∩ closure Ω] x] w := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        by_cases hyΩ : y ∈ Ω
        · dsimp only [w]
          rw [monotoneEnvelopeOn_of_mem hyΩ]
          exact ((isKHessianDirichletSol_iff ..).mp (hsol 0)).1 y hyΩ |>.trans
            (le_iSup (fun m ↦ uSeq m y) 0)
        · dsimp only [w]
          rw [monotoneEnvelopeOn_of_notMem hyΩ]
      have h_hi_ev :
          w ≤ᶠ[𝓝[V_col ∩ closure Ω] x]
            fun y ↦ max (0 : EReal) (((vBar y).toReal + A * (-Ψ y) : ℝ) : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        by_cases hyΩ : y ∈ Ω
        · dsimp only [w]
          rw [monotoneEnvelopeOn_of_mem hyΩ]
          refine le_trans (iSup_le fun m ↦ ?_) (le_max_right 0 _)
          have hm_fin := (continuousOn_of_collar_sol hk1 hkN hΩ hV_open hTW hνBar hvBar
            hvBar_fin hvBar_cont hdom hsol m).1 y ⟨hy.1.1, hyΩ⟩
          rw [← EReal.coe_toReal hm_fin.2 hm_fin.1, EReal.coe_le_coe_iff]
          exact hbound m y hyΩ hy.1.2
        · dsimp only [w]
          rw [monotoneEnvelopeOn_of_notMem hyΩ]
          exact le_max_left 0 _
      change Tendsto w (𝓝[V_col ∩ closure Ω] x) (𝓝 (w x))
      rw [hwx]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h_upper_max h_lo_ev h_hi_ev
  · intro x hx
    dsimp only [w]
    exact monotoneEnvelopeOn_of_notMem
      (fun h ↦ by rw [frontier, hΩ.isOpen.interior_eq] at hx; exact hx.2 h)

/-- **Trudinger–Wang Uniform Boundary Collar Continuity Theorem**:
complete proof (under standard Lean axioms) for all dimensions `N` (`1 ≤ k ≤ N`). -/
theorem trudingerWang_boundaryCollarContinuity_proof
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (_hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤) :
    ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω uSeq) := by
  cases N with
  | zero => omega
  | succ n =>
    exact trudingerWang_boundaryCollarContinuity_aux hk1 hkN hΩ hTW hνBar hνBar_sol hdom hsol
      hmono

end BoundaryCollarTheorem

end TauCeti.PDE

end
