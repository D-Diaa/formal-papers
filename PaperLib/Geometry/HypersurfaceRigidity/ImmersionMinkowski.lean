module

public import PaperLib.Geometry.HypersurfaceRigidity.ImmersionPartition

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Minkowski Integral Identity and Weak Ruh–Vilms Formula on `C^2` Oriented Immersions

Proves the `C^2`-regularity First Minkowski integral identity and the weak Ruh–Vilms Laplacian
identity for the Gauss map of constant-mean-curvature immersions in `ℝ^{n+1}`:
1. `C^1` curl-swap integration by parts (`integral_inner_fderiv_comm`,
   `setIntegral_inner_fderiv_comm_on`, and their `ℝ^{n+1}` specializations
   `integral_inner_fderiv_comm_of_hasCompactSupport`, `setIntegral_inner_fderiv_comm_on_chart`)
   via finite-difference quotients and dominated convergence, avoiding any `C^3` elliptic
   regularity assumptions on `ι`.
2. Dual-frame curvature trace formulas (`inner_chartDualFrame_chartDualFrame`,
   `dual_frame_traces_of_hasImmersionCurvature`, `tsupport_immersionGrad_subset`).
3. Local and global First Minkowski integral identity (`chart_first_minkowski_identity`,
   `integral_first_minkowski_immersion`) and local weak Ruh–Vilms formula
   (`chart_weak_ruh_vilms_cmc`) under constant mean curvature `H ≡ c`.

## Main declarations

* `HypersurfaceRigidity.integral_inner_fderiv_comm`,
  `HypersurfaceRigidity.setIntegral_inner_fderiv_comm_on`,
  `HypersurfaceRigidity.integral_inner_fderiv_comm_of_hasCompactSupport`,
  `HypersurfaceRigidity.setIntegral_inner_fderiv_comm_on_chart`:
  `C^1` directional-derivative curl-swap on `ℝ^n` and on open charts with values in any real
  inner product space (and specialized to `ℝ^{n+1}`).
* `HypersurfaceRigidity.dual_frame_traces_of_hasImmersionCurvature`,
  `HypersurfaceRigidity.tsupport_immersionGrad_subset`:
  dual-frame trace expressions for `H` and `A2` and support containment of `immersionGrad`.
* `HypersurfaceRigidity.chart_first_minkowski_identity`,
  `HypersurfaceRigidity.integral_first_minkowski_immersion`,
  `HypersurfaceRigidity.chart_weak_ruh_vilms_cmc`:
  First Minkowski integral identities and weak Ruh–Vilms Gauss-map formula for CMC immersions.
-/

public section

namespace HypersurfaceRigidity

open Filter MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: `C^1` Curl-Swap Integration by Parts via Finite Differences -/

private lemma integrable_finset_sum_mink {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_mink s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Continuous functions on an open chart `U` that vanish outside `tsupport ψ₀ ⊆ U` for a compactly
supported `ψ₀` are integrable on `U`. -/
theorem integrableOn_of_vanish_outside_tsupport {n : ℕ} {U : Set Euc[n]} (hU : IsOpen U)
    {ψ₀ g : Euc[n] → ℝ} (hψ₀c : HasCompactSupport ψ₀) (hψ₀U : tsupport ψ₀ ⊆ U)
    (hg_cont : ContinuousOn g U) (hzero : ∀ u ∈ U, u ∉ tsupport ψ₀ → g u = 0) :
    IntegrableOn g U volume := by
  classical
  let gU : Euc[n] → ℝ := fun u ↦ if u ∈ U then g u else 0
  have hgU_cont : Continuous gU := continuous_iff_continuousAt.mpr fun u ↦ by
    by_cases huU : u ∈ U
    · have hev : g =ᶠ[𝓝 u] gU := by filter_upwards [hU.mem_nhds huU] with z hz; simp [gU, hz]
      exact (hg_cont.continuousAt (hU.mem_nhds huU)).congr hev
    · have hut : u ∉ tsupport ψ₀ := fun h ↦ huU (hψ₀U h)
      have hev : (fun _ : Euc[n] ↦ (0 : ℝ)) =ᶠ[𝓝 u] gU := by
        filter_upwards [(isClosed_tsupport ψ₀).isOpen_compl.mem_nhds hut] with z hz
        by_cases hzU : z ∈ U
        · simp [gU, hzU, hzero z hzU hz]
        · simp [gU, hzU]
      exact continuousAt_const.congr hev
  have hgU_supp : Function.support gU ⊆ tsupport ψ₀ := fun u hu_s ↦ by
    by_contra hut
    apply hu_s
    by_cases huU : u ∈ U
    · simp [gU, huU, hzero u huU hut]
    · simp [gU, huU]
  have hgU_cpt : HasCompactSupport gU :=
    HasCompactSupport.of_support_subset_isCompact hψ₀c.isCompact hgU_supp
  exact (hgU_cont.integrable_of_hasCompactSupport hgU_cpt).integrableOn.congr_fun
    (fun u hu ↦ by simp [gU, hu]) hU.measurableSet

private lemma integral_inner_fderiv_diffQuot_eq {n : ℕ}
    {W ν : Euc[n] → Euc[n + 1]} (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (hν : ContDiff ℝ 1 ν) (v w : Euc[n]) (t : ℝ) :
    ∫ x, inner ℝ (fderiv ℝ W x v) (t⁻¹ • (ν (x + t • w) - ν x)) =
      ∫ x, inner ℝ ((-t)⁻¹ • (W (x + (-t) • w) - W x)) (fderiv ℝ ν x v) := by
  let Δν : Euc[n] → Euc[n + 1] := fun x ↦ t⁻¹ • (ν (x + t • w) - ν x)
  have hshift_cd : ContDiff ℝ 1 (fun x : Euc[n] ↦ ν (x + t • w)) :=
    hν.comp (contDiff_id.add contDiff_const)
  have hΔν_cd : ContDiff ℝ 1 Δν := (hshift_cd.sub hν).const_smul t⁻¹
  have hΔν_fd : ∀ x : Euc[n],
      fderiv ℝ Δν x v = t⁻¹ • (fderiv ℝ ν (x + t • w) v - fderiv ℝ ν x v) := fun x ↦ by
    have hd1 : HasFDerivAt (fun y ↦ ν (y + t • w)) (fderiv ℝ ν (x + t • w)) x :=
      ((hν.differentiable one_ne_zero (x + t • w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (t • w))).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hd2 : HasFDerivAt ν (fderiv ℝ ν x) x := (hν.differentiable one_ne_zero x).hasFDerivAt
    have hd := ((hd1.sub hd2).const_smul t⁻¹).fderiv
    exact congrArg (fun L : Euc[n] →L[ℝ] Euc[n + 1] ↦ L v) hd
  have hcs_left : ∀ F G : Euc[n] → Euc[n + 1], HasCompactSupport F →
      HasCompactSupport (fun x ↦ inner ℝ (F x) (G x)) := fun F G hF ↦
    hF.mono fun x hx h0 ↦ hx (by simp [h0])
  have hW_v_cont : Continuous (fun x ↦ fderiv ℝ W x v) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΔν_v_cont : Continuous (fun x ↦ fderiv ℝ Δν x v) :=
    (hΔν_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint1 : Integrable (fun x ↦ (innerSL ℝ) (fderiv ℝ W x v) (Δν x)) volume :=
    (hW_v_cont.inner hΔν_cd.continuous).integrable_of_hasCompactSupport
      (hcs_left _ _ (hWc.fderiv_apply (𝕜 := ℝ) v))
  have hint2 : Integrable (fun x ↦ (innerSL ℝ) (W x) (fderiv ℝ Δν x v)) volume :=
    (hW.continuous.inner hΔν_v_cont).integrable_of_hasCompactSupport (hcs_left _ _ hWc)
  have hint3 : Integrable (fun x ↦ (innerSL ℝ) (W x) (Δν x)) volume :=
    (hW.continuous.inner hΔν_cd.continuous).integrable_of_hasCompactSupport (hcs_left _ _ hWc)
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (f := W) (g := Δν) (v := v) hint1 hint2 hint3
    (fun x _ ↦ hW.differentiable one_ne_zero x)
    (fun x _ ↦ hΔν_cd.differentiable one_ne_zero x)
  change ∫ x, inner ℝ (W x) (fderiv ℝ Δν x v) =
    -∫ x, inner ℝ (fderiv ℝ W x v) (Δν x) at hibp
  have hlin : ∫ x, inner ℝ (fderiv ℝ W x v) (Δν x) =
      -∫ x, inner ℝ (W x) (fderiv ℝ Δν x v) := by linarith
  change ∫ x, inner ℝ (fderiv ℝ W x v) (Δν x) = _
  rw [hlin]
  let g₁ : Euc[n] → ℝ := fun x ↦ t⁻¹ * inner ℝ (W x) (fderiv ℝ ν (x + t • w) v)
  let g₂ : Euc[n] → ℝ := fun x ↦ t⁻¹ * inner ℝ (W x) (fderiv ℝ ν x v)
  let g₁_sub : Euc[n] → ℝ := fun x ↦ t⁻¹ * inner ℝ (W (x - t • w)) (fderiv ℝ ν x v)
  have hν_v_cont : Continuous (fun x ↦ fderiv ℝ ν x v) :=
    (hν.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg₁_int : Integrable g₁ volume :=
    (continuous_const.mul (hW.continuous.inner
      (hν_v_cont.comp (continuous_id.add continuous_const)))).integrable_of_hasCompactSupport
      (hWc.mono fun x hx h0 ↦ hx (by simp [g₁, h0]))
  have hg₂_int : Integrable g₂ volume :=
    (continuous_const.mul (hW.continuous.inner hν_v_cont)).integrable_of_hasCompactSupport
      (hWc.mono fun x hx h0 ↦ hx (by simp [g₂, h0]))
  have hg₁_sub_int : Integrable g₁_sub volume := by
    have hcpt_sh : HasCompactSupport (fun x ↦ W (x - t • w)) :=
      hWc.comp_homeomorph (Homeomorph.subRight (t • w))
    exact (continuous_const.mul ((hW.continuous.comp
      (continuous_id.sub continuous_const)).inner hν_v_cont)).integrable_of_hasCompactSupport
      (hcpt_sh.mono fun x hx h0 ↦ hx (by simp [g₁_sub, h0]))
  have hexp : (fun x ↦ inner ℝ (W x) (fderiv ℝ Δν x v)) = fun x ↦ g₁ x - g₂ x := by
    ext x
    rw [hΔν_fd x, real_inner_smul_right, inner_sub_right]
    dsimp only [g₁, g₂]
    ring
  have hsh : ∫ x, g₁ x = ∫ x, g₁_sub x := by
    have heq : (fun x ↦ g₁_sub (x + t • w)) = g₁ := by
      ext x; dsimp only [g₁_sub, g₁]; rw [add_sub_cancel_right]
    rw [← heq, integral_add_right_eq_self g₁_sub (t • w)]
  rw [hexp, integral_sub hg₁_int hg₂_int, hsh, ← neg_sub, ← integral_sub hg₂_int hg₁_sub_int,
    neg_neg]
  have hfn : (fun x ↦ g₂ x - g₁_sub x) =
      fun x ↦ inner ℝ ((-t)⁻¹ • (W (x + (-t) • w) - W x)) (fderiv ℝ ν x v) := by
    ext x
    have harg : x + (-t) • w = x - t • w := by rw [neg_smul t w, ← sub_eq_add_neg]
    dsimp only [g₂, g₁_sub]
    rw [harg, inv_neg, neg_smul t⁻¹ (W (x - t • w) - W x), inner_neg_left, real_inner_smul_left,
      inner_sub_left]
    ring
  rw [hfn]

/-- Exchanging differentiation directions leaves `∫ ⟨∂_v W, ∂_w ν⟩` invariant for any `W ∈ C_c^1`
and `ν ∈ C^1` on `ℝ^n` (proved via finite differences without `C^2` regularity). -/
theorem integral_inner_fderiv_comm_of_hasCompactSupport {n : ℕ}
    {W ν : Euc[n] → Euc[n + 1]} (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (hν : ContDiff ℝ 1 ν) (v w : Euc[n]) :
    ∫ x, inner ℝ (fderiv ℝ W x v) (fderiv ℝ ν x w) =
      ∫ x, inner ℝ (fderiv ℝ W x w) (fderiv ℝ ν x v) := by
  let step : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hstep_pos : ∀ m, 0 < step m := fun m ↦ inv_pos.mpr (by positivity)
  have hstep_le : ∀ m, step m ≤ 1 := fun m ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hstep_zero : Tendsto step atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hstep_ne : Tendsto step atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hstep_zero, Eventually.of_forall fun m ↦ (hstep_pos m).ne'⟩
  have hneg_ne : Tendsto (fun m ↦ -step m) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨neg_zero (G := ℝ) ▸ hstep_zero.neg,
      Eventually.of_forall fun m ↦ neg_ne_zero.mpr (hstep_pos m).ne'⟩
  let Δν : ℕ → Euc[n] → Euc[n + 1] := fun m x ↦ (step m)⁻¹ • (ν (x + step m • w) - ν x)
  let ΔW : ℕ → Euc[n] → Euc[n + 1] := fun m x ↦ (-step m)⁻¹ • (W (x + (-step m) • w) - W x)
  have hident : ∀ m : ℕ,
      ∫ x, inner ℝ (fderiv ℝ W x v) (Δν m x) =
        ∫ x, inner ℝ (ΔW m x) (fderiv ℝ ν x v) := fun m ↦
    integral_inner_fderiv_diffQuot_eq hW hWc hν v w (step m)
  rcases hWc.isCompact.isBounded.subset_closedBall_lt 0 (0 : Euc[n]) with ⟨R, hR_pos, hWR⟩
  let R₁ := R + ‖w‖
  let R₂ := R + 2 * ‖w‖
  let B₁ : Set Euc[n] := closedBall 0 R₁
  let B₂ : Set Euc[n] := closedBall 0 R₂
  have hW_fd_cont : Continuous (fun x ↦ ‖fderiv ℝ W x‖) :=
    (hW.continuous_fderiv one_ne_zero).norm
  have hν_fd_cont : Continuous (fun x ↦ ‖fderiv ℝ ν x‖) :=
    (hν.continuous_fderiv one_ne_zero).norm
  rcases hW_fd_cont.bddAbove_range_of_hasCompactSupport (hWc.fderiv ℝ).norm with ⟨M_W0, hMW0⟩
  let M_W := max 0 M_W0
  have hMW_nn : 0 ≤ M_W := le_max_left 0 M_W0
  have hMW : ∀ x : Euc[n], ‖fderiv ℝ W x‖ ≤ M_W := fun x ↦
    (hMW0 (mem_range_self x)).trans (le_max_right 0 M_W0)
  rcases isCompact_closedBall (x := (0 : Euc[n])) (r := R₂) |>.bddAbove_image
      hν_fd_cont.continuousOn with ⟨M_ν0, hMν0⟩
  let M_ν := max 0 M_ν0
  have hMν_nn : 0 ≤ M_ν := le_max_left 0 M_ν0
  have hMν : ∀ x ∈ B₂, ‖fderiv ℝ ν x‖ ≤ M_ν := fun x hx ↦
    (hMν0 (mem_image_of_mem _ hx)).trans (le_max_right 0 M_ν0)
  have hB₁_sub_B₂ : B₁ ⊆ B₂ :=
    closedBall_subset_closedBall (by dsimp [R₁, R₂]; linarith [norm_nonneg w])
  have hshift_mem_B₂ : ∀ x ∈ B₁, ∀ t : ℝ, |t| ≤ 1 → x + t • w ∈ B₂ := fun x hx t ht ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖x + t • w‖ ≤ ‖x‖ + ‖t • w‖ := norm_add_le _ _
      _ = ‖x‖ + |t| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R₁ + 1 * ‖w‖ := by nlinarith [norm_nonneg w]
      _ = R₂ := by dsimp [R₁, R₂]; ring
  have hmvt_ν : ∀ m : ℕ, ∀ x ∈ B₁, ‖Δν m x‖ ≤ M_ν * ‖w‖ := fun m x hx ↦ by
    have ht0 : 0 < step m := hstep_pos m
    have htle : |step m| ≤ 1 := by rw [abs_of_pos ht0]; exact hstep_le m
    have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hν.differentiable one_ne_zero z) hMν (convex_closedBall 0 R₂)
      (hB₁_sub_B₂ hx) (hshift_mem_B₂ x hx (step m) htle)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hsub
    dsimp [Δν]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
    calc (step m)⁻¹ * ‖ν (x + step m • w) - ν x‖
        ≤ (step m)⁻¹ * (M_ν * (step m * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      _ = M_ν * ‖w‖ := by field_simp [ht0.ne']
  have hmvt_W : ∀ m : ℕ, ∀ x ∈ B₁, ‖ΔW m x‖ ≤ M_W * ‖w‖ := fun m x hx ↦ by
    have ht0 : 0 < step m := hstep_pos m
    have htle : |-step m| ≤ 1 := by rw [abs_neg, abs_of_pos ht0]; exact hstep_le m
    have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hW.differentiable one_ne_zero z) (fun z _ ↦ hMW z) (convex_closedBall 0 R₂)
      (hB₁_sub_B₂ hx) (hshift_mem_B₂ x hx (-step m) htle)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0] at hsub
    dsimp [ΔW]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos ht0]
    calc (step m)⁻¹ * ‖W (x + -step m • w) - W x‖
        ≤ (step m)⁻¹ * (M_W * (step m * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      _ = M_W * ‖w‖ := by field_simp [ht0.ne']
  let C₀ : ℝ := M_W * M_ν * ‖v‖ * ‖w‖
  let bnd : Euc[n] → ℝ := B₁.indicator (fun _ ↦ C₀)
  have hbnd_int : Integrable bnd volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hlhs_bnd : ∀ m : ℕ, ∀ᵐ x ∂volume, ‖inner ℝ (fderiv ℝ W x v) (Δν m x)‖ ≤ bnd x :=
    fun m ↦ Eventually.of_forall fun x ↦ by
      by_cases hxB₁ : x ∈ B₁
      · rw [Real.norm_eq_abs, show bnd x = C₀ from indicator_of_mem hxB₁ _]
        calc |inner ℝ (fderiv ℝ W x v) (Δν m x)|
            ≤ ‖fderiv ℝ W x v‖ * ‖Δν m x‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_W * ‖v‖) * (M_ν * ‖w‖) :=
              mul_le_mul ((ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right (hMW x) (norm_nonneg v)))
                (hmvt_ν m x hxB₁) (norm_nonneg _) (mul_nonneg hMW_nn (norm_nonneg v))
          _ = C₀ := by dsimp [C₀]; ring
      · have hxts : x ∉ tsupport W := fun h ↦
          hxB₁ (closedBall_subset_closedBall
            (by dsimp [R₁]; linarith [norm_nonneg w]) (hWR h))
        rw [fderiv_of_notMem_tsupport ℝ hxts, zero_apply, inner_zero_left, norm_zero,
          show bnd x = 0 from indicator_of_notMem hxB₁ _]
  have hrhs_bnd : ∀ m : ℕ, ∀ᵐ x ∂volume, ‖inner ℝ (ΔW m x) (fderiv ℝ ν x v)‖ ≤ bnd x :=
    fun m ↦ Eventually.of_forall fun x ↦ by
      by_cases hxB₁ : x ∈ B₁
      · rw [Real.norm_eq_abs, show bnd x = C₀ from indicator_of_mem hxB₁ _]
        calc |inner ℝ (ΔW m x) (fderiv ℝ ν x v)|
            ≤ ‖ΔW m x‖ * ‖fderiv ℝ ν x v‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_W * ‖w‖) * (M_ν * ‖v‖) :=
              mul_le_mul (hmvt_W m x hxB₁)
                ((ContinuousLinearMap.le_opNorm _ v).trans
                  (mul_le_mul_of_nonneg_right (hMν x (hB₁_sub_B₂ hxB₁)) (norm_nonneg v)))
                (norm_nonneg _) (mul_nonneg hMW_nn (norm_nonneg w))
          _ = C₀ := by dsimp [C₀]; ring
      · have hnorm_gt : R₁ < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hxB₁)
        have hxts : x ∉ tsupport W := fun h ↦ by
          have hle := mem_closedBall_zero_iff.mp (hWR h)
          dsimp [R₁] at hnorm_gt
          linarith [norm_nonneg w]
        have hxsh_ts : x + (-step m) • w ∉ tsupport W := fun h ↦ by
          have hle := mem_closedBall_zero_iff.mp (hWR h)
          have htri : ‖x‖ ≤ ‖step m • w‖ + ‖x - step m • w‖ := norm_le_insert' x (step m • w)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hstep_pos m), sub_eq_add_neg,
            ← neg_smul (step m) w] at htri
          have hsw : step m * ‖w‖ ≤ ‖w‖ := by nlinarith [hstep_le m, norm_nonneg w]
          dsimp [R₁] at hnorm_gt
          linarith
        have hΔ0 : ΔW m x = 0 := by
          dsimp [ΔW]
          rw [image_eq_zero_of_notMem_tsupport hxsh_ts, image_eq_zero_of_notMem_tsupport hxts,
            sub_zero, smul_zero]
        rw [hΔ0, inner_zero_left, norm_zero, show bnd x = 0 from indicator_of_notMem hxB₁ _]
  have hW_v_c : Continuous (fun x ↦ fderiv ℝ W x v) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hν_v_c : Continuous (fun x ↦ fderiv ℝ ν x v) :=
    (hν.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hW_c : Continuous W := hW.continuous
  have hν_c : Continuous ν := hν.continuous
  have hlhs_meas : ∀ m : ℕ,
      AEStronglyMeasurable (fun x ↦ inner ℝ (fderiv ℝ W x v) (Δν m x)) volume := fun m ↦ by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [Δν]
    fun_prop
  have hrhs_meas : ∀ m : ℕ,
      AEStronglyMeasurable (fun x ↦ inner ℝ (ΔW m x) (fderiv ℝ ν x v)) volume := fun m ↦ by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [ΔW]
    fun_prop
  have hlhs_lim : Tendsto (fun m ↦ ∫ x, inner ℝ (fderiv ℝ W x v) (Δν m x)) atTop
      (𝓝 (∫ x, inner ℝ (fderiv ℝ W x v) (fderiv ℝ ν x w))) :=
    tendsto_integral_of_dominated_convergence bnd hlhs_meas hbnd_int hlhs_bnd
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.inner (𝕜 := ℝ)
        ((hasLineDerivAt_iff_tendsto_slope_zero.mp
          ((hν.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt w)).comp hstep_ne))
  have hrhs_lim : Tendsto (fun m ↦ ∫ x, inner ℝ (ΔW m x) (fderiv ℝ ν x v)) atTop
      (𝓝 (∫ x, inner ℝ (fderiv ℝ W x w) (fderiv ℝ ν x v))) :=
    tendsto_integral_of_dominated_convergence bnd hrhs_meas hbnd_int hrhs_bnd
      (Eventually.of_forall fun x ↦ ((hasLineDerivAt_iff_tendsto_slope_zero.mp
        ((hW.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt w)).comp hneg_ne).inner
        (𝕜 := ℝ) tendsto_const_nhds)
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun m ↦ (hident m).symm)

/-- Local chart version of `C^1` curl-swap: if `W ∈ C_c^1(U)` and `ν ∈ C^1(U)` on open `U ⊆ ℝ^n`,
then `∫_U ⟨∂_v W, ∂_w ν⟩ = ∫_U ⟨∂_w W, ∂_v ν⟩`. -/
theorem setIntegral_inner_fderiv_comm_on_chart {n : ℕ} {U : Set Euc[n]} (hU : IsOpen U)
    {W ν : Euc[n] → Euc[n + 1]} (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (hWU : tsupport W ⊆ U) (hν : ContDiffOn ℝ 1 ν U) (v w : Euc[n]) :
    ∫ x in U, inner ℝ (fderiv ℝ W x v) (fderiv ℝ ν x w) =
      ∫ x in U, inner ℝ (fderiv ℝ W x w) (fderiv ℝ ν x v) := by
  rcases hWc.isCompact.exists_contDiff_cutoff_eventuallyEq_one hU hWU with
    ⟨χ, hχ, -, hχ1, -, hχU⟩
  let ν₁ : Euc[n] → Euc[n + 1] := fun x ↦ χ x • ν x
  have hν₁ : ContDiff ℝ 1 ν₁ :=
    hν.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU
  have heq : ∀ (a b : Euc[n]) (x : Euc[n]),
      inner ℝ (fderiv ℝ W x a) (fderiv ℝ ν₁ x b) =
        inner ℝ (fderiv ℝ W x a) (fderiv ℝ ν x b) := fun a b x ↦ by
    by_cases hx : x ∈ tsupport W
    · have hev : ν₁ =ᶠ[𝓝 x] ν := by
        filter_upwards [hχ1 x hx] with y hy
        simp [ν₁, hy]
      rw [hev.fderiv_eq]
    · rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, inner_zero_left, inner_zero_left]
  have hcompl : ∀ (a b : Euc[n]), ∀ x ∉ U,
      inner ℝ (fderiv ℝ W x a) (fderiv ℝ ν x b) = 0 := fun a b x hxU ↦ by
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hxU (hWU h)), zero_apply, inner_zero_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hcompl v w),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hcompl w v)]
  simp_rw [← heq]
  exact integral_inner_fderiv_comm_of_hasCompactSupport hW hWc hν₁ v w

/-! ### Section 2: Dual-Frame Curvature Traces and Support-Gradient Identities -/

private lemma inner_normal_fderiv_normal_eq_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (hN_norm : ∀ p, ‖N p‖ = 1)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) (i : Fin n) :
    inner ℝ (N (φ u)) (fderiv ℝ (N ∘ φ) u e[i]) = 0 := by
  have hN_diff : DifferentiableAt ℝ (N ∘ φ) u :=
    (hchart.2.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt one_ne_zero
  let γ : ℝ → Euc[n] := fun t ↦ u + t • e[i]
  have hγ0 : HasDerivAt γ e[i] 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add u).congr_deriv (one_smul _ _)
  have hγ_u : γ 0 = u := by simp [γ]
  have hd : HasDerivAt ((N ∘ φ) ∘ γ) (fderiv ℝ (N ∘ φ) u e[i]) 0 :=
    ((hγ_u.symm ▸ hN_diff.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
  have hprod := hd.inner ℝ hd
  have hev : ∀ t : ℝ, inner ℝ (((N ∘ φ) ∘ γ) t) (((N ∘ φ) ∘ γ) t) = 1 := fun t ↦ by
    dsimp [Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, hN_norm (φ (γ t)), one_pow]
  have h0 := hprod.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hev))
  dsimp only [Function.comp_apply] at h0 ⊢
  rw [hγ_u, real_inner_comm (N (φ u))] at h0
  linarith

/-- Inner product `⟨f^i(u), f^j(u)⟩ = (G(u)⁻¹)_{ij}` of dual tangent frame vectors. -/
theorem inner_chartDualFrame_chartDualFrame {n : ℕ} {f : Euc[n] → Euc[n + 1]} {u : Euc[n]}
    (hinj : Function.Injective (fderiv ℝ f u)) (i j : Fin n) :
    inner ℝ (chartDualFrame f u i) (chartDualFrame f u j) = (chartGramMatrix f u)⁻¹ i j := by
  classical
  rw [chartDualFrame_def f u i, sum_inner]
  have hstep : ∀ m : Fin n,
      inner ℝ ((chartGramMatrix f u)⁻¹ i m • fderiv ℝ f u e[m]) (chartDualFrame f u j) =
        if j = m then (chartGramMatrix f u)⁻¹ i m else 0 := fun m ↦ by
    rw [real_inner_smul_left, real_inner_comm (chartDualFrame f u j) (fderiv ℝ f u e[m]),
      inner_chartDualFrame_fderiv hinj j m]
    split_ifs <;> ring
  simp_rw [hstep, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Dual-frame trace formulas for mean curvature `H` and squared second fundamental form `A2`. -/
theorem dual_frame_traces_of_hasImmersionCurvature {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} (hcurv : HasImmersionCurvature n ι N H A2)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {u : Euc[n]} (hu : u ∈ U) :
    H (φ u) = ∑ i : Fin n, inner ℝ (chartDualFrame (ι ∘ φ) u i) (fderiv ℝ (N ∘ φ) u e[i]) ∧
      A2 (φ u) = ∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (chartDualFrame (ι ∘ φ) u i) (fderiv ℝ (N ∘ φ) u e[j]) *
          inner ℝ (chartDualFrame (ι ∘ φ) u j) (fderiv ℝ (N ∘ φ) u e[i]) := by
  classical
  rcases hcurv.2 U V φ ψ hchart u hu with ⟨S, hS, hH, hA2⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : ∀ i j : Fin n,
      (LinearMap.toMatrix b b S.toLinearMap) i j =
        inner ℝ (chartDualFrame (ι ∘ φ) u i) (fderiv ℝ (N ∘ φ) u e[j]) := fun i j ↦ by
    have hv := euc_eq_sum_single (S e[j])
    have hinner : inner ℝ (chartDualFrame (ι ∘ φ) u i) (fderiv ℝ (N ∘ φ) u e[j]) = (S e[j]) i := by
      conv_lhs => rw [hS e[j], hv, map_sum, inner_sum]
      simp_rw [map_smul, real_inner_smul_right,
        inner_chartDualFrame_fderiv (hchart.2.2.2.2.2.2.2.2.2.2.1 u hu),
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hinner]
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  refine ⟨?_, ?_⟩
  · rw [hH, LinearMap.trace_eq_matrix_trace ℝ b]
    exact Finset.sum_congr rfl fun i _ ↦ hmat i i
  · rw [hA2, LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hmat i j, hmat j i]

/-- Topological support of `immersionGrad n ι N g` is contained in `tsupport g`. -/
theorem tsupport_immersionGrad_subset {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {g : M → ℝ} (hg : IsImmersionC1 n ι N g) :
    tsupport (immersionGrad n ι N g) ⊆ tsupport g := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport g)
  by_contra hnot
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
  have hφ_at : ContinuousAt φ (ψ p) :=
    (hchart.2.2.2.2.2.2.1 (ψ p) hu).continuousAt (hchart.1.mem_nhds hu)
  have hp_eq : φ (ψ p) = p := hchart.2.2.2.2.2.1 hpV
  have hev : g ∘ φ =ᶠ[𝓝 (ψ p)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hφ_at.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds (hp_eq.symm ▸ hnot))] with w hw
    change g (φ w) = 0
    exact image_eq_zero_of_notMem_tsupport (show φ w ∉ tsupport g from hw)
  have hgrad0 : immersionGrad n ι N g p = 0 := by
    rw [← hp_eq, immersionGrad_eq_on_chart himm hg hchart hu, hev.fderiv_eq]
    simp
  exact hp hgrad0

/-! ### Section 3: First Minkowski Integral Identity and Weak Ruh–Vilms Formula -/

/-- **Local First Minkowski Identity**: for any `η ∈ C_c^1(U)` on an `IsC2ImmersionChart`,
`∫_U ⟨∇_M η, ι ∘ φ⟩ √g + ∫_U η (n - H ⟨ι, N⟩) √g = 0`. -/
theorem chart_first_minkowski_identity {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} (hcurv : HasImmersionCurvature n ι N H A2)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {η : Euc[n] → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∫ u in U, (inner ℝ (∑ i : Fin n, fderiv ℝ η u e[i] • chartDualFrame (ι ∘ φ) u i)
        ((ι ∘ φ) u) * chartAreaDensity (ι ∘ φ) u +
      η u * ((n : ℝ) - H (φ u) * inner ℝ ((ι ∘ φ) u) ((N ∘ φ) u)) *
        chartAreaDensity (ι ∘ φ) u) = 0 := by
  classical
  let f := ι ∘ φ
  let ν := N ∘ φ
  have hU : IsOpen U := hchart.1
  have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u) := hchart.2.2.2.2.2.2.2.2.2.2.1
  let G : Fin n → Euc[n] → ℝ := fun i u ↦
    η u * (if u ∈ U then chartAreaDensity f u * inner ℝ (f u) (chartDualFrame f u i) else 0)
  have hG_cd : ∀ i : Fin n, ContDiff ℝ 1 (G i) := fun i ↦ by
    have hloc : ContDiffOn ℝ 1
        (fun u ↦ if u ∈ U then chartAreaDensity f u * inner ℝ (f u) (chartDualFrame f u i) else 0)
        U :=
      ((contDiffOn_chartAreaDensity hU hf hinj).mul
        ((hf.of_le one_le_two).inner ℝ (contDiffOn_chartDualFrame hU hf hinj i))).congr
        fun u hu ↦ by simp [hu]
    simpa only [G, smul_eq_mul] using hloc.contDiff_smul_of_tsupport_subset hU hη.contDiffOn hηU
  have hG_cpt : ∀ i : Fin n, HasCompactSupport (G i) := fun _ ↦ hηc.mul_right
  have hG_ts : ∀ i : Fin n, tsupport (G i) ⊆ U := fun _ ↦ tsupport_mul_subset_left.trans hηU
  have hint_zero : ∫ u in U, ∑ i : Fin n, fderiv ℝ (G i) u e[i] = 0 := by
    have hcompl : ∀ u ∉ U, (∑ i : Fin n, fderiv ℝ (G i) u e[i]) = 0 := fun u huU ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ huU (hG_ts i h)), zero_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_finset_sum_fn Finset.univ fun i _ ↦
        TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hG_cd i) (hG_cpt i) e[i]]
    exact Finset.sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hG_cd i) (hG_cpt i) e[i]
  suffices hpt : ∀ u ∈ U,
      (∑ i : Fin n, fderiv ℝ (G i) u e[i]) =
        inner ℝ (∑ i : Fin n, fderiv ℝ η u e[i] • chartDualFrame f u i) (f u) *
          chartAreaDensity f u +
        η u * ((n : ℝ) - H (φ u) * inner ℝ (f u) (ν u)) * chartAreaDensity f u by
    change ∫ u in U, (inner ℝ (∑ i : Fin n, fderiv ℝ η u e[i] • chartDualFrame f u i) (f u) *
          chartAreaDensity f u +
        η u * ((n : ℝ) - H (φ u) * inner ℝ (f u) (ν u)) * chartAreaDensity f u) = 0
    rw [← setIntegral_congr_fun hU.measurableSet hpt, hint_zero]
  intro u hu
  have hd_i : ∀ i : Fin n,
      fderiv ℝ (G i) u e[i] =
        fderiv ℝ η u e[i] * chartAreaDensity f u * inner ℝ (f u) (chartDualFrame f u i) +
        η u * fderiv ℝ (chartAreaDensity f) u e[i] * inner ℝ (f u) (chartDualFrame f u i) +
        η u * chartAreaDensity f u *
          (inner ℝ (fderiv ℝ f u e[i]) (chartDualFrame f u i) +
            inner ℝ (f u) (fderiv ℝ (fun z ↦ chartDualFrame f z i) u e[i])) := fun i ↦ by
    have hd_η : DifferentiableAt ℝ η u := hη.differentiable one_ne_zero u
    have hd_a : DifferentiableAt ℝ (chartAreaDensity f) u :=
      ((contDiffOn_chartAreaDensity hU hf hinj).contDiffAt (hU.mem_nhds hu)).differentiableAt
        one_ne_zero
    have hd_f : DifferentiableAt ℝ f u :=
      (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
    have hd_df : DifferentiableAt ℝ (fun z ↦ chartDualFrame f z i) u :=
      ((contDiffOn_chartDualFrame hU hf hinj i).contDiffAt (hU.mem_nhds hu)).differentiableAt
        one_ne_zero
    let γ : ℝ → Euc[n] := fun t ↦ u + t • e[i]
    have hγ0 : HasDerivAt γ e[i] 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e[i]).const_add u).congr_deriv (one_smul _ _)
    have hγ_u : γ 0 = u := by simp [γ]
    have hc1 : HasDerivAt (η ∘ γ) (fderiv ℝ η u e[i]) 0 :=
      ((hγ_u.symm ▸ hd_η.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hc2 : HasDerivAt ((chartAreaDensity f) ∘ γ) (fderiv ℝ (chartAreaDensity f) u e[i]) 0 :=
      ((hγ_u.symm ▸ hd_a.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hc3 : HasDerivAt (f ∘ γ) (fderiv ℝ f u e[i]) 0 :=
      ((hγ_u.symm ▸ hd_f.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hc4 : HasDerivAt ((fun z ↦ chartDualFrame f z i) ∘ γ)
        (fderiv ℝ (fun z ↦ chartDualFrame f z i) u e[i]) 0 :=
      ((hγ_u.symm ▸ hd_df.hasFDerivAt).comp_hasDerivAt 0 hγ0).congr_deriv (by rw [hγ_u])
    have hG_γ : HasDerivAt ((G i) ∘ γ) (fderiv ℝ (G i) u e[i]) 0 :=
      ((hγ_u.symm ▸ ((hG_cd i).differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
        0 hγ0).congr_deriv (by rw [hγ_u])
    have hprod := (hc1.fun_mul hc2).fun_mul (hc3.inner ℝ hc4)
    have hev_γ : (G i) ∘ γ =ᶠ[𝓝 0]
        fun t ↦ ((η ∘ γ) t * ((chartAreaDensity f) ∘ γ) t) *
          inner ℝ ((f ∘ γ) t) (((fun z ↦ chartDualFrame f z i) ∘ γ) t) := by
      filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
      have htU : γ t ∈ U := ht
      simp [G, Function.comp_apply, htU, mul_assoc]
    have huniq := hG_γ.unique (hprod.congr_of_eventuallyEq hev_γ)
    dsimp only [Function.comp_apply] at huniq
    rw [hγ_u] at huniq
    linarith
  have horth_ii : ∀ i : Fin n, inner ℝ (fderiv ℝ f u e[i]) (chartDualFrame f u i) = 1 := fun i ↦ by
    rw [real_inner_comm, inner_chartDualFrame_fderiv (hinj u hu)]; simp
  have hinner_df : ∀ i : Fin n,
      inner ℝ (f u) (-(∑ m : Fin n, chartChristoffel f u i m i • chartDualFrame f u m) -
        inner ℝ (chartDualFrame f u i) (fderiv ℝ ν u e[i]) • N (φ u)) =
      -(∑ m : Fin n, chartChristoffel f u i m i * inner ℝ (f u) (chartDualFrame f u m)) -
        inner ℝ (chartDualFrame f u i) (fderiv ℝ ν u e[i]) * inner ℝ (f u) (ν u) := fun i ↦ by
    rw [inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right]
    congr 2
    exact Finset.sum_congr rfl fun m _ ↦ real_inner_smul_right _ _ _
  have hsum_rew : ∑ i : Fin n, fderiv ℝ (G i) u e[i] =
      ∑ i : Fin n,
        (fderiv ℝ η u e[i] * chartAreaDensity f u * inner ℝ (f u) (chartDualFrame f u i) +
          (η u * (chartAreaDensity f u * ∑ k : Fin n, chartChristoffel f u i k k) *
            inner ℝ (f u) (chartDualFrame f u i) -
            η u * chartAreaDensity f u *
              ∑ m : Fin n, chartChristoffel f u i m i * inner ℝ (f u) (chartDualFrame f u m)) +
          η u * chartAreaDensity f u * 1 -
          η u * chartAreaDensity f u *
            (inner ℝ (chartDualFrame f u i) (fderiv ℝ ν u e[i]) * inner ℝ (f u) (ν u))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_i i, fderiv_chartAreaDensity_apply hU hf hinj hu i,
      fderiv_chartDualFrame_apply hcurv.1.2.2.1 hchart hu i i, horth_ii i, hinner_df i]
    ring
  have hΓ_cancel :
      (∑ i : Fin n, η u * (chartAreaDensity f u * ∑ k : Fin n, chartChristoffel f u i k k) *
          inner ℝ (f u) (chartDualFrame f u i)) -
        (∑ i : Fin n, η u * chartAreaDensity f u *
          ∑ m : Fin n, chartChristoffel f u i m i * inner ℝ (f u) (chartDualFrame f u m)) = 0 := by
    have hs1 : ∑ i : Fin n, η u * (chartAreaDensity f u * ∑ k : Fin n, chartChristoffel f u i k k) *
          inner ℝ (f u) (chartDualFrame f u i) =
        η u * chartAreaDensity f u * ∑ i : Fin n, ∑ k : Fin n,
          chartChristoffel f u i k k * inner ℝ (f u) (chartDualFrame f u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show η u * (chartAreaDensity f u * ∑ k : Fin n, chartChristoffel f u i k k) *
          inner ℝ (f u) (chartDualFrame f u i) =
        η u * chartAreaDensity f u * ((∑ k : Fin n, chartChristoffel f u i k k) *
          inner ℝ (f u) (chartDualFrame f u i)) by ring, Finset.sum_mul]
    have hs2 : ∑ i : Fin n, η u * chartAreaDensity f u *
          (∑ m : Fin n, chartChristoffel f u i m i * inner ℝ (f u) (chartDualFrame f u m)) =
        η u * chartAreaDensity f u * ∑ m : Fin n, ∑ i : Fin n,
          chartChristoffel f u m i i * inner ℝ (f u) (chartDualFrame f u m) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [chartChristoffel_symm hU hf hu i m i]
    rw [hs1, hs2, sub_self]
  have hH_tr := (dual_frame_traces_of_hasImmersionCurvature hcurv hchart hu).1
  have hgrad_term : ∑ i : Fin n,
      fderiv ℝ η u e[i] * chartAreaDensity f u * inner ℝ (f u) (chartDualFrame f u i) =
      inner ℝ (∑ i : Fin n, fderiv ℝ η u e[i] • chartDualFrame f u i) (f u) *
        chartAreaDensity f u := by
    rw [sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (chartDualFrame f u i) (f u)]
    ring
  have hn_term : ∑ _i : Fin n, η u * chartAreaDensity f u * (1 : ℝ) =
      η u * (n : ℝ) * chartAreaDensity f u := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hH_term : ∑ i : Fin n, η u * chartAreaDensity f u *
      (inner ℝ (chartDualFrame f u i) (fderiv ℝ ν u e[i]) * inner ℝ (f u) (ν u)) =
      η u * (H (φ u) * inner ℝ (f u) (ν u)) * chartAreaDensity f u := by
    rw [hH_tr, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_rew, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hΓ_cancel, hgrad_term, hn_term, hH_term]
  ring

/-- **Global First Minkowski Integral Identity**: on any compact Hausdorff `C^2` oriented immersion
with curvatures `(H, A2)` and induced area measure `μ`, `∫ p, (n - H p * ⟨ι p, N p⟩) ∂μ = 0`. -/
theorem integral_first_minkowski_immersion {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] {ι N : M → Euc[n + 1]}
    {H A2 : M → ℝ} {μ : Measure M}
    (hcurv : HasImmersionCurvature n ι N H A2) (harea : IsImmersionAreaMeasure n ι N μ) :
    ∫ p, ((n : ℝ) - H p * inner ℝ (ι p) (N p)) ∂μ = 0 := by
  classical
  have _ : BorelSpace M := harea.1
  have himm : IsC2OrientedImmersion n ι N := hcurv.1
  have hH_cont : Continuous H := (continuous_of_hasImmersionCurvature hcurv).1
  rcases exists_immersion_partition_of_unity himm with
    ⟨m, U, V, φ, ψ, ρ, η, hchart, -, hsum1, hρ, hη⟩
  let F_α : Fin m → M → ℝ := fun α p ↦
    inner ℝ (immersionGrad n ι N (ρ α) p) (ι p) +
      ρ α p * ((n : ℝ) - H p * inner ℝ (ι p) (N p))
  have hF_cont : ∀ α : Fin m, Continuous (F_α α) := fun α ↦
    ((continuous_and_hasImmersionGradSq_immersionGrad himm (hρ α).2.2).1.inner himm.1).add
      ((hρ α).1.mul (continuous_const.sub (hH_cont.mul (himm.1.inner himm.2.1))))
  have hF_int0 : ∀ α : Fin m, ∫ p, F_α α p ∂μ = 0 := fun α ↦ by
    have hts : tsupport (F_α α) ⊆ V α := by
      refine (tsupport_add _ _).trans (union_subset ?_ ?_)
      · refine (closure_mono fun p hp ↦ ?_).trans
          ((tsupport_immersionGrad_subset himm (hρ α).2.2).trans (hρ α).2.1)
        exact fun h0 ↦ hp (by dsimp only; rw [h0, inner_zero_left])
      · exact tsupport_mul_subset_left.trans (hρ α).2.1
    rcases harea.2 (U α) (V α) (φ α) (ψ α) (hchart α) (F_α α) (hF_cont α)
        (HasCompactSupport.of_compactSpace _) hts with ⟨-, heq⟩
    have hind : (V α).indicator (F_α α) = F_α α := by
      ext p
      by_cases hpV : p ∈ V α
      · simp [hpV]
      · rw [indicator_of_notMem hpV]
        by_contra hne0
        exact hpV (hts (subset_tsupport _ (Ne.symm hne0)))
    rw [← hind, integral_indicator (hchart α).2.1.measurableSet, heq]
    have hcongr : ∀ u ∈ U α, F_α α (φ α u) * chartAreaDensity (ι ∘ φ α) u =
        inner ℝ (∑ i : Fin n, fderiv ℝ (η α) u e[i] • chartDualFrame (ι ∘ φ α) u i)
          ((ι ∘ φ α) u) * chartAreaDensity (ι ∘ φ α) u +
        η α u * ((n : ℝ) - H (φ α u) * inner ℝ ((ι ∘ φ α) u) ((N ∘ φ α) u)) *
          chartAreaDensity (ι ∘ φ α) u := fun u hu ↦ by
      have hη_ev : η α =ᶠ[𝓝 u] (ρ α) ∘ (φ α) := by
        filter_upwards [(hchart α).1.mem_nhds hu] with w hw
        exact (hη α).2.2.2 w hw
      dsimp only [F_α, Function.comp_apply]
      rw [immersionGrad_eq_on_chart himm (hρ α).2.2 (hchart α) hu, hη_ev.fderiv_eq,
        (hη α).2.2.2 u hu, add_mul]
    rw [setIntegral_congr_fun (hchart α).1.measurableSet hcongr]
    exact chart_first_minkowski_identity hcurv (hchart α) (hη α).1 (hη α).2.1 (hη α).2.2.1
  have hsum_F : (fun p : M ↦ (n : ℝ) - H p * inner ℝ (ι p) (N p)) =
      fun p ↦ ∑ α : Fin m, F_α α p := by
    ext p
    dsimp [F_α]
    rw [Finset.sum_add_distrib, ← sum_inner,
      ← immersionGrad_finset_sum himm Finset.univ (fun α _ ↦ (hρ α).2.2) p,
      show (fun q ↦ ∑ α : Fin m, ρ α q) = fun _ ↦ (1 : ℝ) from funext hsum1,
      immersionGrad_const himm 1 p, inner_zero_left, zero_add, ← Finset.sum_mul, hsum1 p, one_mul]
  rw [hsum_F, integral_finset_sum_fn Finset.univ
    (fun α _ ↦ integrable_of_isImmersionAreaMeasure himm harea (hF_cont α))]
  exact Finset.sum_eq_zero fun α _ ↦ hF_int0 α

/-- **Local Weak Ruh–Vilms Formula for CMC Immersions**: if `H ≡ c`, then for every `ψ₀ ∈ C_c^1(U)`
and `a : ℝ^{n+1}`, `∫_U ⟨∇_M ψ₀, ∇_M ⟨a, N⟩⟩ √g = ∫_U ψ₀ A2 ⟨a, N⟩ √g`. -/
theorem chart_weak_ruh_vilms_cmc {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {c : ℝ}
    (hcurv : HasImmersionCurvature n ι N H A2) (hconst : ∀ p, H p = c)
    {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ)
    {ψ₀ : Euc[n] → ℝ} (hψ₀ : ContDiff ℝ 1 ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    (hψ₀U : tsupport ψ₀ ⊆ U) (a : Euc[n + 1]) :
    ∫ u in U, inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame (ι ∘ φ) u j)
        (∑ i : Fin n, inner ℝ a (fderiv ℝ (N ∘ φ) u e[i]) • chartDualFrame (ι ∘ φ) u i) *
        chartAreaDensity (ι ∘ φ) u =
      ∫ u in U, ψ₀ u * A2 (φ u) * inner ℝ a ((N ∘ φ) u) * chartAreaDensity (ι ∘ φ) u := by
  classical
  let f := ι ∘ φ
  let ν := N ∘ φ
  have hU : IsOpen U := hchart.1
  have hf : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hN_cd : ContDiffOn ℝ 1 ν U := hchart.2.2.2.2.2.2.2.2.2.1
  have hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u) := hchart.2.2.2.2.2.2.2.2.2.2.1
  let β : Fin n → Euc[n] → ℝ := fun k u ↦
    ψ₀ u * (if u ∈ U then chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) else 0)
  have hβ_cd : ∀ k : Fin n, ContDiff ℝ 1 (β k) := fun k ↦ by
    have hloc : ContDiffOn ℝ 1
        (fun u ↦ if u ∈ U then chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) else 0) U :=
      ((contDiffOn_chartAreaDensity hU hf hinj).mul
        ((contDiffOn_const (c := a)).inner ℝ (contDiffOn_chartDualFrame hU hf hinj k))).congr
        fun u hu ↦ by simp [hu]
    simpa only [β, smul_eq_mul] using hloc.contDiff_smul_of_tsupport_subset hU hψ₀.contDiffOn hψ₀U
  have hβ_cpt : ∀ k : Fin n, HasCompactSupport (β k) := fun _ ↦ hψ₀c.mul_right
  have hβ_ts : ∀ k : Fin n, tsupport (β k) ⊆ U := fun _ ↦ tsupport_mul_subset_left.trans hψ₀U
  let W : Fin n → Fin n → Euc[n] → Euc[n + 1] := fun j k u ↦
    β k u • (if u ∈ U then chartDualFrame f u j else 0)
  have hW_cd : ∀ j k : Fin n, ContDiff ℝ 1 (W j k) := fun j k ↦ by
    have hloc : ContDiffOn ℝ 1 (fun u ↦ if u ∈ U then chartDualFrame f u j else 0) U :=
      (contDiffOn_chartDualFrame hU hf hinj j).congr fun u hu ↦ by simp [hu]
    exact hloc.contDiff_smul_of_tsupport_subset hU (hβ_cd k).contDiffOn (hβ_ts k)
  have hW_cpt : ∀ j k : Fin n, HasCompactSupport (W j k) := fun _ k ↦ (hβ_cpt k).smul_right
  have hW_ts : ∀ j k : Fin n, tsupport (W j k) ⊆ U := fun j k ↦ by
    refine (closure_mono fun u hu ↦ ?_).trans (hβ_ts k)
    intro h0
    exact hu (by dsimp [W]; rw [h0, zero_smul])
  have hswap_jk : ∀ j k : Fin n,
      ∫ u in U, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) =
        ∫ u in U, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]) := fun j k ↦
    setIntegral_inner_fderiv_comm_on_chart hU (hW_cd j k) (hW_cpt j k) (hW_ts j k) hN_cd e[j] e[k]
  have hint_pair : ∀ (j k : Fin n) (d₁ d₂ : Fin n),
      IntegrableOn (fun u ↦ inner ℝ (fderiv ℝ (W j k) u e[d₁]) (fderiv ℝ ν u e[d₂])) U volume := by
    intro j k d₁ d₂
    rcases (hW_cpt j k).isCompact.exists_contDiff_cutoff_eventuallyEq_one hU (hW_ts j k) with
      ⟨χ, hχ, -, hχ1, -, hχU⟩
    let ν₁ : Euc[n] → Euc[n + 1] := fun u ↦ χ u • ν u
    have hν₁ : ContDiff ℝ 1 ν₁ :=
      hN_cd.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU
    have heq : (fun u ↦ inner ℝ (fderiv ℝ (W j k) u e[d₁]) (fderiv ℝ ν u e[d₂])) =
        fun u ↦ inner ℝ (fderiv ℝ (W j k) u e[d₁]) (fderiv ℝ ν₁ u e[d₂]) := by
      ext u
      by_cases hu : u ∈ tsupport (W j k)
      · have hev : ν₁ =ᶠ[𝓝 u] ν := by filter_upwards [hχ1 u hu] with z hz; simp [ν₁, hz]
        rw [hev.fderiv_eq]
      · rw [fderiv_of_notMem_tsupport ℝ hu, zero_apply, inner_zero_left, inner_zero_left]
    rw [heq]
    exact ((((hW_cd j k).continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      ((hν₁.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (((hW_cpt j k).fderiv_apply (𝕜 := ℝ) e[d₁]).mono fun u hu h0 ↦ hu (by simp [h0]))
      |>.integrableOn
  have hdiff_zero : ∫ u in U,
      ((∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k])) -
        (∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]))) = 0 := by
    have hs1 : IntegrableOn
        (fun u ↦ ∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k])) U volume :=
      integrable_finset_sum_mink Finset.univ fun j _ ↦
        integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k j k
    have hs2 : IntegrableOn
        (fun u ↦ ∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j])) U volume :=
      integrable_finset_sum_mink Finset.univ fun j _ ↦
        integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k k j
    rw [integral_sub hs1 hs2]
    have hl : ∫ u in U, ∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) =
        ∑ j : Fin n, ∑ k : Fin n,
          ∫ u in U, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) := by
      rw [integral_finset_sum_fn Finset.univ fun j _ ↦
        integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k j k]
      exact Finset.sum_congr rfl fun j _ ↦
        integral_finset_sum_fn Finset.univ fun k _ ↦ hint_pair j k j k
    have hr : ∫ u in U, ∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]) =
        ∑ j : Fin n, ∑ k : Fin n,
          ∫ u in U, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]) := by
      rw [integral_finset_sum_fn Finset.univ fun j _ ↦
        integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k k j]
      exact Finset.sum_congr rfl fun j _ ↦
        integral_finset_sum_fn Finset.univ fun k _ ↦ hint_pair j k k j
    rw [hl, hr]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      hswap_jk j k)
  have hβ_div_zero : ∫ u in U, c * ∑ k : Fin n, fderiv ℝ (β k) u e[k] = 0 := by
    have hcompl : ∀ u ∉ U, c * (∑ k : Fin n, fderiv ℝ (β k) u e[k]) = 0 := fun u huU ↦ by
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ huU (hβ_ts k h)), zero_apply], mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_const_mul,
      integral_finset_sum_fn Finset.univ fun k _ ↦
        TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hβ_cd k) (hβ_cpt k) e[k],
      Finset.sum_eq_zero fun k _ ↦
        TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hβ_cd k) (hβ_cpt k) e[k],
      mul_zero]
  have hpt : ∀ u ∈ U,
      ((∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k])) -
        (∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]))) +
        c * ∑ k : Fin n, fderiv ℝ (β k) u e[k] =
      inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
        (∑ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
        chartAreaDensity f u -
      ψ₀ u * A2 (φ u) * inner ℝ a (ν u) * chartAreaDensity f u := by
    intro u hu
    have hW_deriv : ∀ (j k d : Fin n),
        fderiv ℝ (W j k) u e[d] =
          fderiv ℝ (β k) u e[d] • chartDualFrame f u j +
            β k u • fderiv ℝ (fun z ↦ chartDualFrame f z j) u e[d] := fun j k d ↦ by
      let γ : ℝ → Euc[n] := fun t ↦ u + t • e[d]
      have hγ0 : HasDerivAt γ e[d] 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const e[d]).const_add u).congr_deriv (one_smul _ _)
      have hγ_u : γ 0 = u := by simp [γ]
      have hc1 : HasDerivAt ((β k) ∘ γ) (fderiv ℝ (β k) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((hβ_cd k).differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hc2 : HasDerivAt ((fun z ↦ chartDualFrame f z j) ∘ γ)
          (fderiv ℝ (fun z ↦ chartDualFrame f z j) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((contDiffOn_chartDualFrame hU hf hinj j).contDiffAt
          (hU.mem_nhds hu)).differentiableAt one_ne_zero |>.hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hcW : HasDerivAt ((W j k) ∘ γ) (fderiv ℝ (W j k) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((hW_cd j k).differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hev_γ : (W j k) ∘ γ =ᶠ[𝓝 0]
          fun t ↦ ((β k) ∘ γ) t • ((fun z ↦ chartDualFrame f z j) ∘ γ) t := by
        filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
        have htU : γ t ∈ U := ht
        simp [W, Function.comp_apply, htU]
      have huniq := hcW.unique ((hc1.smul hc2).congr_of_eventuallyEq hev_γ)
      dsimp only [Function.comp_apply] at huniq
      rw [hγ_u] at huniq
      rw [huniq]
      abel
    have hβ_deriv : ∀ (k d : Fin n),
        fderiv ℝ (β k) u e[d] =
          fderiv ℝ ψ₀ u e[d] * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) +
          ψ₀ u * fderiv ℝ (chartAreaDensity f) u e[d] * inner ℝ a (chartDualFrame f u k) +
          ψ₀ u * chartAreaDensity f u *
            inner ℝ a (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[d]) := fun k d ↦ by
      let γ : ℝ → Euc[n] := fun t ↦ u + t • e[d]
      have hγ0 : HasDerivAt γ e[d] 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const e[d]).const_add u).congr_deriv (one_smul _ _)
      have hγ_u : γ 0 = u := by simp [γ]
      have hc1 : HasDerivAt (ψ₀ ∘ γ) (fderiv ℝ ψ₀ u e[d]) 0 :=
        ((hγ_u.symm ▸ (hψ₀.differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hc2 : HasDerivAt ((chartAreaDensity f) ∘ γ) (fderiv ℝ (chartAreaDensity f) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((contDiffOn_chartAreaDensity hU hf hinj).contDiffAt
          (hU.mem_nhds hu)).differentiableAt one_ne_zero |>.hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hc3 : HasDerivAt ((fun z ↦ chartDualFrame f z k) ∘ γ)
          (fderiv ℝ (fun z ↦ chartDualFrame f z k) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((contDiffOn_chartDualFrame hU hf hinj k).contDiffAt
          (hU.mem_nhds hu)).differentiableAt one_ne_zero |>.hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hcβ : HasDerivAt ((β k) ∘ γ) (fderiv ℝ (β k) u e[d]) 0 :=
        ((hγ_u.symm ▸ ((hβ_cd k).differentiable one_ne_zero u).hasFDerivAt).comp_hasDerivAt
          0 hγ0).congr_deriv (by rw [hγ_u])
      have hprod := (hc1.fun_mul hc2).fun_mul ((hasDerivAt_const (0 : ℝ) a).inner ℝ hc3)
      have hev_γ : (β k) ∘ γ =ᶠ[𝓝 0]
          fun t ↦ ((ψ₀ ∘ γ) t * ((chartAreaDensity f) ∘ γ) t) *
            inner ℝ a (((fun z ↦ chartDualFrame f z k) ∘ γ) t) := by
        filter_upwards [hγ0.continuousAt.preimage_mem_nhds (hγ_u.symm ▸ hU.mem_nhds hu)] with t ht
        have htU : γ t ∈ U := ht
        simp [β, Function.comp_apply, htU, mul_assoc]
      have huniq := hcβ.unique (hprod.congr_of_eventuallyEq hev_γ)
      dsimp only [Function.comp_apply] at huniq
      rw [hγ_u, inner_zero_left] at huniq
      linarith
    have hβ_u : ∀ k : Fin n, β k u = ψ₀ u * chartAreaDensity f u *
        inner ℝ a (chartDualFrame f u k) := fun k ↦ by simp [β, hu, mul_assoc]
    have hν_orth : ∀ d : Fin n, inner ℝ (ν u) (fderiv ℝ ν u e[d]) = 0 :=
      inner_normal_fderiv_normal_eq_zero hcurv.1.2.2.1 hchart hu
    rcases dual_frame_traces_of_hasImmersionCurvature hcurv hchart hu with ⟨hH_tr, hA2_tr⟩
    rw [hconst (φ u)] at hH_tr
    have hrhs_sum :
        (∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j])) -
          c * ∑ k : Fin n, fderiv ℝ (β k) u e[k] =
        -ψ₀ u * chartAreaDensity f u * ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          chartChristoffel f u k m j * inner ℝ a (chartDualFrame f u k) *
            inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j]) := by
      have hrhs_jk : ∀ j k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]) =
            fderiv ℝ (β k) u e[k] * inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[j]) -
              ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) *
                ∑ m : Fin n, chartChristoffel f u k m j *
                  inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j]) := fun j k ↦ by
        rw [hW_deriv j k k, inner_add_left, real_inner_smul_left, real_inner_smul_left, hβ_u k,
          fderiv_chartDualFrame_apply hcurv.1.2.2.1 hchart hu k j, inner_sub_left, inner_neg_left,
          sum_inner, real_inner_smul_left, show inner ℝ (N (φ u)) (fderiv ℝ ν u e[j]) = 0 from
            hν_orth j, mul_zero, sub_zero, mul_neg, sub_eq_add_neg]
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact real_inner_smul_left (chartDualFrame f u m) (fderiv ℝ ν u e[j])
          (chartChristoffel f u k m j)
      have hrhs_rew : ∑ j : Fin n, ∑ k : Fin n,
            inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]) =
          (∑ j : Fin n, ∑ k : Fin n,
            fderiv ℝ (β k) u e[k] * inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[j])) -
          (∑ j : Fin n, ∑ k : Fin n,
            ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) *
              ∑ m : Fin n, chartChristoffel f u k m j *
                inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j])) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hrhs_jk j k
      have hH_part : ∑ j : Fin n, ∑ k : Fin n,
          fderiv ℝ (β k) u e[k] * inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[j]) =
          c * ∑ k : Fin n, fderiv ℝ (β k) u e[k] := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, ← hH_tr, mul_comm]
      have hΓ_part : ∑ j : Fin n, ∑ k : Fin n,
          ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) *
            (∑ m : Fin n, chartChristoffel f u k m j *
              inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j])) =
          ψ₀ u * chartAreaDensity f u * ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            chartChristoffel f u k m j * inner ℝ a (chartDualFrame f u k) *
              inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j]) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hrhs_rew, hH_part, hΓ_part]
      ring
    have hgrad_id :
        inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) =
        ∑ j : Fin n, ∑ k : Fin n,
          fderiv ℝ ψ₀ u e[j] * inner ℝ a (chartDualFrame f u k) *
            inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      have ha_exp := (eq_sum_chartDualFrame_and_normal hcurv.1.2.2.1 hchart hu a).1
      have hinner_a : ∀ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) =
          ∑ k : Fin n, inner ℝ a (chartDualFrame f u k) *
            inner ℝ (fderiv ℝ f u e[i]) (fderiv ℝ ν u e[k]) := fun i ↦ by
        conv_lhs => rw [ha_exp, inner_add_left, sum_inner]
        rw [real_inner_smul_left, show inner ℝ (N (φ u)) (fderiv ℝ ν u e[i]) = 0 from hν_orth i,
          mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_fderiv_normal_comm hchart hu k i]
      have hsub_sum : ∑ i : Fin n,
          inner ℝ (fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
            (inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) =
          ∑ k : Fin n, fderiv ℝ ψ₀ u e[j] * inner ℝ a (chartDualFrame f u k) *
            ∑ i : Fin n, (chartGramMatrix f u)⁻¹ j i *
              inner ℝ (fderiv ℝ f u e[i]) (fderiv ℝ ν u e[k]) := by
        simp_rw [real_inner_smul_left, real_inner_smul_right,
          inner_chartDualFrame_chartDualFrame (hinj u hu) j, hinner_a, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [chartDualFrame_def f u j, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
    have hlhs_sum :
        ∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) =
        inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
          (∑ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
          chartAreaDensity f u -
        ψ₀ u * A2 (φ u) * inner ℝ a (ν u) * chartAreaDensity f u -
        ψ₀ u * chartAreaDensity f u * ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          chartChristoffel f u k m j * inner ℝ a (chartDualFrame f u k) *
            inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[j]) := by
      have hlhs_jk : ∀ j k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) =
            (fderiv ℝ ψ₀ u e[j] * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) +
            ((ψ₀ u * (chartAreaDensity f u * ∑ m : Fin n, chartChristoffel f u j m m) *
              inner ℝ a (chartDualFrame f u k)) *
                inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) +
              (ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
                (-(∑ m : Fin n, chartChristoffel f u j m j *
                  inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k])))) -
            (ψ₀ u * chartAreaDensity f u *
              (inner ℝ (chartDualFrame f u k) (fderiv ℝ ν u e[j]) * inner ℝ a (ν u))) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) -
            (ψ₀ u * chartAreaDensity f u *
              (∑ m : Fin n, chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m))) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) := fun j k ↦ by
        rw [hW_deriv j k j, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hβ_deriv k j, hβ_u k, fderiv_chartAreaDensity_apply hU hf hinj hu j,
          fderiv_chartDualFrame_apply hcurv.1.2.2.1 hchart hu j k,
          fderiv_chartDualFrame_apply hcurv.1.2.2.1 hchart hu j j,
          inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right,
          inner_sub_left, inner_neg_left, sum_inner, real_inner_smul_left,
          show inner ℝ (N (φ u)) (fderiv ℝ ν u e[k]) = 0 from hν_orth k, mul_zero, sub_zero]
        have hs_r : ∑ m : Fin n, inner ℝ a (chartChristoffel f u j m k • chartDualFrame f u m) =
            ∑ m : Fin n, chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m) :=
          Finset.sum_congr rfl fun m _ ↦ real_inner_smul_right _ _ _
        have hs_l : ∑ m : Fin n,
              inner ℝ (chartChristoffel f u j m j • chartDualFrame f u m) (fderiv ℝ ν u e[k]) =
            ∑ m : Fin n, chartChristoffel f u j m j *
              inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]) :=
          Finset.sum_congr rfl fun m _ ↦ real_inner_smul_left _ _ _
        change (_ + _ + _ * (-(∑ m : Fin n, _) - _ * inner ℝ a (ν u))) * _ +
          _ * (-(∑ m : Fin n, _)) = _
        rw [hs_r, hs_l]
        ring
      have hterm1 : ∑ j : Fin n, ∑ k : Fin n,
          (fderiv ℝ ψ₀ u e[j] * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
            inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) =
          inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
            (∑ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
            chartAreaDensity f u := by
        rw [hgrad_id, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hΓ12_cancel :
          (∑ j : Fin n, ∑ k : Fin n,
            ((ψ₀ u * (chartAreaDensity f u * ∑ m : Fin n, chartChristoffel f u j m m) *
              inner ℝ a (chartDualFrame f u k)) *
                inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) +
              (ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
                (-(∑ m : Fin n, chartChristoffel f u j m j *
                  inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]))))) = 0 := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Finset.sum_add_distrib]
        have hp1 : ∑ j : Fin n,
            (ψ₀ u * (chartAreaDensity f u * ∑ m : Fin n, chartChristoffel f u j m m) *
              inner ℝ a (chartDualFrame f u k)) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) =
            ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) *
              ∑ j : Fin n, ∑ m : Fin n, chartChristoffel f u j m m *
                inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum (a := chartAreaDensity f u),
            Finset.mul_sum (a := ψ₀ u), Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        have hp2 : ∑ j : Fin n,
            (ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
              (-(∑ m : Fin n, chartChristoffel f u j m j *
                inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]))) =
            -(ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k) *
              ∑ m : Fin n, ∑ j : Fin n, chartChristoffel f u m j j *
                inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k])) := by
          have hp2' : ∑ m : Fin n, ∑ j : Fin n, chartChristoffel f u m j j *
                inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]) =
              ∑ j : Fin n, ∑ m : Fin n, chartChristoffel f u j m j *
                inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [chartChristoffel_symm hU hf hu m j j]
          rw [hp2', Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_neg, neg_inj, Finset.mul_sum]
        rw [hp1, hp2]
        ring
      have hA2_part : ∑ j : Fin n, ∑ k : Fin n,
          (ψ₀ u * chartAreaDensity f u *
            (inner ℝ (chartDualFrame f u k) (fderiv ℝ ν u e[j]) * inner ℝ a (ν u))) *
            inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) =
          ψ₀ u * A2 (φ u) * inner ℝ a (ν u) * chartAreaDensity f u := by
        rw [hA2_tr, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          change _ = ψ₀ u * (inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) *
              inner ℝ (chartDualFrame f u k) (fderiv ℝ ν u e[j])) *
            inner ℝ a (ν u) * chartAreaDensity f u
          ring
      have hΓ3_relabel : ∑ j : Fin n, ∑ k : Fin n,
          (ψ₀ u * chartAreaDensity f u *
            (∑ m : Fin n, chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m))) *
            inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) =
          ψ₀ u * chartAreaDensity f u * ∑ j' : Fin n, ∑ k' : Fin n, ∑ m' : Fin n,
            chartChristoffel f u k' m' j' * inner ℝ a (chartDualFrame f u k') *
              inner ℝ (chartDualFrame f u m') (fderiv ℝ ν u e[j']) := by
        have hl : ∑ j : Fin n, ∑ k : Fin n,
            (ψ₀ u * chartAreaDensity f u *
              (∑ m : Fin n, chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m))) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) =
            ψ₀ u * chartAreaDensity f u * ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
              chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m) *
                inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hl]
        congr 1
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chartChristoffel_symm hU hf hu j m k]
      have hlhs_rew : ∑ j : Fin n, ∑ k : Fin n,
            inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k]) =
          (∑ j : Fin n, ∑ k : Fin n,
            (fderiv ℝ ψ₀ u e[j] * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k])) +
          (∑ j : Fin n, ∑ k : Fin n,
            ((ψ₀ u * (chartAreaDensity f u * ∑ m : Fin n, chartChristoffel f u j m m) *
              inner ℝ a (chartDualFrame f u k)) *
                inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k]) +
              (ψ₀ u * chartAreaDensity f u * inner ℝ a (chartDualFrame f u k)) *
                (-(∑ m : Fin n, chartChristoffel f u j m j *
                  inner ℝ (chartDualFrame f u m) (fderiv ℝ ν u e[k]))))) -
          (∑ j : Fin n, ∑ k : Fin n,
            (ψ₀ u * chartAreaDensity f u *
              (inner ℝ (chartDualFrame f u k) (fderiv ℝ ν u e[j]) * inner ℝ a (ν u))) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k])) -
          (∑ j : Fin n, ∑ k : Fin n,
            (ψ₀ u * chartAreaDensity f u *
              (∑ m : Fin n, chartChristoffel f u j m k * inner ℝ a (chartDualFrame f u m))) *
              inner ℝ (chartDualFrame f u j) (fderiv ℝ ν u e[k])) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hlhs_jk j k
      rw [hlhs_rew, hterm1, hΓ12_cancel, hA2_part, hΓ3_relabel]
      ring
    linarith [hlhs_sum, hrhs_sum]
  have hint_diff : IntegrableOn
      (fun u ↦ ((∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k])) -
        (∑ j : Fin n, ∑ k : Fin n,
          inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j])))) U volume :=
    (integrable_finset_sum_mink Finset.univ fun j _ ↦
      integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k j k).sub
      (integrable_finset_sum_mink Finset.univ fun j _ ↦
        integrable_finset_sum_mink Finset.univ fun k _ ↦ hint_pair j k k j)
  have hint_β : IntegrableOn (fun u ↦ c * ∑ k : Fin n, fderiv ℝ (β k) u e[k]) U volume :=
    ((integrable_finset_sum_mink Finset.univ fun k _ ↦
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hβ_cd k) (hβ_cpt k)
        e[k]).const_mul c).integrableOn
  have hsum_int_zero : ∫ u in U,
      (((∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[j]) (fderiv ℝ ν u e[k])) -
        (∑ j : Fin n, ∑ k : Fin n, inner ℝ (fderiv ℝ (W j k) u e[k]) (fderiv ℝ ν u e[j]))) +
        c * ∑ k : Fin n, fderiv ℝ (β k) u e[k]) = 0 := by
    rw [integral_add hint_diff hint_β, hdiff_zero, hβ_div_zero, add_zero]
  rw [setIntegral_congr_fun hU.measurableSet hpt] at hsum_int_zero
  have hint_rhs : IntegrableOn
      (fun u ↦ ψ₀ u * A2 (φ u) * inner ℝ a (ν u) * chartAreaDensity f u) U volume := by
    have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
    exact integrableOn_of_vanish_outside_tsupport hU hψ₀c hψ₀U
      ((((hψ₀.continuous.continuousOn.mul (hA2_cont.comp_continuousOn hchart.2.2.2.2.2.2.1)).mul
        (continuousOn_const.inner hN_cd.continuousOn)).mul
        (contDiffOn_chartAreaDensity hU hf hinj).continuousOn))
      fun u _ hut ↦ by simp [image_eq_zero_of_notMem_tsupport hut]
  have hint_lhs : IntegrableOn
      (fun u ↦ inner ℝ (∑ j : Fin n, fderiv ℝ ψ₀ u e[j] • chartDualFrame f u j)
        (∑ i : Fin n, inner ℝ a (fderiv ℝ ν u e[i]) • chartDualFrame f u i) *
        chartAreaDensity f u) U volume := by
    have hsub := ((hint_diff.add hint_β).congr_fun hpt hU.measurableSet).add hint_rhs
    exact hsub.congr_fun (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) hU.measurableSet
  rw [integral_sub hint_lhs hint_rhs] at hsum_int_zero
  linarith

end HypersurfaceRigidity
