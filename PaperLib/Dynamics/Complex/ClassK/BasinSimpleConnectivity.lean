/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Dynamics.Complex.ClassK.SuperattractingBasin

import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.Dynamics.Complex.ClassK.Surrounding
import PaperLib.Dynamics.Complex.Multiplier.Basin
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Covering.Degree
import TauCeti.Topology.Covering.Proper

/-!
# Simple Connectivity of Immediate Superattracting Basins

Holomorphic covering and exhaustion theory for simple connectivity of immediate superattracting
basins of bundled finite holomorphic self-maps of the Riemann sphere `OnePoint ℂ` under standard
Lean axioms (building on `PaperLib.Dynamics.Complex.ClassK.SuperattractingBasin`):

1. **Simple connectivity of immediate superattracting basins without other critical points**: when
   $\infty$ lies in the spherical Julia set and a finite superattracting fixed point $\zeta \in
   \mathbb{C}$ is the unique critical point in its immediate basin, an inductive exhaustion by
   preimage components of a small contracting coordinate disc is biholomorphic to the unit disc at
   every stage via analytic continuation along paths and proper covering theory, showing that the
   entire immediate basin is simply connected.
2. **Concrete quadratic base witness**: explicit identification and simple connectivity of the
   immediate basin of $0$ under `Dynamics.sqSphere`.

## Main results

* `PaperLib.Dynamics.isSimplyConnected_immediateBasin_of_no_other_criticalPt`
* `PaperLib.Dynamics.immediateBasin_sqSphere_zero`,
  `PaperLib.Dynamics.isSimplyConnected_immediateBasin_sqSphere_zero`

## References

* J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, §9, ISBN 978-0-691-12488-9.
* A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*, Graduate
  Texts in Mathematics 132, Springer-Verlag, New York, 1991, Chapter 9,
  ISBN 978-0-387-97589-4.
* L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext: Tracts in Mathematics,
  Springer-Verlag, New York, 1993, Chapter III, ISBN 978-0-387-97942-7.
-/

open Dynamics Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

namespace PaperLib.Dynamics

public section

/-! ### Section 1: Simple Connectivity of Immediate Superattracting Basins -/

section MilnorSimplyConnected

private noncomputable def homeomorphImageCoe (V : Set ℂ) : ↥V ≃ₜ ↥(OnePoint.some '' V) where
  toFun z := ⟨(z.1 : OnePoint ℂ), ⟨z.1, z.2, rfl⟩⟩
  invFun x := ⟨OnePoint.affineChart x.1, by
    obtain ⟨z, hz, hzx⟩ := x.2; rw [← hzx, OnePoint.affineChart_coe]; exact hz⟩
  left_inv z := Subtype.ext (OnePoint.affineChart_coe z.1)
  right_inv x := Subtype.ext (by obtain ⟨z, _, hzx⟩ := x.2; simp [← hzx])
  continuous_toFun :=
    Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((OnePoint.affineChart.continuousOn.mono fun x hx ↦ by
      obtain ⟨z, _, hzx⟩ := hx
      simp [← hzx, OnePoint.affineChart_source]).comp_continuous
      continuous_subtype_val Subtype.coe_prop) _

private lemma isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
  (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩

private lemma isSimplyConnected_image_coe {V : Set ℂ} (hV : IsSimplyConnected V) :
    IsSimplyConnected (OnePoint.some '' V) := by
  have : SimplyConnectedSpace ↥V := hV
  exact (homeomorphImageCoe V).symm.toHomotopyEquiv.simplyConnectedSpace

private lemma isSimplyConnected_of_monotone_iUnion {V : Set ℂ} {W : ℕ → Set ℂ}
    (hV_open : IsOpen V) (hV_conn : IsConnected V)
    (hW_open : ∀ n, IsOpen (W n)) (hW_mono : Monotone W)
    (hW_union : (⋃ n, W n) = V) (hW_sc : ∀ n, IsSimplyConnected (W n)) :
    IsSimplyConnected V := by
  have hWn_hull : ∀ n : ℕ, TauCeti.filledHull (W n) ⊆ W n := fun n ↦
    (hW_sc n).filledHull_subset (hW_open n)
  have hV_hull : TauCeti.filledHull V ⊆ V := fun a ha ↦ by
    by_contra haV
    obtain ⟨G, -, haG, hGc, hGV⟩ :=
      hV_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
        (Metric.isCompact_of_isClosed_isBounded hV_open.isClosed_compl.connectedComponentIn
          (TauCeti.mem_filledHull_iff.mp ha))
    have hfrV : frontier G ⊆ ⋃ n, W n := hW_union.symm ▸ fun z hz ↦
      by_contra fun hzV ↦ disjoint_left.mp hGV hz hzV
    have hfr_cpt : IsCompact (frontier G) :=
      hGc.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_finite_subcover W hW_open hfrV
    let N : ℕ := s.sup id
    have hfr_WN : frontier G ⊆ W N := hs_cov.trans <| iUnion₂_subset fun n hn ↦
      hW_mono (Finset.le_sup (f := id) hn)
    have ha_fh : a ∈ TauCeti.filledHull (frontier G) :=
      TauCeti.subset_filledHull_of_frontier_subset (hGc.isBounded.subset subset_closure)
        subset_rfl (haG (mem_connectedComponentIn haV))
    exact haV (hW_union ▸ subset_iUnion W N (hWn_hull N (TauCeti.filledHull_mono hfr_WN ha_fh)))
  exact TauCeti.isSimplyConnected_of_filledHull_subset hV_open hV_conn hV_hull

private lemma local_pow_branch_eq {h : ℂ → ℂ} {e : OpenPartialHomeomorph ℂ ℂ} {k : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (he_an : AnalyticOnNhd ℂ e e.source)
    (he_pow : ∀ z ∈ e.source, h z = (e z) ^ k) {w₁ : ℂ} (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) δ)
    {Ψ : ℂ → ℂ} (hΨ_an : AnalyticAt ℂ Ψ w₁) (hΨ_src : Ψ w₁ ∈ e.source)
    (hΨ_eq : (h ∘ Ψ) =ᶠ[𝓝 w₁] (· ^ k)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ k = 1 ∧ Ψ =ᶠ[𝓝 w₁] fun w ↦ e.symm (ω * w) := by
  let u : ℂ → ℂ := e ∘ Ψ
  have hu_an : AnalyticAt ℂ u w₁ := (he_an _ hΨ_src).comp hΨ_an
  obtain ⟨ρ₁, hρ₁, hu_nhd⟩ := hu_an.exists_ball_analyticOnNhd
  have hev_all : ∀ᶠ w in 𝓝 w₁, w ∈ Metric.ball (0 : ℂ) δ ∧ Ψ w ∈ e.source ∧ (u w) ^ k = w ^ k := by
    filter_upwards [isOpen_ball.mem_nhds hw₁,
      hΨ_an.continuousAt.tendsto.eventually (e.open_source.mem_nhds hΨ_src), hΨ_eq]
      with w hwd hws he
    exact ⟨hwd, hws, (he_pow (Ψ w) hws).symm.trans he⟩
  obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_all
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hex_w₂ : ∃ w₂ ∈ Metric.ball w₁ ρ, w₂ ≠ 0 := by
    by_cases hw₁0 : w₁ = 0
    · refine ⟨((ρ / 2 : ℝ) : ℂ), ?_, Complex.ofReal_ne_zero.mpr (half_pos hρ).ne'⟩
      rw [hw₁0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ
    · exact ⟨w₁, mem_ball_self hρ, hw₁0⟩
  obtain ⟨w₂, hw₂_ball, hw₂_ne⟩ := hex_w₂
  let r₂ : ℝ := min (ρ - dist w₂ w₁) ‖w₂‖
  have hr₂ : 0 < r₂ := lt_min (sub_pos.mpr (mem_ball.mp hw₂_ball)) (norm_pos_iff.mpr hw₂_ne)
  have hB₂_sub : Metric.ball w₂ r₂ ⊆ Metric.ball w₁ ρ := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w w₂ w₁, min_le_left (ρ - dist w₂ w₁) ‖w₂‖]
  have hB₂_ne : ∀ w ∈ Metric.ball w₂ r₂, w ≠ 0 := fun w hw h0 ↦ by
    have hd : dist w w₂ < ‖w₂‖ := (mem_ball.mp hw).trans_le (min_le_right _ _)
    rw [h0, dist_zero_left] at hd; exact hd.false
  let q : ℂ → ℂ := fun w ↦ u w / w
  let ω : ℂ := q w₂
  have hqk : ∀ w ∈ Metric.ball w₂ r₂, (q w) ^ k = 1 := fun w hw ↦ by
    rw [div_pow, (hρ₂_sub (ball_subset_ball (min_le_right _ _) (hB₂_sub hw))).2.2,
      div_self (pow_ne_zero k (hB₂_ne w hw))]
  have hωk : ω ^ k = 1 := hqk w₂ (mem_ball_self hr₂)
  have hω_norm : ‖ω‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by omega : k ≠ 0)).mp
      (by rw [← norm_pow, hωk, norm_one])
  have hq_diff : DifferentiableOn ℂ q (Metric.ball w₂ r₂) := fun w hw ↦
    (((hu_nhd _ (ball_subset_ball (min_le_left _ _) (hB₂_sub hw))).differentiableAt).div
      differentiableAt_id (hB₂_ne w hw)).differentiableWithinAt
  have hq_const : ∀ w ∈ Metric.ball w₂ r₂, q w = ω := fun w hw ↦ by
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball w₂ r₂) hq_diff (fun z hz ↦ ?_)
      hw (mem_ball_self hr₂)
    have hqz : DifferentiableAt ℂ q z := (hq_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hd1 : deriv (fun w ↦ (q w) ^ k) z = (k : ℂ) * (q z) ^ (k - 1) * deriv q z := by
      rw [deriv_fun_pow hqz k]
    have hqk_ev : (fun w ↦ (q w) ^ k) =ᶠ[𝓝 z] Function.const _ (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hqk
    have hd2 : deriv (fun w ↦ (q w) ^ k) z = 0 :=
      hqk_ev.deriv_eq.trans (deriv_const z (1 : ℂ))
    have hmul0 := hd1.symm.trans hd2
    have hqz_ne : q z ≠ 0 := fun h0 ↦ by
      have := hqk z hz; rw [h0, zero_pow (by omega : k ≠ 0)] at this; exact zero_ne_one this
    have hd0 : deriv q z = 0 := by
      rcases mul_eq_zero.mp hmul0 with hleft | hd0
      · exact False.elim (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (pow_ne_zero _ hqz_ne) hleft)
      · exact hd0
    have hfd := (hd0 ▸ hqz.hasDerivAt).hasFDerivAt.fderiv
    rw [fderivWithin_of_isOpen isOpen_ball hz, hfd]
    ext; simp
  have hu_eq_B₂ : u =ᶠ[𝓝 w₂] fun w ↦ ω * w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₂)] with w hw
    exact (div_eq_iff (hB₂_ne w hw)).mp (hq_const w hw)
  have hu_eq_B₁ := (hu_nhd.mono
    (ball_subset_ball (min_le_left _ _))).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ ↦ analyticAt_const.mul analyticAt_id) (convex_ball w₁ ρ).isPreconnected
      hw₂_ball hu_eq_B₂
  refine ⟨ω, hω_norm, hωk, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
  have hws : Ψ w ∈ e.source := (hρ₂_sub (ball_subset_ball (min_le_right _ _) hw)).2.1
  have heq_u : e (Ψ w) = ω * w := hu_eq_B₁ hw
  rw [← heq_u, e.left_inv hws]

private lemma exists_local_lift_branch {W : Set ℂ} {ζ : ℂ} {k : ℕ} {h : ℂ → ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} {δ : ℝ} (hW_open : IsOpen W) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hh_an : AnalyticOnNhd ℂ h W) (hhζ : h ζ = 0)
    (hh_reg : ∀ z ∈ W, z ≠ ζ → deriv h z ≠ 0)
    (he_sub : e.source ⊆ W) (he_an : AnalyticOnNhd ℂ e e.source)
    (he_symm_an : AnalyticOnNhd ℂ e.symm e.target) (hball_t : Metric.ball (0 : ℂ) δ ⊆ e.target)
    (he_pow : ∀ z ∈ e.source, h z = (e z) ^ k) (hζ_esrc : ζ ∈ e.source)
    {w_star z_star : ℂ} (hw_star : w_star ∈ Metric.ball (0 : ℂ) 1) (hz_star : z_star ∈ W)
    (hhz : h z_star = w_star ^ k) :
    ∃ (r : ℝ) (Uz : Set ℂ), 0 < r ∧ Metric.ball w_star r ⊆ Metric.ball (0 : ℂ) 1 ∧
      IsOpen Uz ∧ z_star ∈ Uz ∧ Uz ⊆ W ∧
      ∀ w₁ ∈ Metric.ball w_star r, ∀ Ψ : ℂ → ℂ,
        AnalyticAt ℂ Ψ w₁ → Ψ w₁ ∈ Uz → (h ∘ Ψ) =ᶠ[𝓝 w₁] (· ^ k) →
        ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (Metric.ball w_star r) ∧
          (∀ w ∈ Metric.ball w_star r, Φ w ∈ W ∧ h (Φ w) = w ^ k) ∧ Ψ =ᶠ[𝓝 w₁] Φ := by
  by_cases hne : z_star = ζ
  · subst hne
    have hw0 : w_star = 0 := eq_zero_of_pow_eq_zero (hhz.symm.trans hhζ)
    subst hw0
    let r : ℝ := min δ 1
    have hr : 0 < r := lt_min hδ zero_lt_one
    refine ⟨r, e.source, hr, ball_subset_ball (min_le_right _ _), e.open_source, hζ_esrc, he_sub,
      fun w₁ hw₁ Ψ hΨ_an hΨ_src hΨ_eq ↦ ?_⟩
    obtain ⟨ω, hω_norm, hωk, hΨ_ev⟩ := local_pow_branch_eq hk he_an he_pow
      (ball_subset_ball (min_le_left _ _) hw₁) hΨ_an hΨ_src hΨ_eq
    have hmem : ∀ w ∈ Metric.ball (0 : ℂ) r, ω * w ∈ e.target := fun w hw ↦ hball_t (by
      rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]
      exact (mem_ball_zero_iff.mp hw).trans_le (min_le_left _ _))
    refine ⟨fun w ↦ e.symm (ω * w), fun w hw ↦ ?_, fun w hw ↦ ?_, hΨ_ev⟩
    · exact (he_symm_an _ (hmem w hw)).comp (analyticAt_const.mul analyticAt_id)
    · refine ⟨he_sub (e.map_target (hmem w hw)), ?_⟩
      rw [he_pow _ (e.map_target (hmem w hw)), e.right_inv (hmem w hw), mul_pow, hωk, one_mul]
  · obtain ⟨ez, hez_coe, hz_esrc, hez_sub, -, hez_symm_an⟩ :=
      (hh_an z_star hz_star).exists_openPartialHomeomorph
        ((hh_an z_star hz_star).hasStrictDerivAt.hasStrictFDerivAt_equiv
          (hh_reg z_star hz_star hne)).hasFDerivAt.fderiv (hW_open.mem_nhds hz_star)
    have hw_t : w_star ^ k ∈ ez.target := by
      rw [← hhz, ← hez_coe]; exact ez.map_source hz_esrc
    have hpre : Metric.ball (0 : ℂ) 1 ∩ (fun w : ℂ ↦ w ^ k) ⁻¹' ez.target ∈ 𝓝 w_star :=
      Filter.inter_mem (isOpen_ball.mem_nhds hw_star)
        ((continuous_pow k).continuousAt.preimage_mem_nhds (ez.open_target.mem_nhds hw_t))
    obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
    refine ⟨r, ez.source, hr, fun w hw ↦ (hr_sub hw).1, ez.open_source, hz_esrc, hez_sub,
      fun w₁ _ Ψ hΨ_an hΨ_src hΨ_eq ↦ ⟨fun w ↦ ez.symm (w ^ k), fun w hw ↦
        (hez_symm_an (w ^ k) (hr_sub hw).2).comp (f := fun u : ℂ ↦ u ^ k)
          (analyticAt_id.pow k), fun w hw ↦ ?_, ?_⟩⟩
    · refine ⟨hez_sub (ez.map_target (hr_sub hw).2), ?_⟩
      rw [← hez_coe]; exact ez.right_inv (hr_sub hw).2
    · filter_upwards [hΨ_an.continuousAt.tendsto.eventually (ez.open_source.mem_nhds hΨ_src),
        hΨ_eq] with w hws hw_eq
      have h1 : ez (Ψ w) = w ^ k := by rwa [hez_coe]
      rw [← h1, ez.left_inv hws]

private lemma exists_continuation_along_ball {W : Set ℂ} {ζ : ℂ} {k : ℕ} {h : ℂ → ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} {δ : ℝ} (hW_open : IsOpen W) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hh_an : AnalyticOnNhd ℂ h W) (hhζ : h ζ = 0)
    (hh_prop : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K → IsCompact (W ∩ h ⁻¹' K))
    (hh_reg : ∀ z ∈ W, z ≠ ζ → deriv h z ≠ 0)
    (he_sub : e.source ⊆ W) (he_an : AnalyticOnNhd ℂ e e.source)
    (he_symm_an : AnalyticOnNhd ℂ e.symm e.target) (hball_t : Metric.ball (0 : ℂ) δ ⊆ e.target)
    (he_pow : ∀ z ∈ e.source, h z = (e z) ^ k) (hζ_esrc : ζ ∈ e.source)
    {γ : unitInterval → ℂ} (hγ : Continuous γ) (hγ_mem : ∀ t, γ t ∈ Metric.ball (0 : ℂ) 1)
    (hγ0 : γ 0 = 0) :
    ∃ F : unitInterval → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ univ ∧
      F 0 =ᶠ[𝓝 0] e.symm ∧ F 1 (γ 1) ∈ W ∧ (h ∘ F 1) =ᶠ[𝓝 (γ 1)] (· ^ k) := by
  let c : ℝ → ℂ := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
  have hc_cont : Continuous c := hγ.comp continuous_projIcc
  have hc_mem : ∀ t, c t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ hγ_mem _
  have hc0 : c 0 = 0 := by simpa [c] using hγ0
  let Good : ℝ → Prop := fun T ↦ ∃ F : ℝ → ℂ → ℂ,
    TauCeti.IsAnalyticContinuationAlong F c (Set.Icc 0 T) ∧ F 0 =ᶠ[𝓝 0] e.symm ∧
      ∀ t ∈ Set.Icc 0 T, F t (c t) ∈ W ∧ (h ∘ F t) =ᶠ[𝓝 (c t)] (· ^ k)
  have hGood_mono : ∀ {T' T : ℝ}, 0 ≤ T' → T' ≤ T → Good T → Good T' := by
    rintro T' T _ hle ⟨F, hF, hF0, hFp⟩
    exact ⟨F, hF.mono (Set.Icc_subset_Icc_right hle), hF0,
      fun t ht ↦ hFp t (Set.Icc_subset_Icc_right hle ht)⟩
  let S : Set ℝ := {T ∈ Set.Icc (0 : ℝ) 1 | Good T}
  have h0_mem : Metric.ball (0 : ℂ) δ ∈ 𝓝 (c 0) := by
    rw [hc0]; exact isOpen_ball.mem_nhds (mem_ball_self hδ)
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hc_cont.continuousAt.preimage_mem_nhds h0_mem)
  let T₀ : ℝ := min 1 (η₀ / 2)
  have hT₀_pos : 0 < T₀ := lt_min zero_lt_one (half_pos hη₀)
  have hT₀_S : T₀ ∈ S := by
    have hc_mem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T₀, c t ∈ Metric.ball (0 : ℂ) δ := fun t ht ↦
      hη₀_sub (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans_lt ((min_le_right 1 (η₀ / 2)).trans_lt (half_lt_self hη₀)))
    refine ⟨⟨hT₀_pos.le, min_le_left _ _⟩, fun _ ↦ e.symm, ?_, .rfl, fun t ht ↦ ?_⟩
    · exact .of_differentiableOn (U := Metric.ball (0 : ℂ) δ) isOpen_ball
        (fun w hw ↦ (he_symm_an w (hball_t hw)).differentiableAt.differentiableWithinAt)
        hc_cont.continuousOn hc_mem_Icc
    · have hct : c t ∈ Metric.ball (0 : ℂ) δ := hc_mem_Icc t ht
      refine ⟨he_sub (e.map_target (hball_t hct)), ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hct] with w hw
      change h (e.symm w) = w ^ k
      rw [he_pow _ (e.map_target (hball_t hw)), e.right_inv (hball_t hw)]
  have hS_ne : S.Nonempty := ⟨T₀, hT₀_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hT ↦ hT.1.2⟩
  let t_star : ℝ := sSup S
  have ht_pos : 0 < t_star := hT₀_pos.trans_le (le_csSup hS_bdd hT₀_S)
  have ht_le1 : t_star ≤ 1 := csSup_le hS_ne fun _ hT ↦ hT.1.2
  have hGood_lt : ∀ t, 0 ≤ t → t < t_star → Good t := fun t ht0 ht_lt ↦ by
    obtain ⟨T, hTS, htT⟩ := exists_lt_of_lt_csSup hS_ne ht_lt
    exact hGood_mono ht0 htT.le hTS.2
  let t_seq : ℕ → ℝ := fun m ↦ t_star * (1 - 1 / (m + 2 : ℝ))
  have ht_seq_mem : ∀ m : ℕ, 0 < t_seq m ∧ t_seq m < t_star := fun m ↦ by
    have hdiv_pos : 0 < 1 / (m + 2 : ℝ) := by positivity
    have hdiv_lt1 : 1 / (m + 2 : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨mul_pos ht_pos (sub_pos.mpr hdiv_lt1),
      mul_lt_of_lt_one_right ht_pos (by linarith)⟩
  have ht_seq_lim : Tendsto t_seq atTop (𝓝 t_star) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / (m + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / (m + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    simpa [t_seq] using h1.const_mul t_star
  choose Fm hFm_cont hFm0 hFm_prop using fun m ↦
    hGood_lt (t_seq m) (ht_seq_mem m).1.le (ht_seq_mem m).2
  let z_seq : ℕ → ℂ := fun m ↦ Fm m (t_seq m) (c (t_seq m))
  let K₀ : Set ℂ := range fun s : unitInterval ↦ (γ s) ^ k
  have hK₀_cpt : IsCompact K₀ := isCompact_range (hγ.pow k)
  have hK₀_sub : K₀ ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨s, rfl⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hγ_mem s)) (by omega)
  have hL_cpt : IsCompact (W ∩ h ⁻¹' K₀) := hh_prop K₀ hK₀_sub hK₀_cpt
  have hz_mem_L : ∀ m : ℕ, z_seq m ∈ W ∩ h ⁻¹' K₀ := fun m ↦ by
    have hp := hFm_prop m (t_seq m) ⟨(ht_seq_mem m).1.le, le_rfl⟩
    exact ⟨hp.1, Set.projIcc 0 1 zero_le_one (t_seq m), hp.2.self_of_nhds.symm⟩
  obtain ⟨z_star, hz_star_L, φ, hφ, hz_lim⟩ := hL_cpt.isSeqCompact hz_mem_L
  have hhz_star : h z_star = (c t_star) ^ k := by
    have h1 : Tendsto (fun m ↦ h (z_seq (φ m))) atTop (𝓝 (h z_star)) :=
      ((hh_an z_star hz_star_L.1).continuousAt.tendsto).comp hz_lim
    have h2 : Tendsto (fun m ↦ (c (t_seq (φ m))) ^ k) atTop (𝓝 ((c t_star) ^ k)) :=
      ((hc_cont.pow k).continuousAt.tendsto.comp ht_seq_lim).comp hφ.tendsto_atTop
    refine tendsto_nhds_unique h1 (h2.congr fun m ↦ ?_)
    exact ((hFm_prop (φ m) (t_seq (φ m)) ⟨(ht_seq_mem (φ m)).1.le, le_rfl⟩).2.self_of_nhds).symm
  obtain ⟨r, Uz, hr, -, hUz_open, hz_Uz, -, hlift⟩ :=
    exists_local_lift_branch hW_open hk hδ hh_an hhζ hh_reg he_sub he_an he_symm_an hball_t
      he_pow hζ_esrc (hc_mem t_star) hz_star_L.1 hhz_star
  obtain ⟨η₁, hη₁, hη₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hc_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)))
  let η : ℝ := min η₁ t_star
  have hη : 0 < η := lt_min hη₁ ht_pos
  have hev_m : ∀ᶠ m in atTop, t_star - η < t_seq (φ m) ∧ z_seq (φ m) ∈ Uz :=
    (((ht_seq_lim.comp hφ.tendsto_atTop).eventually (eventually_gt_nhds (by linarith))).and
      (hz_lim.eventually (hUz_open.mem_nhds hz_Uz)))
  obtain ⟨m, ht₀_gt, hz₀_Uz⟩ := hev_m.exists
  let t₀ : ℝ := t_seq (φ m)
  let t₁ : ℝ := min 1 (t_star + η / 2)
  have ht₀_lt : t₀ < t_star := (ht_seq_mem (φ m)).2
  have ht₀_pos : 0 < t₀ := (ht_seq_mem (φ m)).1
  have ht₀_le_t₁ : t₀ ≤ t₁ := ht₀_lt.le.trans (le_min ht_le1 (by linarith))
  have hc_in_r : ∀ s ∈ Set.Icc t₀ t₁, c s ∈ Metric.ball (c t_star) r := fun s hs ↦
    hη₁_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hhi : s ≤ t_star + η / 2 := hs.2.trans (min_le_right _ _)
      exact ⟨by linarith [hs.1, min_le_left η₁ t_star], by linarith [min_le_left η₁ t_star]⟩)
  obtain ⟨Φ, hΦ_an, hΦ_prop, hΦ_ev⟩ := hlift (c t₀) (hc_in_r t₀ ⟨le_rfl, ht₀_le_t₁⟩)
    (Fm (φ m) t₀) ((hFm_cont (φ m)).analyticAt t₀ ⟨ht₀_pos.le, le_rfl⟩) hz₀_Uz
    ((hFm_prop (φ m) t₀ ⟨ht₀_pos.le, le_rfl⟩).2)
  let F_ext : ℝ → ℂ → ℂ := fun t ↦ if t ≤ t₀ then Fm (φ m) t else Φ
  have hcont_left : TauCeti.IsAnalyticContinuationAlong F_ext c (Set.Icc 0 t₀) :=
    (hFm_cont (φ m)).congr fun t ht ↦ by
      have hle : t ≤ t₀ := ht.2; simp [F_ext, hle]
  have hcont_right : TauCeti.IsAnalyticContinuationAlong F_ext c (Set.Icc t₀ t₁) := by
    refine (TauCeti.IsAnalyticContinuationAlong.of_differentiableOn isOpen_ball
      (fun w hw ↦ (hΦ_an w hw).differentiableAt.differentiableWithinAt) hc_cont.continuousOn
      hc_in_r).congr fun t ht ↦ ?_
    dsimp only [F_ext]
    split_ifs with hle
    · obtain rfl : t = t₀ := le_antisymm hle ht.1
      exact hΦ_ev
    · exact .rfl
  have hcont_all : TauCeti.IsAnalyticContinuationAlong F_ext c (Set.Icc 0 t₁) := by
    rw [← Set.Icc_union_Icc_eq_Icc ht₀_pos.le ht₀_le_t₁]
    exact hcont_left.union hcont_right isClosed_Icc isClosed_Icc
  have ht₁_S : t₁ ∈ S := by
    refine ⟨⟨ht₀_pos.le.trans ht₀_le_t₁, min_le_left _ _⟩, F_ext, hcont_all, ?_, fun t ht ↦ ?_⟩
    · simp only [F_ext, ht₀_pos.le, ↓reduceIte]; exact hFm0 (φ m)
    · dsimp only [F_ext]; split_ifs with hle
      · exact hFm_prop (φ m) t ⟨ht.1, hle⟩
      · have hct := hc_in_r t ⟨le_of_not_ge hle, ht.2⟩
        exact ⟨(hΦ_prop (c t) hct).1,
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hct) fun w hw ↦ (hΦ_prop w hw).2⟩
  have ht₁_le : t₁ ≤ t_star := le_csSup hS_bdd ht₁_S
  have ht_eq1 : t_star = 1 := le_antisymm ht_le1 (by
    by_contra hlt1
    have : t_star < t₁ := lt_min (not_le.mp hlt1) (by linarith)
    linarith)
  have ht₁_eq1 : t₁ = 1 := by
    dsimp only [t₁]; rw [ht_eq1]; exact min_eq_left (by linarith)
  rw [ht₁_eq1] at hcont_all ht₁_S
  have hc_sub : c ∘ (Subtype.val : unitInterval → ℝ) = γ :=
    funext fun s ↦ congrArg γ (Set.projIcc_val zero_le_one s)
  refine ⟨F_ext ∘ Subtype.val, hc_sub ▸ hcont_all.reparam continuous_subtype_val.continuousOn
    (fun s _ ↦ s.2), ?_, ?_⟩
  · simpa [Function.comp_apply, F_ext, ht₀_pos.le] using hFm0 (φ m)
  · have h1_not_le : ¬ (1 : ℝ) ≤ t₀ := not_le.mpr (ht_eq1 ▸ ht₀_lt)
    have hc1 : c 1 = γ 1 := congrFun hc_sub (1 : unitInterval)
    have hF1 : (F_ext ∘ (Subtype.val : unitInterval → ℝ)) (1 : unitInterval) = Φ := by
      change (if (1 : ℝ) ≤ t₀ then Fm (φ m) 1 else Φ) = Φ
      simp [h1_not_le]
    rw [hF1, ← hc1]
    have hc1_r : c 1 ∈ Metric.ball (c t_star) r := by
      have h1_mem : (1 : ℝ) ∈ Set.Icc t₀ t₁ := by
        rw [ht₁_eq1]; exact ⟨ht₀_lt.le.trans ht_le1, le_rfl⟩
      exact hc_in_r 1 h1_mem
    exact ⟨(hΦ_prop (c 1) hc1_r).1,
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hc1_r) fun w hw ↦ (hΦ_prop w hw).2⟩

private lemma exists_biholomorph_ball_of_proper_branched_cover
    {W : Set ℂ} {ζ : ℂ} {k : ℕ} {h : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hζW : ζ ∈ W) (hk : 2 ≤ k)
    (hh_an : AnalyticOnNhd ℂ h W) (hh_maps : MapsTo h W (Metric.ball 0 1)) (hhζ : h ζ = 0)
    (hh_prop : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K → IsCompact (W ∩ h ⁻¹' K))
    (hh_ord : analyticOrderAt (fun z ↦ h z - h ζ) ζ = k)
    (hh_reg : ∀ z ∈ W, z ≠ ζ → deriv h z ≠ 0) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      BijOn ψ (Metric.ball 0 1) W ∧ ψ 0 = ζ := by
  obtain ⟨e, hζ_esrc, heζ, he_sub, he_an, he_symm_an, he_pow0⟩ :=
    (hh_an ζ hζW).exists_openPartialHomeomorph_sub_eq_pow (by omega : 0 < k) hh_ord
      (hW_open.mem_nhds hζW)
  have he_pow : ∀ z ∈ e.source, h z = (e z) ^ k := fun z hz ↦ by
    simpa [hhζ] using he_pow0 z hz
  obtain ⟨δ, hδ, hball_t⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (e.open_target.mem_nhds (heζ ▸ e.map_source hζ_esrc))
  have hcont_in : TauCeti.ContinuesInside e.symm (Metric.ball 0 1) 0 :=
    TauCeti.ContinuesInside.of_forall fun γ hγ hγ_mem hγ0 ↦ by
      obtain ⟨F, hF, hF0, -⟩ := exists_continuation_along_ball hW_open hk hδ hh_an hhζ hh_prop
        hh_reg he_sub he_an he_symm_an hball_t he_pow hζ_esrc hγ hγ_mem hγ0
      exact TauCeti.continuesAlong_iff_exists.mpr ⟨F, hF, hγ0 ▸ hF0⟩
  obtain ⟨ψ, hψ_an, hψ_germ⟩ := hcont_in.exists_analyticOnNhd isOpen_ball
    isSimplyConnected_unitBall (mem_ball_self zero_lt_one)
  have hψ0 : ψ 0 = ζ := hψ_germ.self_of_nhds.trans (by rw [← heζ, e.left_inv hζ_esrc])
  have hψ_prop : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ w ∈ W ∧ h (ψ w) = w ^ k := fun w hw ↦ by
    let γw : unitInterval → ℂ := fun t ↦ (t : ℝ) • w
    have hγw_cont : Continuous γw := by fun_prop
    have hγw_mem : ∀ t : unitInterval, γw t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      calc (t : ℝ) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 := mem_ball_zero_iff.mp hw
    obtain ⟨F, hF, hF0, hF1W, hF1_eq⟩ := exists_continuation_along_ball hW_open hk hδ hh_an hhζ
      hh_prop hh_reg he_sub he_an he_symm_an hball_t he_pow hζ_esrc hγw_cont hγw_mem
      (zero_smul ℝ w)
    have hψ_cont : TauCeti.IsAnalyticContinuationAlong (fun _ ↦ ψ) γw univ :=
      .of_differentiableOn isOpen_ball hψ_an.differentiableOn hγw_cont.continuousOn fun t _ ↦
        hγw_mem t
    have hev1 : ψ =ᶠ[𝓝 (γw 1)] F 1 := hψ_cont.eventuallyEq hF isPreconnected_univ
      (mem_univ 0) (mem_univ 1) (by simpa [γw] using hψ_germ.trans hF0.symm)
    have hγw1 : γw 1 = w := one_smul ℝ w
    rw [hγw1] at hev1 hF1W hF1_eq
    exact ⟨hev1.self_of_nhds.symm ▸ hF1W, hev1.self_of_nhds ▸ hF1_eq.self_of_nhds⟩
  have hψ_deriv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv ψ w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [hψ_germ.deriv_eq]
      intro hd0
      have hid : (e ∘ e.symm) =ᶠ[𝓝 0] id := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
        exact e.right_inv (hball_t hz)
      have hd1 : deriv (e ∘ e.symm) 0 = 1 := by rw [hid.deriv_eq, deriv_id]
      have he_diff0 : DifferentiableAt ℂ e (e.symm 0) := by
        simpa [← heζ, e.left_inv hζ_esrc] using (he_an ζ hζ_esrc).differentiableAt
      rw [deriv_comp 0 he_diff0
        (he_symm_an 0 (hball_t (mem_ball_self hδ))).differentiableAt, hd0, mul_zero] at hd1
      exact zero_ne_one hd1
    · intro hd0
      have hcomp_ev : (h ∘ ψ) =ᶠ[𝓝 w] (· ^ k) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ (hψ_prop u hu).2
      have hd_pow : deriv (fun u : ℂ ↦ u ^ k) w = (k : ℂ) * w ^ (k - 1) := by simp
      have hd_comp : deriv (h ∘ ψ) w = 0 := by
        rw [deriv_comp w (hh_an (ψ w) (hψ_prop w hw).1).differentiableAt
          (hψ_an w hw).differentiableAt, hd0, mul_zero]
      rw [hcomp_ev.deriv_eq, hd_pow] at hd_comp
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))
        (pow_ne_zero _ hw0) hd_comp
  have hψ_lho : IsLocalHomeomorphOn ψ (Metric.ball 0 1) := fun w hw ↦ by
    obtain ⟨Θ, hΘ, hwΘ, -⟩ := (hψ_an w hw).exists_openPartialHomeomorph
      ((hψ_an w hw).hasStrictDerivAt.hasStrictFDerivAt_equiv
        (hψ_deriv_ne w hw)).hasFDerivAt.fderiv univ_mem
    exact ⟨Θ, hwΘ, hΘ.symm⟩
  let f_sub : ↥(Metric.ball (0 : ℂ) 1) → ℂ := ψ ∘ Subtype.val
  have hf_lho : IsLocalHomeomorphOn f_sub (f_sub ⁻¹' W) :=
    hψ_lho.comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun u _ ↦ u.2
  have hf_cpt : ∀ K ⊆ W, IsCompact K → IsCompact (f_sub ⁻¹' K) := fun K hKW hK ↦ by
    have hK_union_cpt : IsCompact (K ∪ {ζ}) := hK.union isCompact_singleton
    have hK_union_sub : K ∪ {ζ} ⊆ W := union_subset hKW (singleton_subset_iff.mpr hζW)
    obtain ⟨z_max, hz_max, hmax⟩ := hK_union_cpt.exists_isMaxOn ⟨ζ, Or.inr rfl⟩
      ((hh_an.continuousOn.mono hK_union_sub).norm)
    have hm_lt1 : ‖h z_max‖ < 1 := mem_ball_zero_iff.mp (hh_maps (hK_union_sub hz_max))
    let r : ℝ := (‖h z_max‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg (h z_max)]
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    let r' : ℝ := r ^ (k : ℝ)⁻¹
    have hr'_pos : 0 < r' := Real.rpow_pos_of_pos hr_pos _
    have hr'_pow : r' ^ k = r := Real.rpow_inv_natCast_pow hr_pos.le (by omega)
    have hr'_lt1 : r' < 1 := lt_of_pow_lt_pow_left₀ k zero_le_one
      (by rw [hr'_pow, one_pow]; exact hr_lt1)
    let C : Set ℂ := Metric.closedBall 0 r' ∩ ψ ⁻¹' K
    have hC_cl : IsClosed C :=
      (hψ_an.continuousOn.mono (closedBall_subset_ball hr'_lt1)).preimage_isClosed_of_isClosed
        isClosed_closedBall hK.isClosed
    have hC_cpt : IsCompact C :=
      (isCompact_closedBall (0 : ℂ) r').of_isClosed_subset hC_cl inter_subset_left
    refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    have himg : Subtype.val '' (f_sub ⁻¹' K) = C := by
      ext w; constructor
      · rintro ⟨⟨w, hw⟩, hwK, rfl⟩
        refine ⟨mem_closedBall_zero_iff.mpr ?_, hwK⟩
        refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hr'_pos.le ?_
        rw [hr'_pow, ← norm_pow, ← (hψ_prop w hw).2]
        have hle_max : ‖h (ψ w)‖ ≤ ‖h z_max‖ := hmax (Or.inl hwK)
        dsimp only [r]; linarith
      · rintro ⟨hwr', hwK⟩
        exact ⟨⟨w, closedBall_subset_ball hr'_lt1 hwr'⟩, hwK, rfl⟩
    rwa [himg]
  have hcov_on : IsCoveringMapOn f_sub W :=
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hW_open hf_lho hf_cpt
  let p := W.restrictPreimage f_sub
  have hp_cov : IsCoveringMap p := hcov_on.isCoveringMap_restrictPreimage
  have : PreconnectedSpace ↥W := (Subtype.connectedSpace hW_conn).toPreconnectedSpace
  have hcard_const : ∀ y : ↥W, Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {⟨ζ, hζW⟩}) := fun y ↦
    hp_cov.isLocallyConstant_natCard_fiber.apply_eq_of_preconnectedSpace y ⟨ζ, hζW⟩
  let x₀ : ↥(f_sub ⁻¹' W) := ⟨⟨0, mem_ball_self zero_lt_one⟩, by
    change ψ 0 ∈ W; rw [hψ0]; exact hζW⟩
  have hfib_ζ : p ⁻¹' {⟨ζ, hζW⟩} = {x₀} := by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; exact Subtype.ext hψ0⟩
    have hψx : ψ x.1.1 = ζ := congrArg Subtype.val hx
    have hpow0 : (x.1.1) ^ k = 0 := by
      rw [← (hψ_prop x.1.1 x.1.2).2, hψx, hhζ]
    exact Subtype.ext (Subtype.ext (eq_zero_of_pow_eq_zero hpow0))
  have hcard1 : ∀ y : ↥W, Nat.card (p ⁻¹' {y}) = 1 := fun y ↦ by
    rw [hcard_const y, hfib_ζ, Nat.card_coe_set_eq, Set.ncard_singleton]
  refine ⟨ψ, hψ_an.differentiableOn, ⟨fun w hw ↦ (hψ_prop w hw).1, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_,
    fun z hz ↦ ?_⟩, hψ0⟩
  · let y : ↥W := ⟨ψ w₁, (hψ_prop w₁ hw₁).1⟩
    let u₁ : ↥(p ⁻¹' {y}) := ⟨⟨⟨w₁, hw₁⟩, (hψ_prop w₁ hw₁).1⟩, rfl⟩
    let u₂ : ↥(p ⁻¹' {y}) := ⟨⟨⟨w₂, hw₂⟩, (hψ_prop w₂ hw₂).1⟩, Subtype.ext heq.symm⟩
    obtain ⟨u₀, hu₀⟩ := Nat.card_eq_one_iff_exists.mp (hcard1 y)
    exact congrArg (fun u : ↥(p ⁻¹' {y}) ↦ u.1.1.1) ((hu₀ u₁).trans (hu₀ u₂).symm)
  · let y : ↥W := ⟨z, hz⟩
    obtain ⟨⟨⟨⟨w, hw⟩, _⟩, hwy⟩, _⟩ := Nat.card_eq_one_iff_exists.mp (hcard1 y)
    exact ⟨w, hw, congrArg Subtype.val hwy⟩

/-- **Simple connectivity of an immediate superattracting basin without other critical points**:
if $\infty \in \mathcal{J}(\emptyset, f)$, $\zeta \in \mathbb{C}$ is a superattracting fixed point
($f(\zeta) = \zeta$, $\mathrm{mult}_f(\zeta) \ge 2$), and every $x \ne \zeta$ in
`immediateBasin f (ζ : OnePoint ℂ)` has local multiplicity $1$, then
`immediateBasin f (ζ : OnePoint ℂ)` is simply connected. -/
theorem isSimplyConnected_immediateBasin_of_no_other_criticalPt
    (f : TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hinf_J : (∞ : OnePoint ℂ) ∈ sphereJuliaSet ∅ f)
    {ζ : ℂ} (hζ_fix : f (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ))
    (hζ_mult : 2 ≤ TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ))
    (hno_crit : ∀ x ∈ immediateBasin f (ζ : OnePoint ℂ),
      x ≠ (ζ : OnePoint ℂ) → TauCeti.RiemannSurface.localMultiplicity f x = 1) :
    IsSimplyConnected (immediateBasin f (ζ : OnePoint ℂ)) := by
  let U := immediateBasin f (ζ : OnePoint ℂ)
  have hζ_attr : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (ζ : OnePoint ℂ) (1 : ℂ)) < 1 := by
    rw [mfderiv_eq_zero_of_two_le_localMultiplicity f hζ_mult]
    exact zero_lt_one.trans_eq' (norm_zero (E := ℂ)).symm
  have hattr_b := isAttractingBasin_immediateBasin_of_two_le_localMultiplicity f hζ_fix hζ_mult
  have hinv := hattr_b.1
  have hinf_notU : (∞ : OnePoint ℂ) ∉ U := fun h ↦ hinf_J (hinv.1.subset_sphereFatouSet h)
  let V : Set ℂ := OnePoint.some ⁻¹' U
  have hUV : OnePoint.some '' V = U := Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ by
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf_notU (h ▸ hx))
    exact ⟨z, hx, rfl⟩
  have hV_open : IsOpen V := hinv.1.isOpen.preimage OnePoint.continuous_coe
  have hζU : (ζ : OnePoint ℂ) ∈ U :=
    mem_connectedComponentIn (mem_sphereFatouSet_of_fixedPt_two_le_localMultiplicity f
      hζ_fix hζ_mult)
  have hζV : ζ ∈ V := hζU
  have hV_conn : IsConnected V := by
    have : ConnectedSpace ↥(OnePoint.some '' V) :=
      Subtype.connectedSpace (hUV.symm ▸ hinv.1.isConnected)
    have : ConnectedSpace ↥V := (homeomorphImageCoe V).symm.surjective.connectedSpace
      (homeomorphImageCoe V).symm.continuous
    exact isConnected_iff_connectedSpace.mpr inferInstance
  let g : ℂ → ℂ := OnePoint.affineChart ∘ f ∘ OnePoint.some
  have hg_coe : ∀ z ∈ V, f (z : OnePoint ℂ) = ((g z : ℂ) : OnePoint ℂ) ∧ g z ∈ V := fun z hz ↦ by
    have hfzU : f (z : OnePoint ℂ) ∈ U := hinv.2 hz
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf_notU (h ▸ hfzU))
    have hgu : g z = u := by simp [g, ← hu]
    refine ⟨by rw [← hu, hgu], ?_⟩
    change g z ∈ OnePoint.some ⁻¹' U
    rw [mem_preimage, hgu, hu]; exact hfzU
  have hg_maps : MapsTo g V V := fun z hz ↦ (hg_coe z hz).2
  have hg_iter_coe : ∀ z ∈ V, ∀ m : ℕ, f^[m] (z : OnePoint ℂ) = ((g^[m] z : ℂ) : OnePoint ℂ) := by
    intro z hz m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply' f m, ih, (hg_coe _ (hg_maps.iterate m hz)).1,
        ← Function.iterate_succ_apply' g m]
  have hg_diff : DifferentiableOn ℂ g V := fun z hz ↦ by
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ f (w : OnePoint ℂ)) z :=
      (f.holomorphic _).comp z (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)
    have hne : f (z : OnePoint ℂ) ≠ ∞ := (hg_coe z hz).1 ▸ OnePoint.coe_ne_infty _
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (((OnePoint.mdifferentiableAt_iff_of_ne_infty
        (f := fun w : ℂ ↦ f (w : OnePoint ℂ)) hne).mp hcomp).2)).differentiableWithinAt
  have hgζ : g ζ = ζ := by simp [g, hζ_fix]
  -- Step 1: Properness of `g` on `V` and contracting exhaustion `W n`.
  have hg_prop : ∀ K ⊆ V, IsCompact K → IsCompact (V ∩ g ⁻¹' K) := fun K hKV hK ↦ by
    let K_sph : Set (OnePoint ℂ) := OnePoint.some '' K
    have hK_sph_cl : IsClosed K_sph := (hK.image OnePoint.continuous_coe).isClosed
    let L_sph : Set (OnePoint ℂ) := closure U ∩ f ⁻¹' K_sph
    have hL_cpt : IsCompact L_sph :=
      (isClosed_closure.inter (hK_sph_cl.preimage f.holomorphic.continuous)).isCompact
    have hL_U : L_sph ⊆ U := fun x ⟨hx_cl, hfxK⟩ ↦
      frontier_immediateBasin_disjoint_preimage_immediateBasin f hζ_fix hζ_attr hx_cl
        (by obtain ⟨w, hwK, hwu⟩ := hfxK; rw [← hwu]; exact hKV hwK)
    have hL_src : L_sph ⊆ OnePoint.affineChart.source := fun x hx ↦ by
      rw [OnePoint.affineChart_source, mem_compl_singleton_iff]
      exact fun h ↦ hinf_notU (h ▸ hL_U hx)
    have himg : OnePoint.affineChart '' L_sph = V ∩ g ⁻¹' K := by
      ext z; constructor
      · rintro ⟨x, hxL, rfl⟩
        have hxU : x ∈ U := hL_U hxL
        obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hinf_notU (h ▸ hxU))
        rw [OnePoint.affineChart_coe]
        obtain ⟨w, hwK, hwu⟩ := hxL.2
        have hgu : g u = w := OnePoint.coe_injective ((hg_coe u hxU).1.symm.trans hwu.symm)
        exact ⟨hxU, mem_preimage.mpr (hgu ▸ hwK)⟩
      · rintro ⟨hzV, hgzK⟩
        refine ⟨(z : OnePoint ℂ), ⟨subset_closure hzV, ⟨g z, hgzK, (hg_coe z hzV).1.symm⟩⟩,
          OnePoint.affineChart_coe z⟩
    rw [← himg]
    exact hL_cpt.image_of_continuousOn (OnePoint.affineChart.continuousOn.mono hL_src)
  have hg_diff_ζ : DifferentiableAt ℂ g ζ := (hg_diff ζ hζV).differentiableAt (hV_open.mem_nhds hζV)
  have hderiv_g_ζ : deriv g ζ = 0 := by
    have hφ : chartAt ℂ (f (ζ : OnePoint ℂ)) ∘ f ∘ (chartAt ℂ (ζ : OnePoint ℂ)).symm =ᶠ[𝓝
        (chartAt ℂ (ζ : OnePoint ℂ) (ζ : OnePoint ℂ))] g := by
      rw [hζ_fix, OnePoint.chartAt_coe]; exact Filter.Eventually.of_forall fun w ↦ by simp [g]
    have hc : HasDerivAt g (deriv g ζ) (chartAt ℂ (ζ : OnePoint ℂ) (ζ : OnePoint ℂ)) := by
      rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; exact hg_diff_ζ.hasDerivAt
    have hmfd := OnePoint.mfderiv_apply_eq_of_hasDerivAt (f.holomorphic _) hφ hc (1 : ℂ)
    rw [mul_one, mfderiv_eq_zero_of_two_le_localMultiplicity f hζ_mult] at hmfd
    exact hmfd.symm
  have hattr_g : IsAttractingFixedPt g ζ :=
    ⟨hgζ, hg_diff_ζ, by simp [hderiv_g_ζ]⟩
  obtain ⟨r₂, hr₂, -, hstep_r₂, -, -⟩ := hattr_g.exists_ball_mapsTo_and_norm_iterate_le
    (ρ := (1 : ℝ) / 2) (by simp [hderiv_g_ζ]) (by norm_num)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hV_open.mem_nhds hζV)
  let ε₁ : ℝ := min r₁ r₂
  have hε₁ : 0 < ε₁ := lt_min hr₁ hr₂
  have hB₁_sub : Metric.ball ζ ε₁ ⊆ V := (ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  let ε₀ : ℝ := ε₁ / 2
  have hε₀ : 0 < ε₀ := half_pos hε₁
  have hcb_V : Metric.closedBall ζ ε₀ ⊆ V :=
    (closedBall_subset_ball (half_lt_self hε₁)).trans hB₁_sub
  have hg_cb : MapsTo g (Metric.closedBall ζ ε₀) (Metric.ball ζ ε₀) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]
    by_cases hzζ : z = ζ
    · simpa [hzζ, hgζ] using hε₀
    · have hpos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzζ)
      have hle : ‖z - ζ‖ ≤ ε₀ := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hz₂ : z ∈ Metric.ball ζ r₂ :=
        ball_subset_ball (min_le_right _ _) (closedBall_subset_ball (half_lt_self hε₁) hz)
      calc ‖g z - ζ‖ ≤ (1 / 2 : ℝ) * ‖z - ζ‖ := hstep_r₂ z hz₂
        _ < 1 * ‖z - ζ‖ := mul_lt_mul_of_pos_right (by norm_num) hpos
        _ ≤ ε₀ := by linarith
  let W : ℕ → Set ℂ := Nat.rec (Metric.ball ζ ε₀) fun _ Wn ↦ connectedComponentIn (V ∩ g ⁻¹' Wn) ζ
  have hW_step : ∀ n, W (n + 1) = connectedComponentIn (V ∩ g ⁻¹' W n) ζ := fun _ ↦ rfl
  have hW_props : ∀ n : ℕ, IsOpen (W n) ∧ ζ ∈ W n ∧ IsConnected (W n) ∧
      IsCompact (closure (W n)) ∧ closure (W n) ⊆ V := by
    intro n; induction n with
    | zero =>
      exact ⟨isOpen_ball, mem_ball_self hε₀, (convex_ball ζ ε₀).isConnected ⟨ζ, mem_ball_self hε₀⟩,
        (isCompact_closedBall ζ ε₀).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall,
        closure_ball_subset_closedBall.trans hcb_V⟩
    | succ n ih =>
      obtain ⟨hWn_open, hζWn, _, hWn_cpt, hWn_clV⟩ := ih
      have hpre_open : IsOpen (V ∩ g ⁻¹' W n) :=
        hg_diff.continuousOn.isOpen_inter_preimage hV_open hWn_open
      have hζ_pre : ζ ∈ V ∩ g ⁻¹' W n := ⟨hζV, by simpa [hgζ] using hζWn⟩
      have hL_cpt : IsCompact (V ∩ g ⁻¹' closure (W n)) := hg_prop (closure (W n)) hWn_clV hWn_cpt
      have hsub_L : W (n + 1) ⊆ V ∩ g ⁻¹' closure (W n) :=
        (connectedComponentIn_subset _ _).trans
          (inter_subset_inter_right _ (preimage_mono subset_closure))
      have hcl_sub : closure (W (n + 1)) ⊆ V ∩ g ⁻¹' closure (W n) :=
        closure_minimal hsub_L hL_cpt.isClosed
      exact ⟨hW_step n ▸ hpre_open.connectedComponentIn,
        hW_step n ▸ mem_connectedComponentIn hζ_pre,
        ⟨⟨ζ, hW_step n ▸ mem_connectedComponentIn hζ_pre⟩,
          hW_step n ▸ isPreconnected_connectedComponentIn⟩,
        hL_cpt.of_isClosed_subset isClosed_closure hcl_sub,
        hcl_sub.trans inter_subset_left⟩
  have hW_mono : Monotone W := monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero =>
      exact (hW_props 0).2.2.1.isPreconnected.subset_connectedComponentIn (mem_ball_self hε₀)
        fun z hz ↦ ⟨hcb_V (ball_subset_closedBall hz), hg_cb (ball_subset_closedBall hz)⟩
    | succ n ih =>
      exact (hW_props (n + 1)).2.2.1.isPreconnected.subset_connectedComponentIn
        (hW_props (n + 1)).2.1
        ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right _ (preimage_mono ih)))
  have hW_prop_g : ∀ n : ℕ, ∀ C ⊆ W n, IsCompact C → IsCompact (W (n + 1) ∩ g ⁻¹' C) := by
    intro n C hCWn hC
    have heq : W (n + 1) ∩ g ⁻¹' C = closure (W (n + 1)) ∩ g ⁻¹' C := by
      refine Subset.antisymm (inter_subset_inter_left _ subset_closure) fun z ⟨hz_cl, hgzC⟩ ↦
        ⟨?_, hgzC⟩
      have hzV : z ∈ V := (hW_props (n + 1)).2.2.2.2 hz_cl
      have hz_pre : z ∈ V ∩ g ⁻¹' W n := ⟨hzV, hCWn hgzC⟩
      have hpre_open : IsOpen (V ∩ g ⁻¹' W n) :=
        hg_diff.continuousOn.isOpen_inter_preimage hV_open (hW_props n).1
      obtain ⟨y, hy_z, hy_Wn1⟩ := mem_closure_iff.mp hz_cl
        (connectedComponentIn (V ∩ g ⁻¹' W n) z) hpre_open.connectedComponentIn
        (mem_connectedComponentIn hz_pre)
      rw [hW_step n] at hy_Wn1 ⊢
      have heq_comp : connectedComponentIn (V ∩ g ⁻¹' W n) z =
          connectedComponentIn (V ∩ g ⁻¹' W n) ζ :=
        (connectedComponentIn_eq hy_z).trans (connectedComponentIn_eq hy_Wn1).symm
      rw [← heq_comp]
      exact mem_connectedComponentIn hz_pre
    rw [heq]
    have hcl_cl : IsClosed (closure (W (n + 1)) ∩ g ⁻¹' C) :=
      (hg_diff.continuousOn.mono (hW_props (n + 1)).2.2.2.2).preimage_isClosed_of_isClosed
        isClosed_closure hC.isClosed
    exact (hW_props (n + 1)).2.2.2.1.of_isClosed_subset hcl_cl inter_subset_left
  have hW_iUnion : (⋃ n : ℕ, W n) = V := by
    refine Subset.antisymm (iUnion_subset fun n ↦ subset_closure.trans (hW_props n).2.2.2.2)
      fun z hzV ↦ ?_
    have hV_pc : IsPathConnected V := (hV_open.isConnected_iff_isPathConnected).mp hV_conn
    obtain ⟨γ, hγV⟩ := hV_pc.joinedIn ζ hζV z hzV
    let K : Set ℂ := range γ
    have hK_cpt : IsCompact K := isCompact_range γ.continuous
    have hK_sub : K ⊆ V := range_subset_iff.mpr hγV
    have hK_conn : IsPreconnected K := isPreconnected_range γ.continuous
    obtain ⟨z₀, -, -, -, hlim₀⟩ := hattr_b.2
    have hz₀_eq : z₀ = (ζ : OnePoint ℂ) := tendsto_nhds_unique (hlim₀ (ζ : OnePoint ℂ) hζU)
      ((tendsto_const_nhds (x := (ζ : OnePoint ℂ))).congr fun m ↦
        (IsFixedPt.iterate hζ_fix m).symm)
    have hex_m : ∀ x ∈ K, ∃ m : ℕ, g^[m] x ∈ W 0 := fun x hxK ↦ by
      have hlim_x : Tendsto (fun m ↦ f^[m] (x : OnePoint ℂ)) atTop (𝓝 (ζ : OnePoint ℂ)) :=
        hz₀_eq ▸ hlim₀ (x : OnePoint ℂ) (hK_sub hxK)
      have hopen0 : IsOpen (OnePoint.some '' W 0) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
      obtain ⟨m, u, huW0, hux⟩ := (hlim_x.eventually
        (hopen0.mem_nhds ⟨ζ, mem_ball_self hε₀, rfl⟩)).exists
      rw [hg_iter_coe x (hK_sub hxK) m] at hux
      exact ⟨m, OnePoint.coe_injective hux ▸ huW0⟩
    choose! mx hmx using hex_m
    have hcov_K : K ⊆ ⋃ x ∈ K, V ∩ (g^[mx x]) ⁻¹' W 0 := fun x hxK ↦
      mem_iUnion₂.mpr ⟨x, hxK, hK_sub hxK, hmx x hxK⟩
    have hopen_m : ∀ x : ℂ, IsOpen (V ∩ (g^[mx x]) ⁻¹' W 0) := fun x ↦
      (hg_diff.continuousOn.iterate hg_maps (mx x)).isOpen_inter_preimage hV_open isOpen_ball
    obtain ⟨s, -, hs_fin, hs_cov⟩ := hK_cpt.elim_finite_subcover_image (fun x _ ↦ hopen_m x) hcov_K
    let M : ℕ := hs_fin.toFinset.sup mx
    have hM_maps : g^[M] '' K ⊆ W 0 := by
      rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨y, hy_s, _, hx_y⟩ := mem_iUnion₂.mp (hs_cov hxK)
      have hle : mx y ≤ M := Finset.le_sup (hs_fin.mem_toFinset.mpr hy_s)
      have hW0_maps : MapsTo g (W 0) (W 0) := fun u hu ↦ hg_cb (ball_subset_closedBall hu)
      have heq_iter : g^[M] x = g^[M - mx y] (g^[mx y] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      rw [heq_iter]
      exact hW0_maps.iterate (M - mx y) hx_y
    have hpull : ∀ r ≤ M, g^[M - r] '' K ⊆ W r := by
      intro r hrM; induction r with
      | zero => simpa using hM_maps
      | succ r ih =>
        have hSr_conn : IsPreconnected (g^[M - (r + 1)] '' K) :=
          hK_conn.image _ ((hg_diff.continuousOn.iterate hg_maps _).mono hK_sub)
        have hζK : ζ ∈ K := ⟨0, γ.source⟩
        have hζ_Sr : ζ ∈ g^[M - (r + 1)] '' K :=
          ⟨ζ, hζK, IsFixedPt.iterate hgζ (M - (r + 1))⟩
        refine hSr_conn.subset_connectedComponentIn hζ_Sr ?_
        rintro _ ⟨x, hxK, rfl⟩
        refine ⟨hg_maps.iterate _ (hK_sub hxK), ?_⟩
        change g (g^[M - (r + 1)] x) ∈ W r
        rw [← Function.iterate_succ_apply' g, Nat.succ_eq_add_one,
          show M - (r + 1) + 1 = M - r by omega]
        exact ih (by omega) ⟨x, hxK, rfl⟩
    have hzK : z ∈ K := ⟨1, γ.target⟩
    exact mem_iUnion.mpr ⟨M, by simpa using hpull M le_rfl ⟨z, hzK, rfl⟩⟩
  let k : ℕ := TauCeti.RiemannSurface.localMultiplicity f (ζ : OnePoint ℂ)
  have hg_ord_ζ : analyticOrderAt (fun z ↦ g z - g ζ) ζ = k := by
    have hk_def : k = analyticOrderNatAt (fun z ↦ g z - ζ) ζ := by
      simp [k, TauCeti.RiemannSurface.localMultiplicity_def, hζ_fix, g]
    have htop : analyticOrderAt (fun z ↦ g z - ζ) ζ ≠ ⊤ := fun ht ↦ by
      have hk_ge : 2 ≤ k := hζ_mult
      rw [hk_def, analyticOrderNatAt, ht, ENat.toNat_top] at hk_ge; omega
    rw [hgζ, hk_def, Nat.cast_analyticOrderNatAt htop]
  have hg_reg : ∀ z ∈ V, z ≠ ζ → deriv g z ≠ 0 := fun z hzV hzne ↦ by
    have hm1 : TauCeti.RiemannSurface.localMultiplicity f (z : OnePoint ℂ) = 1 :=
      hno_crit (z : OnePoint ℂ) hzV (fun h ↦ hzne (OnePoint.coe_injective h))
    rw [TauCeti.RiemannSurface.localMultiplicity_def, OnePoint.chartAt_coe,
      OnePoint.affineChart_coe, (hg_coe z hzV).1, OnePoint.chartAt_coe,
      OnePoint.affineChart_coe] at hm1
    have han_g : AnalyticAt ℂ g z := hg_diff.analyticOnNhd hV_open z hzV
    have h1 : analyticOrderAt (fun w ↦ g w - g z) z = 1 := by
      have hm1' : analyticOrderNatAt (fun w ↦ g w - g z) z = 1 := by simpa [g] using hm1
      rwa [analyticOrderNatAt, ENat.toNat_eq_iff one_ne_zero, Nat.cast_one] at hm1'
    exact han_g.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp h1
  -- Step 2: Inductive biholomorphism of each stage `W n` with the unit disc.
  have hex_φ : ∀ n : ℕ, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      BijOn φ (Metric.ball 0 1) (W n) ∧ φ 0 = ζ := by
    intro n; induction n with
    | zero =>
      refine ⟨fun w ↦ ζ + ε₀ * w, by fun_prop, ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦ ?_,
        fun z hz ↦ ?_⟩, by simp⟩
      · change ζ + ↑ε₀ * w ∈ Metric.ball ζ ε₀
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε₀]
        exact mul_lt_of_lt_one_right hε₀ (mem_ball_zero_iff.mp hw)
      · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hε₀.ne') (add_left_cancel heq)
      · change z ∈ Metric.ball ζ ε₀ at hz
        refine ⟨(z - ζ) / ε₀, ?_, by field_simp [Complex.ofReal_ne_zero.mpr hε₀.ne']; ring⟩
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε₀]
        exact (div_lt_one hε₀).mpr (by simpa [mem_ball, dist_eq_norm] using hz)
    | succ n ih =>
      obtain ⟨φn, hφn_diff, hφn_bij, hφn0⟩ := ih
      let Φn := hφn_diff.toOpenPartialHomeomorph isOpen_ball hφn_bij.injOn
      have hΦn_s : Φn.source = Metric.ball 0 1 :=
        DifferentiableOn.toOpenPartialHomeomorph_source hφn_diff isOpen_ball hφn_bij.injOn
      have hΦn_t : Φn.target = W n :=
        (DifferentiableOn.toOpenPartialHomeomorph_target hφn_diff isOpen_ball hφn_bij.injOn).trans
          hφn_bij.image_eq
      have hΦn_coe : (Φn : ℂ → ℂ) = φn :=
        DifferentiableOn.toOpenPartialHomeomorph_coe hφn_diff isOpen_ball hφn_bij.injOn
      have hΦn_symm_diff : DifferentiableOn ℂ Φn.symm (W n) := by
        have := DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
          hφn_diff isOpen_ball hφn_bij.injOn
        rwa [hφn_bij.image_eq] at this
      have hΦn_symm_an : AnalyticOnNhd ℂ Φn.symm (W n) :=
        hΦn_symm_diff.analyticOnNhd (hW_props n).1
      have hΦn_symm_inj : InjOn Φn.symm (W n) := by
        have hinj := Φn.symm.injOn
        rwa [OpenPartialHomeomorph.symm_source, hΦn_t] at hinj
      have hΦn_symm_deriv : ∀ w ∈ W n, deriv Φn.symm w ≠ 0 := fun w hw ↦
        TauCeti.deriv_ne_zero_of_injOn hΦn_symm_diff (hW_props n).1 hΦn_symm_inj hw
      have hΦn_symm_ζ : Φn.symm ζ = 0 := by
        have h0s : (0 : ℂ) ∈ Φn.source := hΦn_s ▸ mem_ball_self zero_lt_one
        have hΦ0 : Φn 0 = ζ := by rw [hΦn_coe]; exact hφn0
        rw [← hΦ0, Φn.left_inv h0s]
      let h : ℂ → ℂ := Φn.symm ∘ g
      have hh_maps_Wn : MapsTo g (W (n + 1)) (W n) :=
        fun z hz ↦ ((connectedComponentIn_subset _ _) hz).2
      have hh_an : AnalyticOnNhd ℂ h (W (n + 1)) := fun z hz ↦
        (hΦn_symm_an (g z) (hh_maps_Wn hz)).comp
          (hg_diff.analyticOnNhd hV_open z (subset_closure.trans (hW_props (n + 1)).2.2.2.2 hz))
      have hh_maps : MapsTo h (W (n + 1)) (Metric.ball 0 1) := fun z hz ↦ by
        have hgt : g z ∈ Φn.target := hΦn_t ▸ hh_maps_Wn hz
        exact hΦn_s ▸ Φn.map_target hgt
      have hhζ : h ζ = 0 := by simp [h, hgζ, hΦn_symm_ζ]
      have hh_prop :
          ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K → IsCompact (W (n + 1) ∩ h ⁻¹' K) := by
        intro K hK1 hK
        let K' : Set ℂ := φn '' K
        have hK'_cpt : IsCompact K' := hK.image_of_continuousOn (hφn_diff.continuousOn.mono hK1)
        have hK'_sub : K' ⊆ W n := image_subset_iff.mpr (hK1.trans hφn_bij.mapsTo)
        have heq_pre : W (n + 1) ∩ h ⁻¹' K = W (n + 1) ∩ g ⁻¹' K' := by
          ext z; refine ⟨fun ⟨hz, hhz⟩ ↦ ⟨hz, Φn.symm (g z), hhz, ?_⟩,
            fun ⟨hz, w, hwK, hgw⟩ ↦ ⟨hz, ?_⟩⟩
          · have hgt : g z ∈ Φn.target := hΦn_t ▸ hh_maps_Wn hz
            rw [← hΦn_coe]; exact Φn.right_inv hgt
          · change Φn.symm (g z) ∈ K
            have hws : w ∈ Φn.source := hΦn_s ▸ hK1 hwK
            have hΦw : Φn w = g z := by rw [hΦn_coe]; exact hgw
            rw [← hΦw, Φn.left_inv hws]; exact hwK
        rw [heq_pre]
        exact hW_prop_g n K' hK'_sub hK'_cpt
      have hh_ord : analyticOrderAt (fun z ↦ h z - h ζ) ζ = k := by
        have hg_an_ζ : AnalyticAt ℂ g ζ := hg_diff.analyticOnNhd hV_open ζ hζV
        have hgζ_Wn : g ζ ∈ W n := by rw [hgζ]; exact (hW_props n).2.1
        have hΦ_sub_an : AnalyticAt ℂ (fun w ↦ Φn.symm w - Φn.symm (g ζ)) (g ζ) :=
          (hΦn_symm_an (g ζ) hgζ_Wn).sub analyticAt_const
        have hord_comp := hΦ_sub_an.analyticOrderAt_comp hg_an_ζ
        have hord1 : analyticOrderAt (fun w ↦ Φn.symm w - Φn.symm (g ζ)) (g ζ) = 1 :=
          (hΦn_symm_an (g ζ) hgζ_Wn).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
            (hΦn_symm_deriv (g ζ) hgζ_Wn)
        simpa [h, Function.comp_def, hord1, hg_ord_ζ] using hord_comp
      have hh_reg : ∀ z ∈ W (n + 1), z ≠ ζ → deriv h z ≠ 0 := fun z hz hzne ↦ by
        have hzV : z ∈ V := subset_closure.trans (hW_props (n + 1)).2.2.2.2 hz
        rw [deriv_comp z (hΦn_symm_an (g z) (hh_maps_Wn hz)).differentiableAt
          (hg_diff.analyticOnNhd hV_open z hzV).differentiableAt]
        exact mul_ne_zero (hΦn_symm_deriv (g z) (hh_maps_Wn hz)) (hg_reg z hzV hzne)
      exact exists_biholomorph_ball_of_proper_branched_cover (hW_props (n + 1)).1
        (hW_props (n + 1)).2.2.1 (hW_props (n + 1)).2.1 hζ_mult hh_an hh_maps hhζ hh_prop
        hh_ord hh_reg
  -- Step 3: Transfer simple connectivity from `W n` to `V` and `U`.
  have hW_sc : ∀ n : ℕ, IsSimplyConnected (W n) := fun n ↦ by
    obtain ⟨φn, hφn_diff, hφn_bij, -⟩ := hex_φ n
    have : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1) := isSimplyConnected_unitBall
    exact (hφn_diff.toHomeomorphOfBijOn isOpen_ball hφn_bij).symm.toHomotopyEquiv
      |>.simplyConnectedSpace
  have hV_sc : IsSimplyConnected V :=
    isSimplyConnected_of_monotone_iUnion hV_open hV_conn (fun n ↦ (hW_props n).1) hW_mono
      hW_iUnion hW_sc
  change IsSimplyConnected U
  rw [← hUV]
  exact isSimplyConnected_image_coe hV_sc

end MilnorSimplyConnected

/-! ### Section 2: Concrete Base Witness -/

section BaseWitness

/-- The immediate basin of $0$ under `Dynamics.sqSphere` ($z \mapsto z^2$) is the open unit disc. -/
theorem immediateBasin_sqSphere_zero :
    immediateBasin sqSphere ((0 : ℂ) : OnePoint ℂ) = OnePoint.some '' Metric.ball (0 : ℂ) 1 :=
  connectedComponentIn_sqSphere_zero

/-- The immediate basin of $0$ under `Dynamics.sqSphere` is simply connected. -/
theorem isSimplyConnected_immediateBasin_sqSphere_zero :
    IsSimplyConnected (immediateBasin sqSphere ((0 : ℂ) : OnePoint ℂ)) := by
  rw [immediateBasin_sqSphere_zero]
  exact isSimplyConnected_image_coe isSimplyConnected_unitBall

end BaseWitness

end

end PaperLib.Dynamics
