/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mazur's Differentiability Theorem and Generic Norm Smoothness

This module establishes Mazur's differentiability theorem for continuous convex functions on
separable real Banach spaces, together with boundary-dense Gâteaux differentiability of Minkowski
gauges, generic uniqueness of normalized duality functionals, and exact characterization and
sharpness witnesses on $\ell^1$ sequence spaces.

## Main declarations

* `Convex.gateauxDifferentiableAt_iff_forall_leftDirDerivOn_eq_rightDirDerivOn`,
  `Convex.gateauxDifferentiableAt_iff_forall_eq_on_dense`: characterization of Gâteaux
  differentiability of a continuous convex function on an open domain via directional-derivative
  equality along all directions or along a dense set of directions.
* `Convex.isGδ_setOf_gateauxDifferentiableAt_of_convexOn`,
  `Convex.dense_setOf_gateauxDifferentiableAt_of_convexOn`,
  `Convex.mem_residual_preimage_gateauxDifferentiableAt_of_convexOn`: Mazur's theorem on an open
  domain $U \subseteq E$: $\{x \in U \mid \mathrm{GateauxDifferentiableAt}\ \mathbb{R}\ f\ x\}$ is
  $G_\delta$ in $E$ (for any separable real normed space) and dense and residual in $U$ (when $E$
  is complete).
* `Convex.isGδ_setOf_gateauxDifferentiableAt`, `Convex.dense_setOf_gateauxDifferentiableAt`,
  `Convex.mem_residual_setOf_gateauxDifferentiableAt`: global Mazur theorem for continuous convex
  functions on $E$.
* `Convex.hasGateauxDerivAt_gauge_smul_of_pos`,
  `Convex.gateauxDifferentiableAt_gauge_smul_of_pos_iff`,
  `Convex.frontier_subset_closure_gateauxDifferentiableAt_gauge`,
  `Convex.exists_dense_seq_frontier_gateauxDifferentiableAt_gauge`: positive-scaling invariance and
  boundary-dense Gâteaux differentiability (with dense sequence extraction when $\partial A \neq
  \emptyset$) for the Minkowski gauge of a convex set with $0 \in \mathrm{int}(A)$.
* `Convex.gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton`,
  `Convex.isGδ_setOf_ne_zero_and_subsingleton_dualitySet`,
  `Convex.isGδ_setOf_subsingleton_dualitySet`, `Convex.dense_setOf_subsingleton_dualitySet`,
  `Convex.mem_residual_setOf_subsingleton_dualitySet`,
  `Convex.dense_setOf_ne_zero_and_subsingleton_dualitySet`,
  `Convex.mem_residual_setOf_ne_zero_and_subsingleton_dualitySet`: generic norm smoothness and
  uniqueness of `TauCeti.dualitySet ℝ x`.
* `Convex.not_gateauxDifferentiableAt_norm_lp_one_of_apply_eq_zero`,
  `Convex.gateauxDifferentiableAt_norm_lp_one_iff`,
  `Convex.not_gateauxDifferentiableAt_norm_lp_one_single`,
  `Convex.not_gateauxDifferentiableAt_norm_lp_real_one`,
  `Convex.exists_ne_zero_not_gateauxDifferentiableAt_norm_lp_one`,
  `Convex.not_isSmoothNorm_lp_one`, `Convex.isGδ_setOf_gateauxDifferentiableAt_norm_lp_one`,
  `Convex.dense_setOf_gateauxDifferentiableAt_norm_lp_one`,
  `Convex.exists_gateauxDifferentiableAt_norm_lp_one`: exact characterization and non-vacuity on
  `ℓ¹(ℕ, ℝ)`.
* `Convex.not_gateauxDifferentiableAt_norm_lp_real_index_one`,
  `Convex.not_dense_setOf_gateauxDifferentiableAt_norm_lp_real_index_one`,
  `Convex.not_dense_setOf_gateauxDifferentiableAt_norm_span_single_lp_one`,
  `Convex.not_dense_setOf_ne_zero_and_subsingleton_dualitySet_fin_zero`,
  `Convex.not_exists_seq_frontier_univ`: necessity witnesses for separability (`ℓ¹(ℝ, ℝ)`),
  completeness ($c_{00}(\mathbb{N}) \subset \ell^1(\mathbb{N}, \mathbb{R})$), nontriviality, and
  boundary nonemptiness.
-/

public section

open Filter Metric Set TauCeti TopologicalSpace Topology
open scoped ENNReal

namespace Convex

/-! ### Open-domain and global Mazur differentiability theorems -/

section MazurTheorem

private def gateauxGapOpen {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Set E) (f : E → ℝ) (v : E) (ε : ℝ) : Set E :=
  {x ∈ U | ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U ∧ x - t • v ∈ U ∧
    (f (x + t • v) - f x) / t - (f x - f (x - t • v)) / t < ε}

private lemma isOpen_gateauxGapOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hcont : ContinuousOn f U) (v : E) (ε : ℝ) :
    IsOpen (gateauxGapOpen U f v ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨hx₀U, t, ht_pos, hxpU, hxmU, hgap⟩
  have hadd_cont : ContinuousAt (fun x : E ↦ x + t • v) x₀ :=
    continuousAt_id.add continuousAt_const
  have hsub_cont : ContinuousAt (fun x : E ↦ x - t • v) x₀ :=
    continuousAt_id.sub continuousAt_const
  have hx₀_nhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀U
  have hxp_nhds : (fun x : E ↦ x + t • v) ⁻¹' U ∈ 𝓝 x₀ :=
    hadd_cont.preimage_mem_nhds (hU.mem_nhds hxpU)
  have hxm_nhds : (fun x : E ↦ x - t • v) ⁻¹' U ∈ 𝓝 x₀ :=
    hsub_cont.preimage_mem_nhds (hU.mem_nhds hxmU)
  have hf₀ : ContinuousAt f x₀ := hcont.continuousAt hx₀_nhds
  have hfp : ContinuousAt (fun x : E ↦ f (x + t • v)) x₀ :=
    ContinuousAt.comp (g := f) (f := fun x : E ↦ x + t • v)
      (hcont.continuousAt (hU.mem_nhds hxpU)) hadd_cont
  have hfm : ContinuousAt (fun x : E ↦ f (x - t • v)) x₀ :=
    ContinuousAt.comp (g := f) (f := fun x : E ↦ x - t • v)
      (hcont.continuousAt (hU.mem_nhds hxmU)) hsub_cont
  have hψ_cont : ContinuousAt
      (fun x : E ↦ (f (x + t • v) - f x) / t - (f x - f (x - t • v)) / t) x₀ :=
    ((hfp.sub hf₀).div_const t).sub ((hf₀.sub hfm).div_const t)
  have hψ_nhds :
      {x : E | (f (x + t • v) - f x) / t - (f x - f (x - t • v)) / t < ε} ∈ 𝓝 x₀ :=
    hψ_cont.eventually (gt_mem_nhds hgap)
  filter_upwards [hx₀_nhds, hxp_nhds, hxm_nhds, hψ_nhds] with x hxU hxp hxm hψ
  exact ⟨hxU, t, ht_pos, hxp, hxm, hψ⟩

private lemma mem_gateauxGapOpen_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) (v : E) (ε : ℝ)
    {x : E} (hx : x ∈ U) :
    x ∈ gateauxGapOpen U f v ε ↔
      rightDirDerivOn f U x v - leftDirDerivOn f U x v < ε := by
  constructor
  · rintro ⟨-, t, ht_pos, hxpU, hxmU, hgap⟩
    have hr : rightDirDerivOn f U x v ≤ (f (x + t • v) - f x) / t :=
      rightDirDerivOn_le_secant hf ⟨t, ht_pos, hxmU⟩ ht_pos hxpU
    have hl : (f x - f (x - t • v)) / t ≤ leftDirDerivOn f U x v :=
      secant_le_leftDirDerivOn hf ⟨t, ht_pos, hxpU⟩ ht_pos hxmU
    linarith
  · intro hlt
    have hx_int : x ∈ interior U := by rwa [hU.interior_eq]
    obtain ⟨δ, hδ_pos, hδ⟩ := radially_internal_of_mem_interior hx_int v
    have hseg : ∃ δ₀ : ℝ, 0 < δ₀ ∧ x - δ₀ • v ∈ U ∧ x + δ₀ • v ∈ U :=
      ⟨δ, hδ_pos,
        by simpa [sub_eq_add_neg, neg_smul] using hδ (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]),
        hδ δ (by rw [abs_of_pos hδ_pos])⟩
    have htr := tendsto_rightDirDerivOn hf hx hseg
    have htl := tendsto_leftDirDerivOn hf hx hseg
    have hsub : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t - (f x - f (x - t • v)) / t)
        (𝓝[>] 0) (𝓝 (rightDirDerivOn f U x v - leftDirDerivOn f U x v)) := htr.sub htl
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t ∈ Ioc 0 δ ∧ (f (x + t • v) - f x) / t - (f x - f (x - t • v)) / t < ε :=
      Filter.inter_mem (Ioc_mem_nhdsGT hδ_pos) (hsub.eventually (gt_mem_nhds hlt))
    obtain ⟨t, ⟨ht_pos, ht_le⟩, hgap⟩ := hev.exists
    refine ⟨hx, t, ht_pos, hδ t (by rw [abs_of_pos ht_pos]; exact ht_le), ?_, hgap⟩
    simpa [sub_eq_add_neg, neg_smul] using hδ (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_le)

private lemma exists_mem_ball_gateauxGapOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) (v : E)
    {ε : ℝ} (hε : 0 < ε) {x₀ : E} (hx₀ : x₀ ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ U ∩ Metric.ball x₀ r, x ∈ gateauxGapOpen U f v ε := by
  have hW_open : IsOpen (U ∩ Metric.ball x₀ r) := hU.inter Metric.isOpen_ball
  have hx₀W : x₀ ∈ U ∩ Metric.ball x₀ r := ⟨hx₀, Metric.mem_ball_self hr⟩
  have hline_cont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hx₀W_nhds : U ∩ Metric.ball x₀ r ∈ 𝓝 (x₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hW_open.mem_nhds hx₀W
  obtain ⟨c, hc_pos, hc_ball⟩ := Metric.mem_nhds_iff.mp (hline_cont.preimage_mem_nhds hx₀W_nhds)
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := half_pos hc_pos
  have hmemW : ∀ {t : ℝ}, |t| ≤ (3 / 2 : ℝ) * δ → x₀ + t • v ∈ U ∩ Metric.ball x₀ r := by
    intro t ht
    apply hc_ball
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    dsimp only [δ] at ht
    linarith
  have hmemU : ∀ {t : ℝ}, |t| ≤ (3 / 2 : ℝ) * δ → x₀ + t • v ∈ U := fun ht ↦ (hmemW ht).1
  have hstep_le : ∀ {t : ℝ}, |t| ≤ δ →
      leftDirDerivOn f U (x₀ + t • v) v ≤ rightDirDerivOn f U (x₀ + t • v) v := by
    intro t ht
    have h1 : x₀ + t • v - (δ / 2) • v ∈ U := by
      have habs : |t - δ / 2| ≤ (3 / 2 : ℝ) * δ :=
        (abs_sub _ _).trans (by rw [abs_div, abs_of_pos hδ_pos, abs_two]; linarith)
      simpa [add_sub_assoc, ← sub_smul] using hmemU habs
    have h2 : x₀ + t • v + (δ / 2) • v ∈ U := by
      have habs : |t + δ / 2| ≤ (3 / 2 : ℝ) * δ :=
        (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hδ_pos, abs_two]; linarith)
      simpa [add_assoc, ← add_smul] using hmemU habs
    exact leftDirDerivOn_le_rightDirDerivOn hf ⟨δ / 2, half_pos hδ_pos, h1⟩
      ⟨δ / 2, half_pos hδ_pos, h2⟩
  have hmono_pt : ∀ {s t : ℝ}, |s| ≤ δ → |t| ≤ δ → s < t →
      rightDirDerivOn f U (x₀ + s • v) v ≤ leftDirDerivOn f U (x₀ + t • v) v := by
    intro s t hs ht hst
    have hst_pos : 0 < t - s := sub_pos.mpr hst
    have hs_back : x₀ + s • v - (δ / 2) • v ∈ U := by
      have habs : |s - δ / 2| ≤ (3 / 2 : ℝ) * δ :=
        (abs_sub _ _).trans (by rw [abs_div, abs_of_pos hδ_pos, abs_two]; linarith)
      simpa [add_sub_assoc, ← sub_smul] using hmemU habs
    have ht_fwd : x₀ + t • v + (δ / 2) • v ∈ U := by
      have habs : |t + δ / 2| ≤ (3 / 2 : ℝ) * δ :=
        (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hδ_pos, abs_two]; linarith)
      simpa [add_assoc, ← add_smul] using hmemU habs
    have hxs_fwd : x₀ + s • v + (t - s) • v ∈ U := by
      have heq : x₀ + s • v + (t - s) • v = x₀ + t • v := by
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [heq]
      exact hmemU (ht.trans (by linarith))
    have hxt_back : x₀ + t • v - (t - s) • v ∈ U := by
      have heq : x₀ + t • v - (t - s) • v = x₀ + s • v := by
        rw [add_sub_assoc, ← sub_smul, sub_sub_cancel]
      rw [heq]
      exact hmemU (hs.trans (by linarith))
    have h1 := rightDirDerivOn_le_secant hf ⟨δ / 2, half_pos hδ_pos, hs_back⟩ hst_pos hxs_fwd
    have h2 := secant_le_leftDirDerivOn hf ⟨δ / 2, half_pos hδ_pos, ht_fwd⟩ hst_pos hxt_back
    have heq1 : x₀ + s • v + (t - s) • v = x₀ + t • v := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have heq2 : x₀ + t • v - (t - s) • v = x₀ + s • v := by
      rw [add_sub_assoc, ← sub_smul, sub_sub_cancel]
    rw [heq1] at h1
    rw [heq2] at h2
    exact h1.trans h2
  let M : ℝ := rightDirDerivOn f U (x₀ + δ • v) v - leftDirDerivOn f U (x₀ + (-δ) • v) v
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / ε)
  let N : ℕ := max 1 N₀
  have hN_pos : (0 : ℝ) < N := by positivity
  have hMN : M < (N : ℝ) * ε := by
    have hlt : M / ε < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_right 1 N₀))
    exact (div_lt_iff₀ hε).mp hlt
  let s : ℕ → ℝ := fun k ↦ -δ + ((k + 1 : ℝ) / ((N : ℝ) + 1)) * (2 * δ)
  have hs_abs : ∀ k < N, |s k| ≤ δ := by
    intro k hk
    have hk_le : (k + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    have hfrac_pos : 0 ≤ (k + 1 : ℝ) / ((N : ℝ) + 1) := by positivity
    have hfrac_le : (k + 1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp [s]; nlinarith
    · dsimp [s]; nlinarith
  have hs_mono : ∀ k : ℕ, s k < s (k + 1) := by
    intro k
    dsimp [s]
    have h1 : (k + 1 : ℝ) / ((N : ℝ) + 1) < ((k + 1 : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      push_cast; linarith
    nlinarith
  let m : ℕ := N - 1
  have hm_succ : m + 1 = N := Nat.sub_add_cancel (le_max_left 1 N₀)
  let s' : ℕ → ℝ := fun k ↦ if k < N then s k else δ
  have hs'_abs : ∀ k, |s' k| ≤ δ := fun k ↦ by
    by_cases hk : k < N
    · simpa [s', hk] using hs_abs k hk
    · simp [s', hk, abs_of_pos hδ_pos]
  have hs'_lt : ∀ k < m, s' k < s' (k + 1) := fun k hk ↦ by
    have hkN : k < N := hk.trans_le (Nat.sub_le N 1)
    have hk1N : k + 1 < N := by omega
    simp only [s', hkN, hk1N, ↓reduceIte]
    exact hs_mono k
  have hsum_le : ∑ k ∈ Finset.range N,
      (rightDirDerivOn f U (x₀ + s k • v) v - leftDirDerivOn f U (x₀ + s k • v) v) ≤
      rightDirDerivOn f U (x₀ + s m • v) v - leftDirDerivOn f U (x₀ + s 0 • v) v := by
    let Lf : ℕ → ℝ := fun k ↦ leftDirDerivOn f U (x₀ + s' k • v) v
    let Rf : ℕ → ℝ := fun k ↦ rightDirDerivOn f U (x₀ + s' k • v) v
    have htele : ∀ j ≤ m, ∑ k ∈ Finset.range (j + 1), (Rf k - Lf k) ≤ Rf j - Lf 0 := by
      intro j hj
      induction j with
      | zero => simp [Lf, Rf]
      | succ j ih =>
          have hj_le : j ≤ m := Nat.le_of_succ_le hj
          have ih' := ih hj_le
          have hj_lt : j < m := hj
          have hm_step : Rf j ≤ Lf (j + 1) :=
            hmono_pt (hs'_abs j) (hs'_abs (j + 1)) (hs'_lt j hj_lt)
          rw [Finset.sum_range_succ]
          linarith
    have hmain := htele m le_rfl
    rw [hm_succ] at hmain
    have hcongr : ∑ k ∈ Finset.range N,
        (rightDirDerivOn f U (x₀ + s k • v) v - leftDirDerivOn f U (x₀ + s k • v) v) =
        ∑ k ∈ Finset.range N, (Rf k - Lf k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      simp [Lf, Rf, s', hkN]
    rw [hcongr]
    have hs0 : s' 0 = s 0 := by
      have h0N : 0 < N := by omega
      simp [s', h0N]
    have hsm : s' m = s m := by
      have hmN : m < N := by omega
      simp [s', hmN]
    simpa [Lf, Rf, hs0, hsm] using hmain
  have hleft_le : leftDirDerivOn f U (x₀ + (-δ) • v) v ≤ leftDirDerivOn f U (x₀ + s 0 • v) v := by
    have hs0_gt : -δ < s 0 := by
      dsimp [s]
      have hpos : 0 < ((0 : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) * (2 * δ) := by positivity
      linarith
    have h1 := hmono_pt (by rw [abs_neg, abs_of_pos hδ_pos]) (hs_abs 0 (by omega)) hs0_gt
    have h2 := hstep_le (by rw [abs_neg, abs_of_pos hδ_pos] : |-δ| ≤ δ)
    exact h2.trans h1
  have hright_le :
      rightDirDerivOn f U (x₀ + s m • v) v ≤ rightDirDerivOn f U (x₀ + δ • v) v := by
    have hsm_lt : s m < δ := by
      dsimp [s]
      have hm1 : ((m : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hm_succ
      rw [hm1]
      have hlt1 : (N : ℝ) / ((N : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    have h1 := hmono_pt (hs_abs m (by omega)) (by rw [abs_of_pos hδ_pos]) hsm_lt
    have h2 := hstep_le (by rw [abs_of_pos hδ_pos] : |δ| ≤ δ)
    exact h1.trans h2
  have hsum_lt : ∑ k ∈ Finset.range N,
      (rightDirDerivOn f U (x₀ + s k • v) v - leftDirDerivOn f U (x₀ + s k • v) v) <
      (N : ℝ) * ε := by
    have hle_M :
        rightDirDerivOn f U (x₀ + s m • v) v - leftDirDerivOn f U (x₀ + s 0 • v) v ≤ M := by
      dsimp [M]; linarith
    exact (hsum_le.trans hle_M).trans_lt hMN
  have hex_k : ∃ k ∈ Finset.range N,
      rightDirDerivOn f U (x₀ + s k • v) v - leftDirDerivOn f U (x₀ + s k • v) v < ε := by
    by_contra hnone
    push Not at hnone
    have hsum_ge : (N : ℝ) * ε ≤ ∑ k ∈ Finset.range N,
        (rightDirDerivOn f U (x₀ + s k • v) v - leftDirDerivOn f U (x₀ + s k • v) v) := by
      calc (N : ℝ) * ε = ∑ _k ∈ Finset.range N, ε := by simp
        _ ≤ _ := Finset.sum_le_sum hnone
    linarith
  obtain ⟨k, hk_range, hk_lt⟩ := hex_k
  have hkN : k < N := Finset.mem_range.mp hk_range
  have hx_memW : x₀ + s k • v ∈ U ∩ Metric.ball x₀ r :=
    hmemW ((hs_abs k hkN).trans (by linarith))
  exact ⟨x₀ + s k • v, hx_memW, (mem_gateauxGapOpen_iff hU hf v ε hx_memW.1).mpr hk_lt⟩

/-- **Directional-derivative characterization of Gâteaux differentiability.**
At an interior continuity point `x ∈ U` of a convex function `f : E → ℝ` on an open set `U`, `f`
is Gâteaux differentiable at `x` if and only if its left and right directional derivatives agree
in every direction `v : E`. -/
theorem gateauxDifferentiableAt_iff_forall_leftDirDerivOn_eq_rightDirDerivOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) {x : E} (hx : x ∈ U)
    (hcont : ContinuousAt f x) :
    GateauxDifferentiableAt ℝ f x ↔
      ∀ v : E, leftDirDerivOn f U x v = rightDirDerivOn f U x v := by
  have hx_int : x ∈ interior U := by rwa [hU.interior_eq]
  constructor
  · rintro ⟨L, hL⟩ v
    rw [hasGateauxDerivAt_iff] at hL
    have hd := leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf hx_int (hL v)
    exact hd.1.trans hd.2.symm
  · intro heq
    classical
    obtain ⟨ℓ₀, hℓ₀⟩ := nonempty_subdifferential_ite hf hx_int hcont
    have hbounds := (mem_subdifferential_ite_iff_forall_leftDirDerivOn_le_and_le hf hx_int).mp hℓ₀
    refine gateauxDifferentiableAt_iff.mpr ⟨ℓ₀, (hasGateauxDerivAt_iff).mpr fun v ↦ ?_⟩
    have hv := hbounds v
    have heqv := heq v
    exact hasLineDerivAt_of_leftDirDerivOn_eq_rightDirDerivOn hf hx_int
      (by linarith) (by linarith)

/-- **Dense-direction criterion for Gâteaux differentiability.**
If `D ⊆ E` is dense in `E`, then a convex function `f : E → ℝ` on an open set `U` that is
continuous at `x ∈ U` is Gâteaux differentiable at `x` if and only if its left and right
directional derivatives agree along every direction `v ∈ D`. -/
theorem gateauxDifferentiableAt_iff_forall_eq_on_dense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) {x : E} (hx : x ∈ U)
    (hcont : ContinuousAt f x) {D : Set E} (hD : Dense D) :
    GateauxDifferentiableAt ℝ f x ↔
      ∀ v ∈ D, leftDirDerivOn f U x v = rightDirDerivOn f U x v := by
  rw [gateauxDifferentiableAt_iff_forall_leftDirDerivOn_eq_rightDirDerivOn hU hf hx hcont]
  refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  have hx_int : x ∈ interior U := by rwa [hU.interior_eq]
  have hcl : Continuous (leftDirDerivOn f U x) := continuous_leftDirDerivOn hf hx_int hcont
  have hcr : Continuous (rightDirDerivOn f U x) := continuous_rightDirDerivOn hf hx_int hcont
  exact congrFun (hcl.ext_on hD hcr h) v

private lemma setOf_gateauxDifferentiableAt_eq_biInter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ConvexOn ℝ U f) (hcont : ContinuousOn f U)
    {D : Set E} (hD : Dense D) :
    {x ∈ U | GateauxDifferentiableAt ℝ f x} =
      ⋂ v ∈ D, ⋂ n : ℕ, gateauxGapOpen U f v (1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hxU, hdiff⟩ v _ n
    have hx_cont : ContinuousAt f x := hcont.continuousAt (hU.mem_nhds hxU)
    have hdir := (gateauxDifferentiableAt_iff_forall_leftDirDerivOn_eq_rightDirDerivOn
      hU hf hxU hx_cont).mp hdiff v
    rw [mem_gateauxGapOpen_iff hU hf v _ hxU, hdir, sub_self]
    positivity
  · intro hall
    obtain ⟨v₀, hv₀⟩ := hD.nonempty
    have hxU : x ∈ U := (hall v₀ hv₀ 0).1
    have hx_cont : ContinuousAt f x := hcont.continuousAt (hU.mem_nhds hxU)
    refine ⟨hxU, (gateauxDifferentiableAt_iff_forall_eq_on_dense
      hU hf hxU hx_cont hD).mpr fun v hv ↦ ?_⟩
    have hx_int : x ∈ interior U := by rwa [hU.interior_eq]
    have hle : leftDirDerivOn f U x v ≤ rightDirDerivOn f U x v :=
      let ⟨δ, hδ, hδ_mem⟩ := radially_internal_of_mem_interior hx_int v
      leftDirDerivOn_le_rightDirDerivOn hf
        ⟨δ, hδ, by
          simpa [sub_eq_add_neg, neg_smul] using hδ_mem (-δ) (by rw [abs_neg, abs_of_pos hδ])⟩
        ⟨δ, hδ, hδ_mem δ (by rw [abs_of_pos hδ])⟩
    have hge : rightDirDerivOn f U x v - leftDirDerivOn f U x v ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hgap := (mem_gateauxGapOpen_iff hU hf v _ hxU).mp (hall v hv n)
      linarith
    linarith

/-- **Mazur's differentiability theorem ($G_\delta$ part on open domains).**
If `E` is a separable real normed space, `U ⊆ E` is open, and `f : E → ℝ` is convex and continuous
on `U`, then `{x ∈ U | GateauxDifferentiableAt ℝ f x}` is a `Gδ` subset of `E`. -/
theorem isGδ_setOf_gateauxDifferentiableAt_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) (hcont : ContinuousOn f U) :
    IsGδ {x ∈ U | GateauxDifferentiableAt ℝ f x} := by
  obtain ⟨D, hD_count, hD⟩ := exists_countable_dense E
  rw [setOf_gateauxDifferentiableAt_eq_biInter hU hf hcont hD]
  refine IsGδ.biInter hD_count fun v _ ↦ IsGδ.iInter_of_isOpen fun n ↦ ?_
  exact isOpen_gateauxGapOpen hU hcont v _

/-- **Mazur's differentiability theorem (residuality in open domains).**
If `E` is a separable real Banach space, `U ⊆ E` is open, and `f : E → ℝ` is convex and continuous
on `U`, then the preimage of `{x ∈ U | GateauxDifferentiableAt ℝ f x}` in `U` belongs to
`residual U`. -/
theorem mem_residual_preimage_gateauxDifferentiableAt_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) (hcont : ContinuousOn f U) :
    (Subtype.val : U → E) ⁻¹' {x ∈ U | GateauxDifferentiableAt ℝ f x} ∈ residual U := by
  obtain ⟨D, hD_count, hD⟩ := exists_countable_dense E
  have hbaire : BaireSpace U := hU.baireSpace
  have hpre : (Subtype.val : U → E) ⁻¹' {x ∈ U | GateauxDifferentiableAt ℝ f x} =
      ⋂ v ∈ D, ⋂ n : ℕ,
        (Subtype.val : U → E) ⁻¹' gateauxGapOpen U f v (1 / ((n : ℝ) + 1)) := by
    rw [setOf_gateauxDifferentiableAt_eq_biInter hU hf hcont hD]
    ext ⟨x, hx⟩
    simp
  rw [hpre]
  have hpiece_gdelta : ∀ v ∈ D,
      IsGδ (⋂ n : ℕ, (Subtype.val : U → E) ⁻¹' gateauxGapOpen U f v (1 / ((n : ℝ) + 1))) :=
    fun v _ ↦ IsGδ.iInter_of_isOpen fun n ↦
      (isOpen_gateauxGapOpen hU hcont v _).preimage continuous_subtype_val
  have hpiece_dense : ∀ v ∈ D,
      Dense (⋂ n : ℕ, (Subtype.val : U → E) ⁻¹' gateauxGapOpen U f v (1 / ((n : ℝ) + 1))) := by
    intro v _
    refine dense_iInter_of_isOpen (fun n ↦ ?_) fun n ↦ ?_
    · exact (isOpen_gateauxGapOpen hU hcont v _).preimage continuous_subtype_val
    · rw [Metric.dense_iff]
      rintro ⟨x₀, hx₀⟩ r hr
      obtain ⟨x, ⟨hxU, hx_ball⟩, hx_gap⟩ := exists_mem_ball_gateauxGapOpen hU hf v
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx₀ hr
      exact ⟨⟨x, hxU⟩, hx_ball, hx_gap⟩
  exact residual_of_dense_Gδ
    (IsGδ.biInter hD_count hpiece_gdelta)
    (dense_biInter_of_Gδ (fun v hv ↦ hpiece_gdelta v hv) hD_count fun v hv ↦ hpiece_dense v hv)

/-- **Mazur's differentiability theorem (density on open domains).**
If `E` is a separable real Banach space, `U ⊆ E` is open, and `f : E → ℝ` is convex and continuous
on `U`, then `{x ∈ U | GateauxDifferentiableAt ℝ f x}` is dense in `U`, i.e.,
`U ⊆ closure {x ∈ U | GateauxDifferentiableAt ℝ f x}`. -/
theorem dense_setOf_gateauxDifferentiableAt_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) (hcont : ContinuousOn f U) :
    U ⊆ closure {x ∈ U | GateauxDifferentiableAt ℝ f x} := by
  have hbaire : BaireSpace U := hU.baireSpace
  have hdense_sub : Dense ((Subtype.val : U → E) ⁻¹' {x ∈ U | GateauxDifferentiableAt ℝ f x}) :=
    dense_of_mem_residual (mem_residual_preimage_gateauxDifferentiableAt_of_convexOn hU hf hcont)
  intro x hxU
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨⟨y, hyU⟩, hy_ball, hy_diff⟩ := Metric.dense_iff.mp hdense_sub ⟨x, hxU⟩ ε hε
  exact ⟨y, hy_diff, by simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hy_ball⟩

/-- **Global Mazur differentiability theorem ($G_\delta$ part).**
For any continuous convex function `f : E → ℝ` on a separable real normed space `E`,
`{x : E | GateauxDifferentiableAt ℝ f x}` is a `Gδ` subset of `E`. -/
theorem isGδ_setOf_gateauxDifferentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsGδ {x : E | GateauxDifferentiableAt ℝ f x} := by
  simpa using isGδ_setOf_gateauxDifferentiableAt_of_convexOn isOpen_univ hf hcont.continuousOn

/-- **Global Mazur differentiability theorem (density).**
For any continuous convex function `f : E → ℝ` on a separable real Banach space `E`,
`{x : E | GateauxDifferentiableAt ℝ f x}` is dense in `E`. -/
theorem dense_setOf_gateauxDifferentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    Dense {x : E | GateauxDifferentiableAt ℝ f x} := by
  rw [dense_iff_closure_eq]
  exact Set.univ_subset_iff.mp (by
    simpa using dense_setOf_gateauxDifferentiableAt_of_convexOn isOpen_univ hf hcont.continuousOn)

/-- **Global Mazur differentiability theorem (residuality).**
For any continuous convex function `f : E → ℝ` on a separable real Banach space `E`,
`{x : E | GateauxDifferentiableAt ℝ f x}` belongs to `residual E`. -/
theorem mem_residual_setOf_gateauxDifferentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    {x : E | GateauxDifferentiableAt ℝ f x} ∈ residual E :=
  residual_of_dense_Gδ (isGδ_setOf_gateauxDifferentiableAt hf hcont)
    (dense_setOf_gateauxDifferentiableAt hf hcont)

end MazurTheorem

/-! ### Boundary-dense Gâteaux differentiability of Minkowski gauges -/

section GaugeFrontier

private lemma convexOn_gauge_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) :
    ConvexOn ℝ Set.univ (gauge A) := by
  have habs : Absorbent ℝ A := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge A (a • x + b • y)
      ≤ gauge A (a • x) + gauge A (b • y) := gauge_add_le hconv habs (a • x) (b • y)
    _ = a * gauge A x + b * gauge A y := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Positive scaling invariance for Gâteaux derivatives of a Minkowski gauge: if `gauge A` has
Gâteaux derivative `L` at `x` and `0 < c`, then `gauge A` has the same Gâteaux derivative `L` at
`c • x`. -/
theorem hasGateauxDerivAt_gauge_smul_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {L : E →L[ℝ] ℝ} {x : E} {c : ℝ} (hc : 0 < c)
    (hL : HasGateauxDerivAt (gauge A) L x) :
    HasGateauxDerivAt (gauge A) L (c • x) := by
  rw [hasGateauxDerivAt_iff] at hL ⊢
  intro v
  have hline : HasDerivAt (fun t : ℝ ↦ gauge A (x + t • v)) (L v) 0 := hL v
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / c) (1 / c) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const c
  have hcomp : HasDerivAt (fun t : ℝ ↦ gauge A (x + (t / c) • v)) (L v * (1 / c)) 0 := by
    simpa [Function.comp_def, zero_div] using
      (HasDerivAt.comp (0 : ℝ) (by simpa [zero_div] using hline) hdiv)
  have hmul : HasDerivAt (fun t : ℝ ↦ c * gauge A (x + (t / c) • v)) (c * (L v * (1 / c))) 0 :=
    hcomp.const_mul c
  have hcoeff : c * (L v * (1 / c)) = L v := by field_simp [hc.ne']
  have heq : (fun t : ℝ ↦ c * gauge A (x + (t / c) • v)) =
      fun t : ℝ ↦ gauge A (c • x + t • v) := by
    ext t
    rw [← smul_eq_mul, ← gauge_smul_of_nonneg hc.le, smul_add, smul_smul,
      mul_div_cancel₀ t hc.ne']
  rw [heq, hcoeff] at hmul
  exact hmul

/-- For `0 < c`, Gâteaux differentiability of `gauge A` is invariant under scaling by `c`. -/
theorem gateauxDifferentiableAt_gauge_smul_of_pos_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) (x : E) {c : ℝ} (hc : 0 < c) :
    GateauxDifferentiableAt ℝ (gauge A) (c • x) ↔ GateauxDifferentiableAt ℝ (gauge A) x := by
  constructor
  · rintro ⟨L, hL⟩
    have hL' := hasGateauxDerivAt_gauge_smul_of_pos (inv_pos.mpr hc) hL
    rw [inv_smul_smul₀ hc.ne'] at hL'
    exact ⟨L, hL'⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, hasGateauxDerivAt_gauge_smul_of_pos hc hL⟩

/-- **Boundary-dense Gâteaux differentiability of Minkowski gauges.**
If `E` is a separable real Banach space and `A : Set E` is convex with `(0 : E) ∈ interior A`,
then the points of `frontier A` at which `gauge A` is Gâteaux differentiable are dense in
`frontier A`. -/
theorem frontier_subset_closure_gateauxDifferentiableAt_gauge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) :
    frontier A ⊆ closure {x ∈ frontier A | GateauxDifferentiableAt ℝ (gauge A) x} := by
  have hA0 : A ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hcont : Continuous (gauge A) := continuous_gauge hconv hA0
  have hgc : ConvexOn ℝ Set.univ (gauge A) := convexOn_gauge_aux hconv h0
  have hdense := dense_setOf_gateauxDifferentiableAt hgc hcont
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hgy : gauge A y = 1 := (gauge_eq_one_iff_mem_frontier hconv hA0).mpr hy
  let Φ : E → E := fun x ↦ (gauge A x)⁻¹ • x
  have hΦ_cont : ContinuousAt Φ y :=
    (hcont.continuousAt.inv₀ (by rw [hgy]; exact one_ne_zero)).smul continuousAt_id
  have hΦy : Φ y = y := by simp [Φ, hgy]
  have hΦ_nhds : Φ ⁻¹' Metric.ball y ε ∈ 𝓝 y :=
    hΦ_cont.preimage_mem_nhds (by rw [hΦy]; exact Metric.ball_mem_nhds y hε)
  have hpos_nhds : {x : E | 0 < gauge A x} ∈ 𝓝 y :=
    hcont.continuousAt.eventually (by rw [hgy]; exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hΦ_nhds hpos_nhds)
  obtain ⟨x, hx_ball, hx_diff⟩ := Metric.dense_iff.mp hdense y δ hδ_pos
  obtain ⟨hxΦ, hxg_pos⟩ := hδ hx_ball
  refine ⟨Φ x, ⟨?_, ?_⟩, ?_⟩
  · refine (gauge_eq_one_iff_mem_frontier hconv hA0).mp ?_
    dsimp [Φ]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hxg_pos.le), smul_eq_mul, inv_mul_cancel₀ hxg_pos.ne']
  · exact (gateauxDifferentiableAt_gauge_smul_of_pos_iff A x (inv_pos.mpr hxg_pos)).mpr hx_diff
  · simpa [dist_comm] using hxΦ

/-- **Dense sequence of boundary Gâteaux differentiability points for a Minkowski gauge.**
If `E` is a separable real Banach space and `A : Set E` is convex with `(0 : E) ∈ interior A` and
`(frontier A).Nonempty`, then there exists a sequence `x : ℕ → E` lying in `frontier A` at whose
every term `gauge A` is Gâteaux differentiable and whose range is dense in `frontier A`. -/
theorem exists_dense_seq_frontier_gateauxDifferentiableAt_gauge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {A : Set E} (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A)
    (hfront : (frontier A).Nonempty) :
    ∃ x : ℕ → E, (∀ n, x n ∈ frontier A ∧ GateauxDifferentiableAt ℝ (gauge A) (x n)) ∧
      frontier A ⊆ closure (Set.range x) := by
  let S : Set E := {z ∈ frontier A | GateauxDifferentiableAt ℝ (gauge A) z}
  have hsub := frontier_subset_closure_gateauxDifferentiableAt_gauge hconv h0
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hfront
    obtain ⟨z, hzS, -⟩ := Metric.mem_closure_iff.mp (hsub hy) 1 zero_lt_one
    exact ⟨z, hzS⟩
  have hsec : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨D, hD_count, hDS, hS_cl⟩ := exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    obtain ⟨z, hzS⟩ := hS_ne
    obtain ⟨w, hwD, -⟩ := Metric.mem_closure_iff.mp (hS_cl hzS) 1 zero_lt_one
    exact ⟨w, hwD⟩
  obtain ⟨x, hx_range⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨x, fun n ↦ hDS (hx_range ▸ Set.mem_range_self n), ?_⟩
  rw [← hx_range]
  exact hsub.trans (closure_minimal hS_cl isClosed_closure)

end GaugeFrontier

/-! ### Generic norm smoothness and uniqueness of the duality set -/

section DualitySetGeneric

/-- At any nonzero vector `x ≠ 0` in a real normed space `E`, Gâteaux differentiability of the
norm at `x` is equivalent to `TauCeti.dualitySet ℝ x` being a subsingleton. -/
theorem gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    GateauxDifferentiableAt ℝ (norm : E → ℝ) x ↔ (TauCeti.dualitySet ℝ x).Subsingleton := by
  rw [gateauxDifferentiableAt_iff]
  simp only [hasGateauxDerivAt_iff]
  exact (NormedSpace.dualitySet_subsingleton_iff_exists_hasDerivAt (norm_pos_iff.mpr hx)).symm

/-- On any separable real normed space `E`,
`{x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton}` is a `Gδ` subset of `E`. -/
theorem isGδ_setOf_ne_zero_and_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] :
    IsGδ {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} := by
  have heq : {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} =
      ({(0 : E)}ᶜ) ∩ {x : E | GateauxDifferentiableAt ℝ (norm : E → ℝ) x} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hsub⟩
      exact ⟨hx0, (gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mpr hsub⟩
    · rintro ⟨hx0, hdiff⟩
      exact ⟨hx0, (gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mp hdiff⟩
  rw [heq]
  exact isOpen_compl_singleton.isGδ.inter
    (isGδ_setOf_gateauxDifferentiableAt convexOn_univ_norm continuous_norm)

/-- On any separable real normed space `E`, `{x : E | (TauCeti.dualitySet ℝ x).Subsingleton}` is
a `Gδ` subset of `E`. -/
theorem isGδ_setOf_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] :
    IsGδ {x : E | (TauCeti.dualitySet ℝ x).Subsingleton} := by
  have heq : {x : E | (TauCeti.dualitySet ℝ x).Subsingleton} =
      ({(0 : E)} : Set E) ∪ {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
    by_cases hx : x = 0
    · simp [hx, TauCeti.dualitySet_zero]
    · simp [hx]
  rw [heq]
  exact isClosed_singleton.isGδ.union isGδ_setOf_ne_zero_and_subsingleton_dualitySet

/-- On any separable real Banach space `E`, `{x : E | (TauCeti.dualitySet ℝ x).Subsingleton}`
is dense in `E`. -/
theorem dense_setOf_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] :
    Dense {x : E | (TauCeti.dualitySet ℝ x).Subsingleton} := by
  refine (dense_setOf_gateauxDifferentiableAt convexOn_univ_norm continuous_norm).mono ?_
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0, TauCeti.dualitySet_zero]
  · exact (gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mp hx

/-- On any separable real Banach space `E`, `{x : E | (TauCeti.dualitySet ℝ x).Subsingleton}`
belongs to `residual E`. -/
theorem mem_residual_setOf_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] :
    {x : E | (TauCeti.dualitySet ℝ x).Subsingleton} ∈ residual E :=
  residual_of_dense_Gδ isGδ_setOf_subsingleton_dualitySet dense_setOf_subsingleton_dualitySet

/-- On any nontrivial separable real Banach space `E`,
`{x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton}` is dense in `E`. -/
theorem dense_setOf_ne_zero_and_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [Nontrivial E] :
    Dense {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} := by
  have heq : {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} =
      ({(0 : E)}ᶜ) ∩ {x : E | GateauxDifferentiableAt ℝ (norm : E → ℝ) x} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx0, hsub⟩ ↦
      ⟨hx0, (gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mpr hsub⟩,
      fun ⟨hx0, hdiff⟩ ↦
      ⟨hx0, (gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mp hdiff⟩⟩
  have hdense_compl : Dense ({(0 : E)}ᶜ : Set E) := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx0 : x = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : E := (r / (2 * ‖v‖)) • v
      have hw_ne : w ≠ 0 := smul_ne_zero (div_pos hr (by positivity)).ne' hv
      have hw_ball : w ∈ Metric.ball x r := by
        rw [Metric.mem_ball, hx0, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
        have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
        rw [hcalc]
        exact half_lt_self hr
      exact ⟨w, hw_ball, hw_ne⟩
    · exact ⟨x, Metric.mem_ball_self hr, hx0⟩
  rw [heq]
  have hcont_norm : Continuous (norm : E → ℝ) := continuous_norm
  exact hdense_compl.inter_of_Gδ
    isOpen_compl_singleton.isGδ
    (isGδ_setOf_gateauxDifferentiableAt convexOn_univ_norm hcont_norm)
    (dense_setOf_gateauxDifferentiableAt convexOn_univ_norm hcont_norm)

/-- On any nontrivial separable real Banach space `E`,
`{x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton}` belongs to `residual E`. -/
theorem mem_residual_setOf_ne_zero_and_subsingleton_dualitySet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [Nontrivial E] :
    {x : E | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} ∈ residual E :=
  residual_of_dense_Gδ isGδ_setOf_ne_zero_and_subsingleton_dualitySet
    dense_setOf_ne_zero_and_subsingleton_dualitySet

end DualitySetGeneric

/-! ### Exact characterization, non-vacuity, and sharpness on $\ell^1$ spaces -/

section LpOneAndSharpness

private lemma norm_add_smul_single_lp_one {ι : Type*} [DecidableEq ι]
    (x : lp (fun _ : ι ↦ ℝ) 1) {k : ι} (hxk : x k = 0) (t : ℝ) :
    ‖x + t • lp.single (E := fun _ : ι ↦ ℝ) 1 k (1 : ℝ)‖ = ‖x‖ + |t| := by
  let y : lp (fun _ : ι ↦ ℝ) 1 := lp.single (E := fun _ : ι ↦ ℝ) 1 k (1 : ℝ)
  have hxsum : HasSum (fun i : ι ↦ ‖x i‖) ‖x‖ := lp.hasSum_norm_one x
  have hysum : HasSum (fun i : ι ↦ ‖(x + t • y) i‖) ‖x + t • y‖ := lp.hasSum_norm_one (x + t • y)
  have hdiff : HasSum (fun i : ι ↦ ‖(x + t • y) i‖ - ‖x i‖) (‖x + t • y‖ - ‖x‖) :=
    hysum.sub hxsum
  have hsingle : HasSum (fun i : ι ↦ ‖(x + t • y) i‖ - ‖x i‖) |t| := by
    have heq : (fun i : ι ↦ ‖(x + t • y) i‖ - ‖x i‖) = fun i : ι ↦ if i = k then |t| else 0 := by
      ext i
      have hpt : (x + t • y) i = x i + t * y i := rfl
      by_cases hik : i = k
      · subst hik
        rw [hpt, hxk]
        simp [y]
      · rw [hpt]
        simp [y, hik]
    rw [heq]
    exact hasSum_ite_eq k |t|
  linarith [hdiff.unique hsingle]

/-- On `lp (fun _ : ι ↦ ℝ) 1` for any index type `ι`, the `ℓ¹` norm is not Gâteaux differentiable
at any vector `x` possessing a vanishing coordinate `x k = 0`. -/
theorem not_gateauxDifferentiableAt_norm_lp_one_of_apply_eq_zero {ι : Type*}
    {x : lp (fun _ : ι ↦ ℝ) 1} {k : ι} (hxk : x k = 0) :
    ¬ GateauxDifferentiableAt ℝ (norm : lp (fun _ : ι ↦ ℝ) 1 → ℝ) x := by
  classical
  rintro ⟨L, hL⟩
  rw [hasGateauxDerivAt_iff] at hL
  let y : lp (fun _ : ι ↦ ℝ) 1 := lp.single (E := fun _ : ι ↦ ℝ) 1 k (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (L y) 0 := hL y
  have heq : (fun t : ℝ ↦ ‖x + t • y‖) = fun t : ℝ ↦ ‖x‖ + |t| :=
    funext (norm_add_smul_single_lp_one x hxk)
  rw [heq] at hline
  have habs : HasDerivAt (abs : ℝ → ℝ) (L y) 0 := by
    have hsub := hline.sub (hasDerivAt_const (0 : ℝ) ‖x‖)
    simpa [Pi.sub_def] using hsub
  exact not_differentiableAt_abs_zero habs.differentiableAt

/-- **Exact characterization of Gâteaux differentiability of the `ℓ¹(ℕ, ℝ)` norm.**
An element `x : lp (fun _ : ℕ ↦ ℝ) 1` is a point of Gâteaux differentiability of `norm` if and
only if every coordinate `x n` is nonzero. -/
theorem gateauxDifferentiableAt_norm_lp_one_iff (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x ↔ ∀ n : ℕ, x n ≠ 0 := by
  constructor
  · intro hdiff n hxn
    exact not_gateauxDifferentiableAt_norm_lp_one_of_apply_eq_zero hxn hdiff
  · intro hnz
    have hx0 : x ≠ 0 := fun hzero ↦ hnz 0 (by simp [hzero])
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0]
    intro f₁ hf₁ f₂ hf₂
    refine lp.ext_continuousLinearMap (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) (p := 1)
      (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) fun n ↦ ?_
    ext
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
    have hmul : ∀ {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}, f ∈ TauCeti.dualitySet ℝ x →
        x n * (‖x‖⁻¹ * f (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))) = |x n| := by
      intro f hf
      obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := ‖x‖⁻¹ • f
      have hgn : ‖g‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), hfn,
          inv_mul_cancel₀ hx_pos.ne']
      have hgx : g x = ‖x‖ := by
        simp [g, hfx, sq, inv_mul_cancel_left₀ hx_pos.ne']
      have hsum_single : HasSum (fun m : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (x m)) x :=
        lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) x
      have hsum_g : HasSum (fun m : ℕ ↦ x m * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)))
          ‖x‖ := by
        have hmap := hsum_single.map g g.continuous
        rw [hgx] at hmap
        refine hmap.congr_fun fun m ↦ ?_
        dsimp only [Function.comp_def]
        have hsm : lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (x m) =
            x m • lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ) := by
          simpa [smul_eq_mul] using
            (lp.single_smul (E := fun _ : ℕ ↦ ℝ) 1 m (x m) (1 : ℝ))
        rw [hsm, map_smul, smul_eq_mul]
      have hsum_norm : HasSum (fun m : ℕ ↦ |x m|) ‖x‖ := by
        simpa using lp.hasSum_norm_one x
      have hsum_zero : HasSum
          (fun m : ℕ ↦ |x m| - x m * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))) 0 := by
        simpa using hsum_norm.sub hsum_g
      have hnonneg : ∀ m : ℕ,
          0 ≤ |x m| - x m * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)) := by
        intro m
        have hcm : |g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))| ≤ 1 := by
          calc |g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))|
              = ‖g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))‖ := rfl
            _ ≤ ‖g‖ * ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)‖ := g.le_opNorm _
            _ ≤ 1 * 1 := by
                gcongr
                rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
                simp
            _ = 1 := mul_one 1
        have hle_abs : x m * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)) ≤
            |x m| * |g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))| := by
          simpa [abs_mul] using
            le_abs_self (x m * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)))
        have hle_x : |x m| * |g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ))| ≤ |x m| := by
          simpa using mul_le_mul_of_nonneg_left hcm (abs_nonneg (x m))
        linarith
      have hterm : |x n| - x n * g (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) = 0 :=
        congrFun ((hasSum_zero_iff_of_nonneg hnonneg).mp hsum_zero) n
      simpa [g] using (sub_eq_zero.mp hterm).symm
    have h12 : x n * (‖x‖⁻¹ * f₁ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))) =
        x n * (‖x‖⁻¹ * f₂ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))) :=
      (hmul hf₁).trans (hmul hf₂).symm
    exact mul_left_cancel₀ (inv_ne_zero hx_pos.ne') (mul_left_cancel₀ (hnz n) h12)

/-- The `ℓ¹(ℕ, ℝ)` norm is not Gâteaux differentiable at any coordinate vector
`lp.single 1 n (1 : ℝ)`. -/
theorem not_gateauxDifferentiableAt_norm_lp_one_single (n : ℕ) :
    ¬ GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) :=
  not_gateauxDifferentiableAt_norm_lp_one_of_apply_eq_zero
    (lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n 1 (by omega : n + 1 ≠ n))

/-- The `ℓ¹(ℕ, ℝ)` norm is not Gâteaux differentiable everywhere (Mazur's theorem does not upgrade
to everywhere differentiability). -/
theorem not_gateauxDifferentiableAt_norm_lp_real_one :
    ¬ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1,
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x :=
  fun h ↦ not_gateauxDifferentiableAt_norm_lp_one_single 0 (h _)

/-- There exists a nonzero vector in `ℓ¹(ℕ, ℝ)` where the `ℓ¹` norm fails to be Gâteaux
differentiable. -/
theorem exists_ne_zero_not_gateauxDifferentiableAt_norm_lp_one :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) 1, x ≠ 0 ∧
      ¬ GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x := by
  refine ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ), ?_,
    not_gateauxDifferentiableAt_norm_lp_one_single 0⟩
  intro h0
  have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h0
  simp at hcoord

/-- `ℓ¹(ℕ, ℝ)` does not have a smooth norm. -/
theorem not_isSmoothNorm_lp_one : ¬ NormedSpace.IsSmoothNorm (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hsmooth
  obtain ⟨x, hx0, hnot⟩ := exists_ne_zero_not_gateauxDifferentiableAt_norm_lp_one
  exact hnot ((gateauxDifferentiableAt_norm_iff_dualitySet_subsingleton hx0).mpr
    (NormedSpace.IsSmoothNorm.dualitySet_subsingleton x))

/-- The Gâteaux differentiability locus of the norm on `ℓ¹(ℕ, ℝ)` is a `Gδ` subset of
`ℓ¹(ℕ, ℝ)`. -/
theorem isGδ_setOf_gateauxDifferentiableAt_norm_lp_one :
    IsGδ {x : lp (fun _ : ℕ ↦ ℝ) 1 |
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x} := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := lp.separableSpace (by norm_num)
  exact isGδ_setOf_gateauxDifferentiableAt convexOn_univ_norm continuous_norm

/-- By Mazur's theorem and separability of `ℓ¹(ℕ, ℝ)`, the norm on `ℓ¹(ℕ, ℝ)` is Gâteaux
differentiable on a dense subset of `ℓ¹(ℕ, ℝ)`. -/
theorem dense_setOf_gateauxDifferentiableAt_norm_lp_one :
    Dense {x : lp (fun _ : ℕ ↦ ℝ) 1 |
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x} := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := lp.separableSpace (by norm_num)
  exact dense_setOf_gateauxDifferentiableAt convexOn_univ_norm continuous_norm

/-- Non-vacuity witness on `ℓ¹(ℕ, ℝ)`: the geometric sequence `(2⁻¹)ⁿ` is a nonzero element of
`ℓ¹(ℕ, ℝ)` at which the `ℓ¹` norm is Gâteaux differentiable. -/
theorem exists_gateauxDifferentiableAt_norm_lp_one :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) 1, x ≠ 0 ∧
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ) x := by
  have hmem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 1 :=
    Memℓp.of_norm_le_geometric (C := 1) (r := 1 / 2) (by norm_num) (by norm_num)
      (fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]) one_ne_zero
  let x : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hmem⟩
  refine ⟨x, ?_, (gateauxDifferentiableAt_norm_lp_one_iff x).mpr fun n ↦ by positivity⟩
  intro h0
  have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h0
  simp [x] at hcoord

/-- **Sharpness of separability in Mazur's theorem.**
On the non-separable real Banach space `lp (fun _ : ℝ ↦ ℝ) 1`, every vector has countable support
and hence a vanishing coordinate, so the norm is nowhere Gâteaux differentiable. -/
theorem not_gateauxDifferentiableAt_norm_lp_real_index_one (x : lp (fun _ : ℝ ↦ ℝ) 1) :
    ¬ GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℝ ↦ ℝ) 1 → ℝ) x := by
  have hsum : Summable (fun r : ℝ ↦ ‖x r‖) := by
    simpa using (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hsupp : {r : ℝ | ‖x r‖ ≠ 0}.Countable := hsum.countable_support
  have hzero : ∃ r : ℝ, x r = 0 := by
    by_contra hnone
    push Not at hnone
    have huniv : ({r : ℝ | ‖x r‖ ≠ 0} : Set ℝ) = Set.univ := by
      ext r
      simp [hnone r]
    rw [huniv] at hsupp
    exact not_countable_univ hsupp
  obtain ⟨r, hr⟩ := hzero
  exact not_gateauxDifferentiableAt_norm_lp_one_of_apply_eq_zero hr

/-- The Gâteaux differentiability locus of the norm on `lp (fun _ : ℝ ↦ ℝ) 1` is empty, hence
not dense. -/
theorem not_dense_setOf_gateauxDifferentiableAt_norm_lp_real_index_one :
    ¬ Dense {x : lp (fun _ : ℝ ↦ ℝ) 1 |
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℝ ↦ ℝ) 1 → ℝ) x} := by
  intro hdense
  have hempty : {x : lp (fun _ : ℝ ↦ ℝ) 1 |
      GateauxDifferentiableAt ℝ (norm : lp (fun _ : ℝ ↦ ℝ) 1 → ℝ) x} = ∅ :=
    Set.eq_empty_of_forall_notMem not_gateauxDifferentiableAt_norm_lp_real_index_one
  rw [hempty] at hdense
  have hcl := hdense.closure_eq
  rw [closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- **Sharpness of completeness in Mazur's theorem.**
On the incomplete separable normed subspace `c₀₀(ℕ) ⊂ ℓ¹(ℕ, ℝ)` spanned by the coordinate
vectors, the induced `ℓ¹` norm is nowhere Gâteaux differentiable, so its Gâteaux differentiability
locus is empty and not dense. -/
theorem not_dense_setOf_gateauxDifferentiableAt_norm_span_single_lp_one :
    let V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ))
    (∀ x : V, ¬ GateauxDifferentiableAt ℝ (norm : V → ℝ) x) ∧
      ¬ Dense {x : V | GateauxDifferentiableAt ℝ (norm : V → ℝ) x} := by
  intro V
  have hnowhere : ∀ x : V, ¬ GateauxDifferentiableAt ℝ (norm : V → ℝ) x := by
    intro x hdiff
    have hvanish : ∀ u ∈ V, ∃ N : ℕ, ∀ m ≥ N, u m = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
          obtain ⟨n, rfl⟩ := hu
          exact ⟨n + 1, fun m hm ↦ lp.single_apply_ne 1 n 1 (by omega)⟩
      | zero =>
          exact ⟨0, fun _ _ ↦ rfl⟩
      | add u w _ _ ihu ihw =>
          obtain ⟨Nu, hNu⟩ := ihu
          obtain ⟨Nw, hNw⟩ := ihw
          exact ⟨max Nu Nw, fun m hm ↦ by
            simp [hNu m ((le_max_left Nu Nw).trans hm), hNw m ((le_max_right Nu Nw).trans hm)]⟩
      | smul c u _ ihu =>
          obtain ⟨Nu, hNu⟩ := ihu
          exact ⟨Nu, fun m hm ↦ by simp [hNu m hm]⟩
    obtain ⟨k, hk⟩ := hvanish x.1 x.2
    let y : V := ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ),
      Submodule.subset_span (Set.mem_range_self k)⟩
    obtain ⟨L, hL⟩ := hdiff
    rw [hasGateauxDerivAt_iff] at hL
    have hline : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (L y) 0 := hL y
    have heq : (fun t : ℝ ↦ ‖x + t • y‖) = fun t : ℝ ↦ ‖x‖ + |t| := by
      ext t
      simpa [y, AddSubgroupClass.coe_norm] using norm_add_smul_single_lp_one x.1 (hk k le_rfl) t
    rw [heq] at hline
    have habs : HasDerivAt (abs : ℝ → ℝ) (L y) 0 := by
      have hsub := hline.sub (hasDerivAt_const (0 : ℝ) ‖x‖)
      simpa [Pi.sub_def] using hsub
    exact not_differentiableAt_abs_zero habs.differentiableAt
  refine ⟨hnowhere, fun hdense ↦ ?_⟩
  have hempty : {x : V | GateauxDifferentiableAt ℝ (norm : V → ℝ) x} = ∅ :=
    Set.eq_empty_of_forall_notMem hnowhere
  rw [hempty] at hdense
  have hcl := hdense.closure_eq
  rw [closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- **Sharpness of `[Nontrivial E]` for nonzero duality-set density.**
On the zero space `Fin 0 → ℝ`, the set `{x | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton}` is
empty and therefore not dense. -/
theorem not_dense_setOf_ne_zero_and_subsingleton_dualitySet_fin_zero :
    ¬ Dense {x : Fin 0 → ℝ | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} := by
  intro hdense
  have hempty : {x : Fin 0 → ℝ | x ≠ 0 ∧ (TauCeti.dualitySet ℝ x).Subsingleton} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1 (Subsingleton.elim x 0)
  rw [hempty] at hdense
  have hcl := hdense.closure_eq
  rw [closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- **Sharpness of `(frontier A).Nonempty` for boundary sequence extraction.**
For `A = Set.univ`, `Convex ℝ A` and `0 ∈ interior A` hold, yet `frontier A = ∅`, so no sequence
`x : ℕ → E` satisfies `∀ n, x n ∈ frontier A`. -/
theorem not_exists_seq_frontier_univ (E : Type*) [TopologicalSpace E] :
    ¬ ∃ x : ℕ → E, ∀ n : ℕ, x n ∈ frontier (Set.univ : Set E) := by
  rintro ⟨x, hx⟩
  simpa [frontier_univ] using hx 0

end LpOneAndSharpness

end Convex
