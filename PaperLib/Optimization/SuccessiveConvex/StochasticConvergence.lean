/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SuccessiveConvex.Stationarity

import Mathlib.Analysis.PSeries
import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Almost-Sure CSSCA Convergence and Deterministic MM-SCA Convergence

Deterministic Majorization–Minimization SCA (MM-SCA) convergence and almost-sure Constrained
Stochastic Successive Convex/Concave Approximation (CSSCA) convergence in real Hilbert spaces:

1. **Deterministic MM-SCA convergence**:
   Monotone objective ascent, primal feasibility, square-summable steps, and cluster-point KKT
   stationarity for deterministic majorization-minimization SCA
   (`Optimization.deterministic_mm_sca_monotone_and_tendsto`).
2. **Almost-sure CSSCA KKT stationarity and convergence**:
   Almost-sure subsequential and full-sequence CSSCA KKT stationarity
   (`Optimization.cssca_ae_subseq_stationarity`, `Optimization.cssca_ae_stationarity`,
   `Optimization.cssca_ae_tendsto_of_unique_stationary`), and the `Optimization.quadSurrogateEval` +
   `Optimization.qQuadBallMax` closed-ball specialization
   (`Optimization.cssca_qQuadBallMax_ae_stationarity`).

## Main declarations

- **Deterministic MM-SCA and almost-sure CSSCA convergence**:
  `Optimization.deterministic_mm_sca_monotone_and_tendsto`,
  `Optimization.cssca_ae_subseq_stationarity`,
  `Optimization.cssca_ae_stationarity`,
  `Optimization.cssca_ae_tendsto_of_unique_stationary`,
  `Optimization.cssca_qQuadBallMax_ae_stationarity`.
-/

section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Optimization

section DeterministicMMSCA

private lemma strongConcaveOn_qQuad_on' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (ε : ℝ) (p : E) (q : ℝ) :
    StrongConcaveOn C (2 * (-ε)) (qQuad ε p q) :=
  ⟨hC, fun _ _ _ _ _ _ ha hb hab ↦ (strongConcaveOn_qQuad ε p q).2 (Set.mem_univ _) (Set.mem_univ _)
    ha hb hab⟩

private lemma concaveOn_qQuad_on' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {ε : ℝ} (hε : ε < 0) (p : E) (q : ℝ) :
    ConcaveOn ℝ C (qQuad ε p q) :=
  strongConcaveOn_zero.mp ((strongConcaveOn_qQuad_on' hC ε p q).mono (by linarith))

/-- **Deterministic Majorization–Minimization SCA (MM-SCA) convergence**:
for strongly concave minorizing quadratic surrogates `qQuad ε (p₀ r) (q₀ r) ≤ f₀` and
`qQuad ε (p₁ r) (q₁ r) ≤ f₁` tangent to `(f₀, f₁)` at `x r` on a bounded closed convex set `C`
with uniform Slater point `x_s ∈ C`, the iterates `x r` stay primal feasible, achieve strict
quadratic ascent `f₀ (x r) + ((-ε) / 2) * ‖x (r + 1) - x r‖ ^ 2 ≤ f₀ (x (r + 1))`, satisfy
`∑ ‖x (r + 1) - x r‖ ^ 2 < ∞`, and when `C` is compact every cluster point of `x` is KKT
stationary (`Optimization.IsKKTStationaryOn C f₀ f₁ xStar`). -/
public theorem deterministic_mm_sca_monotone_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ : ℝ} (hε : ε < 0) (hδ : 0 < δ)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {x p₀ p₁ : ℕ → E} {q₀ q₁ : ℕ → ℝ}
    (hx0 : x 0 ∈ C) (hf₁0 : 0 ≤ f₁ (x 0))
    (hmin₀ : ∀ r, ∀ y ∈ C, qQuad ε (p₀ r) (q₀ r) y ≤ f₀ y)
    (hmin₁ : ∀ r, ∀ y ∈ C, qQuad ε (p₁ r) (q₁ r) y ≤ f₁ y)
    (htang_val₀ : ∀ r, qQuad ε (p₀ r) (q₀ r) (x r) = f₀ (x r))
    (htang_val₁ : ∀ r, qQuad ε (p₁ r) (q₁ r) (x r) = f₁ (x r))
    (htang_grad₀ : ∀ r, gradient (qQuad ε (p₀ r) (q₀ r)) (x r) = gradient f₀ (x r))
    (htang_grad₁ : ∀ r, gradient (qQuad ε (p₁ r) (q₁ r)) (x r) = gradient f₁ (x r))
    (hx_succ_mem : ∀ r, x (r + 1) ∈ C)
    (hx_succ_feas : ∀ r, 0 ≤ qQuad ε (p₁ r) (q₁ r) (x (r + 1)))
    (hx_succ_max : ∀ r, ∀ y ∈ C, 0 ≤ qQuad ε (p₁ r) (q₁ r) y →
      qQuad ε (p₀ r) (q₀ r) y ≤ qQuad ε (p₀ r) (q₀ r) (x (r + 1)))
    (hSlater : ∃ x_s ∈ C, ∀ r, δ ≤ qQuad ε (p₁ r) (q₁ r) x_s) :
    (∀ r, x r ∈ C ∧ 0 ≤ f₁ (x r)) ∧
    (∀ r, f₀ (x r) + ((-ε) / 2) * ‖x (r + 1) - x r‖ ^ 2 ≤ f₀ (x (r + 1))) ∧
    (Monotone (fun r ↦ f₀ (x r)) ∧ Tendsto (fun r ↦ f₀ (x r)) atTop (𝓝 (⨆ r, f₀ (x r)))) ∧
    (Summable (fun r ↦ ‖x (r + 1) - x r‖ ^ 2) ∧ Tendsto (fun r ↦ ‖x (r + 1) - x r‖) atTop (𝓝 0)) ∧
    (IsCompact C →
      (∃ xStar ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) ∧
        IsKKTStationaryOn C f₀ f₁ xStar) ∧
      (∀ xStar : E, MapClusterPt xStar atTop x → IsKKTStationaryOn C f₀ f₁ xStar)) := by
  have hfeas_all : ∀ r, x r ∈ C ∧ 0 ≤ f₁ (x r) := by
    intro r
    induction r with
    | zero => exact ⟨hx0, hf₁0⟩
    | succ r _ =>
      exact ⟨hx_succ_mem r, (hx_succ_feas r).trans (hmin₁ r (x (r + 1)) (hx_succ_mem r))⟩
  have hsur₀_exact : ∀ r y, qQuad ε (p₀ r) (q₀ r) y =
      f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2 := by
    intro r y
    rw [qQuad_eq_add_inner_add_sq ε (p₀ r) (q₀ r) y (x r), htang_val₀ r, htang_grad₀ r]
  have hsur₁_exact : ∀ r y, qQuad ε (p₁ r) (q₁ r) y =
      f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2 := by
    intro r y
    rw [qQuad_eq_add_inner_add_sq ε (p₁ r) (q₁ r) y (x r), htang_val₁ r, htang_grad₁ r]
  have hsur₀_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
      (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0) := by
    have heq : (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
        (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) = fun _ ↦ 0 := by
      ext r
      have himg : ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
          (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C) ⊆ {0} := by
        rintro _ ⟨y, _, rfl⟩
        change |qQuad ε (p₀ r) (q₀ r) y -
            (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ∈ ({0} : Set ℝ)
        rw [hsur₀_exact r y, sub_self, abs_zero, Set.mem_singleton_iff]
      rcases ((fun y ↦ |qQuad ε (p₀ r) (q₀ r) y -
          (f₀ (x r) + ⟪gradient f₀ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)
          |>.eq_empty_or_nonempty with hemp | hne
      · simp only [hemp, Real.sSup_empty]
      · obtain ⟨_, y, hy, rfl⟩ := hne
        exact le_antisymm
          (csSup_le ⟨_, y, hy, rfl⟩ fun z hz ↦ le_of_eq (Set.mem_singleton_iff.mp (himg hz)))
          (le_csSup ⟨0, fun z hz ↦ le_of_eq (Set.mem_singleton_iff.mp (himg hz))⟩
            ⟨y, hy, by dsimp only; rw [hsur₀_exact r y, sub_self, abs_zero]⟩)
    rw [heq]; exact tendsto_const_nhds
  have hsur₁_unif : Tendsto (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) atTop (𝓝 0) := by
    have heq : (fun r ↦ sSup ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
        (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)) = fun _ ↦ 0 := by
      ext r
      have himg : ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
          (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C) ⊆ {0} := by
        rintro _ ⟨y, _, rfl⟩
        change |qQuad ε (p₁ r) (q₁ r) y -
            (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ∈ ({0} : Set ℝ)
        rw [hsur₁_exact r y, sub_self, abs_zero, Set.mem_singleton_iff]
      rcases ((fun y ↦ |qQuad ε (p₁ r) (q₁ r) y -
          (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)|) '' C)
          |>.eq_empty_or_nonempty with hemp | hne
      · simp only [hemp, Real.sSup_empty]
      · obtain ⟨_, y, hy, rfl⟩ := hne
        exact le_antisymm
          (csSup_le ⟨_, y, hy, rfl⟩ fun z hz ↦ le_of_eq (Set.mem_singleton_iff.mp (himg hz)))
          (le_csSup ⟨0, fun z hz ↦ le_of_eq (Set.mem_singleton_iff.mp (himg hz))⟩
            ⟨y, hy, by dsimp only; rw [hsur₁_exact r y, sub_self, abs_zero]⟩)
    rw [heq]; exact tendsto_const_nhds
  obtain ⟨M_lam, _, hKKT_step⟩ := exists_uniform_kkt_multiplier_seq hC_conv hC_bdd
    hε hδ hf₀_diff hf₀_lip (fun r ↦ (hfeas_all r).1) hx_succ_mem hx_succ_feas hx_succ_max
    hSlater hsur₀_unif
  have hascent : ∀ r, f₀ (x r) + ((-ε) / 2) * ‖x (r + 1) - x r‖ ^ 2 ≤ f₀ (x (r + 1)) := by
    intro r
    obtain ⟨lam, hlam0, _, hcomp, hlag, _⟩ := hKKT_step r
    have hsc₀ := strongConcaveOn_qQuad_on' hC_conv ε (p₀ r) (q₀ r)
    have hc₁ := concaveOn_qQuad_on' hC_conv hε (p₁ r) (q₁ r)
    have hL_sc := strongConcaveOn_add_concaveOn hsc₀ hc₁ hlam0
    have hgrowth := strongConcaveOn_quadratic_growth_of_isMaxOn hL_sc (hx_succ_mem r)
      (fun y hy ↦ by dsimp only; rw [hcomp, add_zero]; exact hlag y hy) (x r) (hfeas_all r).1
    rw [norm_sub_rev, hcomp, add_zero, htang_val₀ r, htang_val₁ r] at hgrowth
    have hmin_next := hmin₀ r (x (r + 1)) (hx_succ_mem r)
    have hlam_nn : 0 ≤ lam * f₁ (x r) := mul_nonneg hlam0 (hfeas_all r).2
    have h2ε : (2 * (-ε)) / 4 = (-ε) / 2 := by ring
    linarith
  obtain ⟨_, _, B₀, _, _, hf₀_bdd, _⟩ :=
    bdd_and_lip_on_of_gradient_lip hC_conv hC_bdd hf₀_diff hf₀_lip
  have hmono : Monotone (fun r ↦ f₀ (x r)) := monotone_nat_of_le_succ fun r ↦ by
    have := hascent r
    have hnn : 0 ≤ ((-ε) / 2) * ‖x (r + 1) - x r‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hbdd_above : BddAbove (Set.range (fun r ↦ f₀ (x r))) := by
    refine ⟨B₀, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (abs_le.mp (hf₀_bdd (x r) (hfeas_all r).1)).2
  have hsum_sq : Summable (fun r ↦ ‖x (r + 1) - x r‖ ^ 2) := by
    have hε_pos : 0 < (-ε) / 2 := by linarith
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := (2 * B₀) / ((-ε) / 2)) fun N ↦ ?_
    have htele : ((-ε) / 2) * ∑ r ∈ Finset.range N, ‖x (r + 1) - x r‖ ^ 2 ≤
        f₀ (x N) - f₀ (x 0) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hascent N]
    have hN_le := (abs_le.mp (hf₀_bdd (x N) (hfeas_all N).1)).2
    have h0_ge := (abs_le.mp (hf₀_bdd (x 0) hx0)).1
    exact (le_div_iff₀' hε_pos).mpr (by linarith)
  have hstep_lim : Tendsto (fun r ↦ ‖x (r + 1) - x r‖) atTop (𝓝 0) := by
    simpa using hsum_sq.tendsto_atTop_zero.sqrt
  have hpt₁ : ∀ r, ∀ y ∈ C, |qQuad ε (p₁ r) (q₁ r) y -
      (f₁ (x r) + ⟪gradient f₁ (x r), y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)| ≤
      sSup ((fun z ↦ |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)|) '' C) := by
    intro r y hy
    have h0 : ∀ z ∈ C, |qQuad ε (p₁ r) (q₁ r) z -
        (f₁ (x r) + ⟪gradient f₁ (x r), z - x r⟫_ℝ + ε * ‖z - x r‖ ^ 2)| = 0 := by
      intro z _; rw [hsur₁_exact r z, sub_self, abs_zero]
    rw [h0 y hy]
    exact le_csSup ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact le_of_eq (h0 z hz)⟩
      ⟨y, hy, h0 y hy⟩
  have hf₁_cont : ContinuousOn f₁ C := fun z hz ↦ (hf₁_diff z hz).continuousAt.continuousWithinAt
  have hcl_kkt : ∀ xStar : E, MapClusterPt xStar atTop x → IsKKTStationaryOn C f₀ f₁ xStar := by
    intro xStar hcl
    obtain ⟨φ, hφ_mono, hx_lim⟩ := hcl.tendsto_subseq
    have hxStar_mem : xStar ∈ C :=
      hC_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ (hfeas_all (φ k)).1)
    have hf₁_lim : Tendsto (fun k ↦ f₁ (x (φ k))) atTop (𝓝 (f₁ xStar)) :=
      (hf₁_cont xStar hxStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (Eventually.of_forall fun k ↦ (hfeas_all (φ k)).1))
    have hfeas_star : 0 ≤ f₁ xStar :=
      ge_of_tendsto hf₁_lim (Eventually.of_forall fun k ↦ (hfeas_all (φ k)).2)
    obtain ⟨_, _, _, _, hkkt⟩ := isKKTStationaryOn_of_subseq_tendsto
      hf₀_lip hf₁_lip hf₁_diff (fun r ↦ (hfeas_all r).1) hx_succ_mem
      (by simp [htang_grad₀]) (by simp [htang_grad₁]) hsur₁_unif hpt₁
      (fun r ↦ let ⟨lam, h1, h2, h3, _, h5⟩ := hKKT_step r; ⟨lam, h1, h2, h3, h5⟩)
      hxStar_mem hfeas_star hφ_mono hx_lim (hstep_lim.comp hφ_mono.tendsto_atTop)
    exact hkkt
  refine ⟨hfeas_all, hascent, ⟨hmono, tendsto_atTop_ciSup hmono hbdd_above⟩, ⟨hsum_sq, hstep_lim⟩,
    fun hC_comp ↦ ?_⟩
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hx_lim⟩ :=
    hC_comp.tendsto_subseq (fun r ↦ (hfeas_all r).1)
  have hcl : MapClusterPt xStar atTop x := by
    rw [MapClusterPt, ClusterPt]
    have hmap_le : Filter.map (x ∘ φ) atTop ≤ Filter.map x atTop := by
      rw [← Filter.map_map]; exact Filter.map_mono hφ_mono.tendsto_atTop
    exact neBot_of_le (le_inf hx_lim hmap_le)
  exact ⟨⟨xStar, hxStar_mem, φ, hφ_mono, hx_lim, hcl_kkt xStar hcl⟩, hcl_kkt⟩

end DeterministicMMSCA

/-! ### Almost-Sure CSSCA Stationarity and Convergence -/

section AlmostSureCSSCA

private lemma stronglyMeasurable_cssca_iterates {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x xHat : ℕ → Ω → E} {γ : ℕ → ℝ}
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ r] (xHat r))
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω + γ r • xHat r ω) :
    (∀ r, StronglyMeasurable[ℱ r] (x r)) ∧ (∀ r, StronglyMeasurable[ℱ r] (x (r + 1))) := by
  have hx_meas : ∀ r, StronglyMeasurable[ℱ r] (x r) := by
    intro r
    induction r with
    | zero => exact hx0_meas
    | succ r ih =>
      have h1 : StronglyMeasurable[ℱ (r + 1)] (x r) := ih.mono (ℱ.mono r.le_succ)
      have h2 : StronglyMeasurable[ℱ (r + 1)] (xHat r) := (hxHat_meas r).mono (ℱ.mono r.le_succ)
      have heq : x (r + 1) = fun ω ↦ (1 - γ r) • x r ω + γ r • xHat r ω := funext (hx_upd r)
      rw [heq]; exact (h1.const_smul (1 - γ r)).add (h2.const_smul (γ r))
  refine ⟨hx_meas, fun r ↦ ?_⟩
  have heq : x (r + 1) = fun ω ↦ (1 - γ r) • x r ω + γ r • xHat r ω := funext (hx_upd r)
  rw [heq]; exact ((hx_meas r).const_smul (1 - γ r)).add ((hxHat_meas r).const_smul (γ r))

private lemma summable_cssca_step_sq_div_tau
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_bdd : Bornology.IsBounded C)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hγ_pos : ∀ r, 0 < γ r)
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    {x xHat : ℕ → Ω → E} (hx_mem : ∀ r ω, x r ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω + γ r • xHat r ω) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ ‖x (r + 1) ω - x r ω‖ ^ 2 / τ r) := by
  obtain ⟨R_c, hR_c⟩ := hC_bdd.exists_norm_le
  let D : ℝ := 2 * max R_c 0 + 1
  refine Filter.Eventually.of_forall fun ω ↦ Summable.of_nonneg_of_le
    (fun r ↦ div_nonneg (sq_nonneg _) (hτ_pos r).le) (fun r ↦ ?_) (hγτ_sum.mul_left (D ^ 2))
  have hdiff : x (r + 1) ω - x r ω = γ r • (xHat r ω - x r ω) := by
    rw [hx_upd r ω, sub_smul, one_smul, smul_sub]; abel
  have hnorm : ‖xHat r ω - x r ω‖ ≤ D := by
    have := norm_sub_le (xHat r ω) (x r ω)
    have h1 := (hR_c (xHat r ω) (hxHat_mem r ω)).trans (le_max_left R_c 0)
    have h2 := (hR_c (x r ω) (hx_mem r ω)).trans (le_max_left R_c 0)
    dsimp only [D]; linarith
  rw [hdiff, norm_smul, Real.norm_of_nonneg (hγ_pos r).le, mul_pow,
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (div_nonneg (sq_nonneg _) (hτ_pos r).le)).trans_eq (mul_comm _ _)

/-- **Almost-sure subsequential CSSCA KKT stationarity**: under adapted unbiased finite-variance
stochastic value and gradient oracles and two-timescale step sizes (`∑ γ r = ∞`, `∑ τ r = ∞`,
`∑ τ r ^ 2 < ∞`, `∑ γ r ^ 2 / τ r < ∞`), almost surely `∑ γ r * ‖xHat r ω - x r ω‖ ^ 2 < ∞`,
`∑ γ r * max (-f₁ (x r ω)) 0 < ∞`, and when `C` is compact every trajectory has a convergent
subsequence to a KKT stationary point `xStar` satisfying `Optimization.IsKKTStationaryOn C f₀ f₁
xStar`. -/
public theorem cssca_ae_subseq_stationarity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ q₀₀ q₁₀ σ_v₀ σ_g₀ σ_v₁ σ_g₁ : ℝ} {p₀₀ p₁₀ : E}
    (hε : ε < 0) (hδ : 0 < δ)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {τ γ : ℕ → ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    {x xHat : ℕ → Ω → E} {v₀ v₁ : ℕ → Ω → ℝ} {g₀ g₁ : ℕ → Ω → E}
    (hx_mem : ∀ r ω, x r ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ r] (xHat r))
    (hv₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₀ r))
    (hg₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₀ r))
    (hv₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₁ r))
    (hg₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₁ r))
    (hv₀_memLp : ∀ r, MemLp (v₀ r) 2 μ) (hg₀_memLp : ∀ r, MemLp (g₀ r) 2 μ)
    (hv₁_memLp : ∀ r, MemLp (v₁ r) 2 μ) (hg₁_memLp : ∀ r, MemLp (g₁ r) 2 μ)
    (hv₀_unbiased : ∀ r, μ[v₀ r | ℱ r] =ᵐ[μ] fun ω ↦ f₀ (x r ω))
    (hg₀_unbiased : ∀ r, μ[g₀ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₀ (x r ω))
    (hv₁_unbiased : ∀ r, μ[v₁ r | ℱ r] =ᵐ[μ] fun ω ↦ f₁ (x r ω))
    (hg₁_unbiased : ∀ r, μ[g₁ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₁ (x r ω))
    (hv₀_var : ∀ r, μ[fun ω ↦ |v₀ r ω - f₀ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₀ ^ 2)
    (hg₀_var : ∀ r, μ[fun ω ↦ ‖g₀ r ω - gradient f₀ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₀ ^ 2)
    (hv₁_var : ∀ r, μ[fun ω ↦ |v₁ r ω - f₁ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₁ ^ 2)
    (hg₁_var : ∀ r, μ[fun ω ↦ ‖g₁ r ω - gradient f₁ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₁ ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω + γ r • xHat r ω)
    (hxHat_feas : ∀ r ω,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ C,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r y →
      quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r y ≤
        quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r (xHat r ω))
    (hSlater : ∃ x_s ∈ C, ∀ r ω,
      δ ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r x_s) :
    ∀ᵐ ω ∂μ,
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) ∧
      Summable (fun r ↦ γ r * max (-f₁ (x r ω)) 0) ∧
      (IsCompact C → ∃ xStar ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ x (φ k) ω) atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦ xHat (φ k) ω) atTop (𝓝 xStar) ∧
        IsKKTStationaryOn C f₀ f₁ xStar) := by
  obtain ⟨_, hx_succ_meas⟩ := stronglyMeasurable_cssca_iterates hx0_meas hxHat_meas hx_upd
  have hstep_sum := summable_cssca_step_sq_div_tau (μ := μ) hC_bdd hτ_pos hγ_pos hγτ_sum
    hx_mem hxHat_mem hx_upd
  have htrack₀ := tendsto_ae_quadSurrogate_trackingOn (p₀ := p₀₀) (q₀ := q₀₀)
    (σ_v := σ_v₀) (σ_g := σ_g₀) hC_conv hε
    hf₀_diff hf₀_lip hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas hx_succ_meas hv₀_meas hg₀_meas
    hv₀_memLp hg₀_memLp hv₀_unbiased hg₀_unbiased hv₀_var hg₀_var hstep_sum
  have htrack₁ := tendsto_ae_quadSurrogate_trackingOn (p₀ := p₁₀) (q₀ := q₁₀)
    (σ_v := σ_v₁) (σ_g := σ_g₁) hC_conv hε
    hf₁_diff hf₁_lip hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas hx_succ_meas hv₁_meas hg₁_meas
    hv₁_memLp hg₁_memLp hv₁_unbiased hg₁_unbiased hv₁_var hg₁_var hstep_sum
  obtain ⟨x_s, hx_s_mem, hx_s_slater⟩ := hSlater
  have hC_ne : C.Nonempty := ⟨x_s, hx_s_mem⟩
  filter_upwards [htrack₀, htrack₁] with ω ht₀ ht₁
  have hrange_bdd : Bornology.IsBounded (Set.range (x · ω)) :=
    hC_bdd.subset (by rintro _ ⟨r, rfl⟩; exact hx_mem r ω)
  have hsur₀ := ht₀.2.2 hrange_bdd C hC_ne hC_bdd
  have hsur₁ := ht₁.2.2 hrange_bdd C hC_ne hC_bdd
  simp only [quadSurrogateEval_eq_qQuad] at hxHat_feas hxHat_max hx_s_slater ht₀ ht₁ hsur₀ hsur₁
  exact cssca_pathwise_subseq_stationarity
    (p₀ := fun r ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r)
    (p₁ := fun r ↦ quadSurrogateCoeff ε τ p₁₀ (x · ω) (g₁ · ω) r)
    (q₀ := fun r ↦ quadSurrogateConst ε τ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r)
    (q₁ := fun r ↦ quadSurrogateConst ε τ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r)
    hC_conv hC_bdd hε hδ
    hf₀_diff hf₁_diff hf₀_lip hf₁_lip (fun r ↦ hx_mem r ω) (fun r ↦ hxHat_mem r ω)
    hτ_pos hτ_le hγ_pos hγ_le hγ_ns hγτ_sum (fun r ↦ hx_upd r ω)
    (fun r ↦ hxHat_feas r ω) (fun r ↦ hxHat_max r ω) ⟨x_s, hx_s_mem, fun r ↦ hx_s_slater r ω⟩
    ht₀.1.1 ht₀.1.2 ht₁.1.1 ht₁.1.2 ht₁.2.1.1 hsur₀ hsur₁

/-- **Almost-sure full-sequence CSSCA step vanishing and cluster-point stationarity**:
under the assumptions of `Optimization.cssca_ae_subseq_stationarity`, if `γ r → 0` and there exists
a Lipschitz map `xStarMap : E → E` on `C` such that `xHat r ω - xStarMap (x r ω) → 0` almost
surely, then almost surely `‖xHat r ω - x r ω‖ → 0` and every cluster point of `x · ω` satisfies
`Optimization.IsKKTStationaryOn C f₀ f₁ xStar`. -/
public theorem cssca_ae_stationarity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ L_s q₀₀ q₁₀ σ_v₀ σ_g₀ σ_v₁ σ_g₁ : ℝ} {p₀₀ p₁₀ : E}
    (hε : ε < 0) (hδ : 0 < δ) (hL_s : 0 ≤ L_s)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {τ γ : ℕ → ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    {x xHat : ℕ → Ω → E} {v₀ v₁ : ℕ → Ω → ℝ} {g₀ g₁ : ℕ → Ω → E}
    (xStarMap : E → E)
    (hx_mem : ∀ r ω, x r ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ r] (xHat r))
    (hv₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₀ r))
    (hg₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₀ r))
    (hv₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₁ r))
    (hg₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₁ r))
    (hv₀_memLp : ∀ r, MemLp (v₀ r) 2 μ) (hg₀_memLp : ∀ r, MemLp (g₀ r) 2 μ)
    (hv₁_memLp : ∀ r, MemLp (v₁ r) 2 μ) (hg₁_memLp : ∀ r, MemLp (g₁ r) 2 μ)
    (hv₀_unbiased : ∀ r, μ[v₀ r | ℱ r] =ᵐ[μ] fun ω ↦ f₀ (x r ω))
    (hg₀_unbiased : ∀ r, μ[g₀ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₀ (x r ω))
    (hv₁_unbiased : ∀ r, μ[v₁ r | ℱ r] =ᵐ[μ] fun ω ↦ f₁ (x r ω))
    (hg₁_unbiased : ∀ r, μ[g₁ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₁ (x r ω))
    (hv₀_var : ∀ r, μ[fun ω ↦ |v₀ r ω - f₀ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₀ ^ 2)
    (hg₀_var : ∀ r, μ[fun ω ↦ ‖g₀ r ω - gradient f₀ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₀ ^ 2)
    (hv₁_var : ∀ r, μ[fun ω ↦ |v₁ r ω - f₁ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₁ ^ 2)
    (hg₁_var : ∀ r, μ[fun ω ↦ ‖g₁ r ω - gradient f₁ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₁ ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω + γ r • xHat r ω)
    (hxHat_feas : ∀ r ω,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ C,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r y →
      quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r y ≤
        quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r (xHat r ω))
    (hSlater : ∃ x_s ∈ C, ∀ r ω,
      δ ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r x_s)
    (hMap_lip : ∀ y ∈ C, ∀ z ∈ C, ‖xStarMap y - xStarMap z‖ ≤ L_s * ‖y - z‖)
    (hMap_track : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ xHat r ω - xStarMap (x r ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∀ xStar : E, MapClusterPt xStar atTop (x · ω) → IsKKTStationaryOn C f₀ f₁ xStar) := by
  obtain ⟨_, hx_succ_meas⟩ := stronglyMeasurable_cssca_iterates hx0_meas hxHat_meas hx_upd
  have hstep_sum := summable_cssca_step_sq_div_tau (μ := μ) hC_bdd hτ_pos hγ_pos hγτ_sum
    hx_mem hxHat_mem hx_upd
  have htrack₀ := tendsto_ae_quadSurrogate_trackingOn (p₀ := p₀₀) (q₀ := q₀₀)
    (σ_v := σ_v₀) (σ_g := σ_g₀) hC_conv hε
    hf₀_diff hf₀_lip hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas hx_succ_meas hv₀_meas hg₀_meas
    hv₀_memLp hg₀_memLp hv₀_unbiased hg₀_unbiased hv₀_var hg₀_var hstep_sum
  have htrack₁ := tendsto_ae_quadSurrogate_trackingOn (p₀ := p₁₀) (q₀ := q₁₀)
    (σ_v := σ_v₁) (σ_g := σ_g₁) hC_conv hε
    hf₁_diff hf₁_lip hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas hx_succ_meas hv₁_meas hg₁_meas
    hv₁_memLp hg₁_memLp hv₁_unbiased hg₁_unbiased hv₁_var hg₁_var hstep_sum
  obtain ⟨x_s, hx_s_mem, hx_s_slater⟩ := hSlater
  have hC_ne : C.Nonempty := ⟨x_s, hx_s_mem⟩
  filter_upwards [htrack₀, htrack₁, hMap_track] with ω ht₀ ht₁ hmap
  have hrange_bdd : Bornology.IsBounded (Set.range (x · ω)) :=
    hC_bdd.subset (by rintro _ ⟨r, rfl⟩; exact hx_mem r ω)
  have hsur₀ := ht₀.2.2 hrange_bdd C hC_ne hC_bdd
  have hsur₁ := ht₁.2.2 hrange_bdd C hC_ne hC_bdd
  simp only [quadSurrogateEval_eq_qQuad] at hxHat_feas hxHat_max hx_s_slater ht₀ ht₁ hsur₀ hsur₁
  obtain ⟨h1, h2, _⟩ := cssca_pathwise_tendsto_of_lipschitz_oracle
    (p₀ := fun r ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r)
    (p₁ := fun r ↦ quadSurrogateCoeff ε τ p₁₀ (x · ω) (g₁ · ω) r)
    (q₀ := fun r ↦ quadSurrogateConst ε τ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r)
    (q₁ := fun r ↦ quadSurrogateConst ε τ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r)
    hC_conv hC_closed hC_bdd
    hε hδ hL_s hf₀_diff hf₁_diff hf₀_lip hf₁_lip xStarMap
    (fun r ↦ hx_mem r ω) (fun r ↦ hxHat_mem r ω)
    hτ_pos hτ_le hγ_pos hγ_le hγ_ns hγ_zero hγτ_sum (fun r ↦ hx_upd r ω)
    (fun r ↦ hxHat_feas r ω) (fun r ↦ hxHat_max r ω) ⟨x_s, hx_s_mem, fun r ↦ hx_s_slater r ω⟩
    ht₀.1.1 ht₀.1.2 ht₁.1.1 ht₁.1.2 ht₁.2.1.1 hsur₀ hsur₁ hMap_lip hmap
  exact ⟨h1, h2⟩

/-- **Almost-sure CSSCA convergence to a unique KKT stationary point**:
under the assumptions of `Optimization.cssca_ae_stationarity`, if `C` is compact and `xStar` is the
unique KKT stationary point of `(C, f₀, f₁)`, then `x r ω → xStar` almost surely. -/
public theorem cssca_ae_tendsto_of_unique_stationary
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    {f₀ f₁ : E → ℝ} {L₀ L₁ ε δ L_s q₀₀ q₁₀ σ_v₀ σ_g₀ σ_v₁ σ_g₁ : ℝ} {p₀₀ p₁₀ : E}
    (hε : ε < 0) (hδ : 0 < δ) (hL_s : 0 ≤ L_s)
    (hf₀_diff : ∀ z ∈ C, DifferentiableAt ℝ f₀ z)
    (hf₁_diff : ∀ z ∈ C, DifferentiableAt ℝ f₁ z)
    (hf₀_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    (hf₁_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f₁ y - gradient f₁ z‖ ≤ L₁ * ‖y - z‖)
    {τ γ : ℕ → ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    {x xHat : ℕ → Ω → E} {v₀ v₁ : ℕ → Ω → ℝ} {g₀ g₁ : ℕ → Ω → E} (xStarMap : E → E)
    (hx_mem : ∀ r ω, x r ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ r] (xHat r))
    (hv₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₀ r))
    (hg₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₀ r))
    (hv₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₁ r))
    (hg₁_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₁ r))
    (hv₀_memLp : ∀ r, MemLp (v₀ r) 2 μ) (hg₀_memLp : ∀ r, MemLp (g₀ r) 2 μ)
    (hv₁_memLp : ∀ r, MemLp (v₁ r) 2 μ) (hg₁_memLp : ∀ r, MemLp (g₁ r) 2 μ)
    (hv₀_unbiased : ∀ r, μ[v₀ r | ℱ r] =ᵐ[μ] fun ω ↦ f₀ (x r ω))
    (hg₀_unbiased : ∀ r, μ[g₀ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₀ (x r ω))
    (hv₁_unbiased : ∀ r, μ[v₁ r | ℱ r] =ᵐ[μ] fun ω ↦ f₁ (x r ω))
    (hg₁_unbiased : ∀ r, μ[g₁ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₁ (x r ω))
    (hv₀_var : ∀ r, μ[fun ω ↦ |v₀ r ω - f₀ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₀ ^ 2)
    (hg₀_var : ∀ r, μ[fun ω ↦ ‖g₀ r ω - gradient f₀ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₀ ^ 2)
    (hv₁_var : ∀ r, μ[fun ω ↦ |v₁ r ω - f₁ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₁ ^ 2)
    (hg₁_var : ∀ r, μ[fun ω ↦ ‖g₁ r ω - gradient f₁ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₁ ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω + γ r • xHat r ω)
    (hxHat_feas : ∀ r ω,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ C,
      0 ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r y →
      quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r y ≤
        quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r (xHat r ω))
    (hSlater : ∃ x_s ∈ C, ∀ r ω,
      δ ≤ quadSurrogateEval ε τ p₁₀ q₁₀ (x · ω) (v₁ · ω) (g₁ · ω) r x_s)
    (hMap_lip : ∀ y ∈ C, ∀ z ∈ C, ‖xStarMap y - xStarMap z‖ ≤ L_s * ‖y - z‖)
    (hMap_track : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ xHat r ω - xStarMap (x r ω)) atTop (𝓝 0))
    {xStar : E}
    (huniq : ∀ y : E, IsKKTStationaryOn C f₀ f₁ y → y = xStar) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ x r ω) atTop (𝓝 xStar) := by
  have hae := cssca_ae_stationarity hC_conv hC_comp.isClosed hC_comp.isBounded hε hδ hL_s
    hf₀_diff hf₁_diff hf₀_lip hf₁_lip hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero
    hγτ_sum xStarMap hx_mem hxHat_mem hx0_meas hxHat_meas hv₀_meas hg₀_meas hv₁_meas hg₁_meas
    hv₀_memLp hg₀_memLp hv₁_memLp hg₁_memLp hv₀_unbiased hg₀_unbiased hv₁_unbiased hg₁_unbiased
    hv₀_var hg₀_var hv₁_var hg₁_var hx_upd hxHat_feas hxHat_max hSlater hMap_lip hMap_track
  filter_upwards [hae] with ω ⟨_, hcluster⟩
  exact tendsto_of_isCompact_of_unique_mapClusterPt hC_comp (fun r ↦ hx_mem r ω)
    fun y hy ↦ huniq y (hcluster y hy)

/-- **Closed-ball radial-projection CSSCA almost-sure stationarity**:
when `C = Metric.closedBall c_C R_C` (`0 < R_C`) and each subproblem maximizer is computed via the
exact closed-form radial projection
`xHat r ω = qQuadBallMax ε (quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r) c_C R_C`,
the Lipschitz reference map `xStarMap z = qQuadBallMax ε (gradient f₀ z - (2 * ε) • z) c_C R_C`
automatically tracks `xHat r ω`, yielding almost-sure full-sequence step vanishing
`‖xHat r ω - x r ω‖ → 0` and variational stationarity
`∀ y ∈ Metric.closedBall c_C R_C, ⟪gradient f₀ xStar, y - xStar⟫_ℝ ≤ 0` at every cluster point. -/
public theorem cssca_qQuadBallMax_ae_stationarity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c_C : E) {R_C : ℝ} (hR_C : 0 < R_C)
    {f₀ : E → ℝ} {L₀ ε q₀₀ σ_v₀ σ_g₀ : ℝ} {p₀₀ : E}
    (hε : ε < 0)
    (hf₀_diff : ∀ z ∈ Metric.closedBall c_C R_C, DifferentiableAt ℝ f₀ z)
    (hf₀_lip : ∀ y ∈ Metric.closedBall c_C R_C, ∀ z ∈ Metric.closedBall c_C R_C,
      ‖gradient f₀ y - gradient f₀ z‖ ≤ L₀ * ‖y - z‖)
    {τ γ : ℕ → ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1)
    (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r))
    {x : ℕ → Ω → E} {v₀ : ℕ → Ω → ℝ} {g₀ : ℕ → Ω → E}
    (hx_mem : ∀ r ω, x r ω ∈ Metric.closedBall c_C R_C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hv₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (v₀ r))
    (hg₀_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g₀ r))
    (hv₀_memLp : ∀ r, MemLp (v₀ r) 2 μ) (hg₀_memLp : ∀ r, MemLp (g₀ r) 2 μ)
    (hv₀_unbiased : ∀ r, μ[v₀ r | ℱ r] =ᵐ[μ] fun ω ↦ f₀ (x r ω))
    (hg₀_unbiased : ∀ r, μ[g₀ r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f₀ (x r ω))
    (hv₀_var : ∀ r, μ[fun ω ↦ |v₀ r ω - f₀ (x r ω)| ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_v₀ ^ 2)
    (hg₀_var : ∀ r, μ[fun ω ↦ ‖g₀ r ω - gradient f₀ (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g₀ ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω +
      γ r • qQuadBallMax ε (quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r) c_C R_C) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun r ↦
        ‖qQuadBallMax ε (quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r) c_C R_C - x r ω‖)
        atTop (𝓝 0) ∧
      (∀ xStar : E, MapClusterPt xStar atTop (x · ω) →
        xStar ∈ Metric.closedBall c_C R_C ∧
          ∀ y ∈ Metric.closedBall c_C R_C, ⟪gradient f₀ xStar, y - xStar⟫_ℝ ≤ 0) := by
  let C : Set E := Metric.closedBall c_C R_C
  let xHat : ℕ → Ω → E := fun r ω ↦
    qQuadBallMax ε (quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r) c_C R_C
  have hxHat_mem : ∀ r ω, xHat r ω ∈ C := fun r ω ↦
    qQuadBallMax_mem_closedBall ε _ c_C hR_C.le
  have hproj_lip : LipschitzWith (Real.toNNReal (1 / (2 * (-ε))))
      (fun p : E ↦ qQuadBallMax ε p c_C R_C) := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    have h1 := norm_qQuadBallMax_sub_le hε hR_C le_rfl le_rfl p₁ p₂ c_C c_C
    simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero, abs_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg _))
  have hproj_cont : Continuous (fun p : E ↦ qQuadBallMax ε p c_C R_C) := hproj_lip.continuous
  have hx_meas : ∀ r, StronglyMeasurable[ℱ r] (x r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      cases r with
      | zero => exact hx0_meas
      | succ r =>
        have h1 : StronglyMeasurable[ℱ (r + 1)] (x r) :=
          (ih r (Nat.lt_succ_self r)).mono (ℱ.mono r.le_succ)
        have hcoeff : ∀ m ≤ r, StronglyMeasurable[ℱ m]
            (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) m) := by
          intro m hm
          induction m with
          | zero => simp [stronglyMeasurable_const]
          | succ k ihk =>
            have hk1 : StronglyMeasurable[ℱ (k + 1)]
                (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) k) :=
              (ihk (Nat.le_of_succ_le hm)).mono (ℱ.mono k.le_succ)
            have hxk : StronglyMeasurable[ℱ (k + 1)] (x k) :=
              (ih k (Nat.lt_succ_of_le (Nat.le_of_succ_le hm))).mono (ℱ.mono k.le_succ)
            have heq : (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) (k + 1)) =
                fun ω ↦ (1 - τ k) • quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) k +
                  τ k • (g₀ k ω - (2 * ε) • x k ω) := by
              ext ω; exact quadSurrogateCoeff_succ ε τ p₀₀ (x · ω) (g₀ · ω) k
            rw [heq]
            exact (hk1.const_smul (1 - τ k)).add
              (((hg₀_meas k).sub (hxk.const_smul (2 * ε))).const_smul (τ k))
        have h2 : StronglyMeasurable[ℱ (r + 1)] (xHat r) :=
          (hproj_cont.comp_stronglyMeasurable (hcoeff r le_rfl)).mono (ℱ.mono r.le_succ)
        have heq : x (r + 1) = fun ω ↦ (1 - γ r) • x r ω + γ r • xHat r ω := funext (hx_upd r)
        rw [heq]; exact (h1.const_smul (1 - γ r)).add (h2.const_smul (γ r))
  have hxHat_meas : ∀ r, StronglyMeasurable[ℱ r] (xHat r) := by
    intro r
    have hcoeff_r : StronglyMeasurable[ℱ r]
        (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r) := by
      induction r with
      | zero => simp [stronglyMeasurable_const]
      | succ k ihk =>
        have hk1 : StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) k) := ihk.mono (ℱ.mono k.le_succ)
        have hxk : StronglyMeasurable[ℱ (k + 1)] (x k) := (hx_meas k).mono (ℱ.mono k.le_succ)
        have heq : (fun ω ↦ quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) (k + 1)) =
            fun ω ↦ (1 - τ k) • quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) k +
              τ k • (g₀ k ω - (2 * ε) • x k ω) := by
          ext ω; exact quadSurrogateCoeff_succ ε τ p₀₀ (x · ω) (g₀ · ω) k
        rw [heq]
        exact (hk1.const_smul (1 - τ k)).add
          (((hg₀_meas k).sub (hxk.const_smul (2 * ε))).const_smul (τ k))
    exact hproj_cont.comp_stronglyMeasurable hcoeff_r
  let xStarMap : E → E := fun z ↦ qQuadBallMax ε (gradient f₀ z - (2 * ε) • z) c_C R_C
  let L_s : ℝ := (1 / (2 * (-ε))) * (max L₀ 0 + 2 * (-ε))
  have hε_neg : 0 < -ε := by linarith
  have hL_s : 0 ≤ L_s := by positivity
  have hMap_lip : ∀ y ∈ C, ∀ z ∈ C, ‖xStarMap y - xStarMap z‖ ≤ L_s * ‖y - z‖ := by
    intro y hy z hz
    have h1 := norm_qQuadBallMax_sub_le hε hR_C le_rfl le_rfl
      (gradient f₀ y - (2 * ε) • y) (gradient f₀ z - (2 * ε) • z) c_C c_C
    simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero, abs_zero] at h1
    have hdiff : (gradient f₀ y - (2 * ε) • y) - (gradient f₀ z - (2 * ε) • z) =
        (gradient f₀ y - gradient f₀ z) - (2 * ε) • (y - z) := by rw [smul_sub]; abel
    have htri := norm_sub_le (gradient f₀ y - gradient f₀ z) ((2 * ε) • (y - z))
    rw [norm_smul, Real.norm_of_nonpos (by linarith)] at htri
    have hglip := (hf₀_lip y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (norm_nonneg _))
    have hbound : ‖(gradient f₀ y - (2 * ε) • y) - (gradient f₀ z - (2 * ε) • z)‖ ≤
        (max L₀ 0 + 2 * (-ε)) * ‖y - z‖ := by
      rw [hdiff]; nlinarith
    have hpos : 0 ≤ 1 / (2 * (-ε)) := by positivity
    calc ‖xStarMap y - xStarMap z‖
        ≤ (1 / (2 * (-ε))) * ‖(gradient f₀ y - (2 * ε) • y) - (gradient f₀ z - (2 * ε) • z)‖ := h1
      _ ≤ (1 / (2 * (-ε))) * ((max L₀ 0 + 2 * (-ε)) * ‖y - z‖) :=
          mul_le_mul_of_nonneg_left hbound hpos
      _ = L_s * ‖y - z‖ := by dsimp only [L_s]; ring
  have hx_succ_meas : ∀ r, StronglyMeasurable[ℱ r] (x (r + 1)) :=
    (stronglyMeasurable_cssca_iterates hx0_meas hxHat_meas hx_upd).2
  have hstep_sum := summable_cssca_step_sq_div_tau (μ := μ)
    (Metric.isBounded_closedBall (x := c_C) (r := R_C)) hτ_pos hγ_pos hγτ_sum
    hx_mem hxHat_mem hx_upd
  have htrack₀ := tendsto_ae_quadSurrogate_trackingOn (p₀ := p₀₀) (q₀ := q₀₀)
    (σ_v := σ_v₀) (σ_g := σ_g₀)
    (convex_closedBall c_C R_C) hε hf₀_diff hf₀_lip hτ_pos hτ_le hτ_ns hτ_sq hx_mem hx0_meas
    hx_succ_meas hv₀_meas hg₀_meas hv₀_memLp hg₀_memLp hv₀_unbiased hg₀_unbiased hv₀_var hg₀_var
    hstep_sum
  have hMap_track : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ xHat r ω - xStarMap (x r ω)) atTop (𝓝 0) := by
    filter_upwards [htrack₀] with ω ht₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp ht₀.1.2).const_mul (1 / (2 * (-ε)))))
    have h1 := norm_qQuadBallMax_sub_le hε hR_C le_rfl le_rfl
      (quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r)
      (gradient f₀ (x r ω) - (2 * ε) • x r ω) c_C c_C
    simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero, abs_zero] at h1
    have hgrad_eq : quadSurrogateCoeff ε τ p₀₀ (x · ω) (g₀ · ω) r -
        (gradient f₀ (x r ω) - (2 * ε) • x r ω) =
        gradient (quadSurrogateEval ε τ p₀₀ q₀₀ (x · ω) (v₀ · ω) (g₀ · ω) r) (x r ω) -
          gradient f₀ (x r ω) := by
      rw [gradient_quadSurrogateEval]; abel
    simpa [hgrad_eq] using h1
  let R_b : ℝ := ‖c_C‖ + R_C
  have hR_b_nonneg : 0 ≤ R_b := add_nonneg (norm_nonneg c_C) hR_C.le
  have hy_norm_le : ∀ y ∈ C, ‖y‖ ≤ R_b := by
    intro y hy
    have hd : ‖y - c_C‖ ≤ R_C := by rw [← dist_eq_norm]; exact hy
    have htri := norm_add_le (y - c_C) c_C
    rw [sub_add_cancel] at htri
    dsimp only [R_b]; linarith
  obtain ⟨c₁, hc1_pos, hc1_def⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ = 1 + (-ε) * (2 * R_b) ^ 2 :=
    ⟨1 + (-ε) * (2 * R_b) ^ 2, by positivity, rfl⟩
  have h1_lb : ∀ r ω, ∀ y ∈ C,
      1 ≤ quadSurrogateEval ε τ (0 : E) c₁ (x · ω) (fun _ ↦ c₁) (fun _ ↦ 0) r y := by
    intro r ω y hy
    induction r with
    | zero =>
      rw [quadSurrogateEval_zero, inner_zero_left, add_zero]
      have hy1 : ‖y‖ ≤ 2 * R_b := by linarith [hy_norm_le y hy]
      have hsq : ‖y‖ ^ 2 ≤ (2 * R_b) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy1 2
      have hmul : (-ε) * ‖y‖ ^ 2 ≤ (-ε) * (2 * R_b) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hε_neg.le
      linarith
    | succ r ih =>
      rw [quadSurrogateEval_succ]
      have hdiff : ‖y - x r ω‖ ≤ 2 * R_b := by
        have := norm_sub_le y (x r ω)
        linarith [hy_norm_le y hy, hy_norm_le (x r ω) (hx_mem r ω)]
      have hsq : ‖y - x r ω‖ ^ 2 ≤ (2 * R_b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      have hmul : (-ε) * ‖y - x r ω‖ ^ 2 ≤ (-ε) * (2 * R_b) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hε_neg.le
      have hstep_ge : 1 ≤ c₁ + ⟪(0 : E), y - x r ω⟫_ℝ + ε * ‖y - x r ω‖ ^ 2 := by
        rw [inner_zero_left, add_zero]; linarith
      have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hτ_le r))
      have h2 := mul_le_mul_of_nonneg_left hstep_ge (hτ_pos r).le
      linarith
  have hae := cssca_ae_stationarity (C := C) (xHat := xHat)
    (f₁ := fun _ ↦ c₁) (L₁ := 0) (p₁₀ := 0) (q₁₀ := c₁)
    (σ_v₁ := 0) (σ_g₁ := 0) (convex_closedBall c_C R_C) Metric.isClosed_closedBall
    Metric.isBounded_closedBall hε zero_lt_one hL_s hf₀_diff (fun z _ ↦ differentiableAt_const c₁)
    hf₀_lip (fun y _ z _ ↦ by simp) hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero
    hγτ_sum xStarMap hx_mem hxHat_mem hx0_meas hxHat_meas hv₀_meas hg₀_meas
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    hv₀_memLp hg₀_memLp (fun _ ↦ memLp_const c₁) (fun _ ↦ memLp_const 0)
    hv₀_unbiased hg₀_unbiased
    (fun r ↦ by rw [condExp_const (ℱ.le r) c₁])
    (fun r ↦ by
      have hg0 : (fun ω ↦ gradient (fun _ : E ↦ c₁) (x r ω)) = fun _ ↦ 0 := by ext _; simp
      rw [hg0, condExp_const (ℱ.le r) (0 : E)])
    hv₀_var hg₀_var
    (fun r ↦ by
      have h0 : (fun _ : Ω ↦ |c₁ - c₁| ^ 2) = fun _ : Ω ↦ 0 := by
        ext _; rw [sub_self, abs_zero, sq, mul_zero]
      rw [h0, condExp_const (ℱ.le r) (0 : ℝ)]; exact Eventually.of_forall fun _ ↦ by positivity)
    (fun r ↦ by
      have h0 : (fun ω ↦ ‖(0 : E) - gradient (fun _ : E ↦ c₁) (x r ω)‖ ^ 2) = fun _ ↦ 0 := by
        ext _; simp
      rw [h0, condExp_const (ℱ.le r) (0 : ℝ)]; exact Eventually.of_forall fun _ ↦ by positivity)
    hx_upd (fun r ω ↦ zero_le_one.trans (h1_lb r ω (xHat r ω) (hxHat_mem r ω)))
    (fun r ω y hy _ ↦ isMaxOn_qQuadBallMax_quadSurrogateEval_closedBall hε τ p₀₀ q₀₀
      (x · ω) (v₀ · ω) (g₀ · ω) r c_C hR_C.le hy)
    ⟨c_C, Metric.mem_closedBall_self hR_C.le, fun r ω ↦ h1_lb r ω c_C
      (Metric.mem_closedBall_self hR_C.le)⟩
    hMap_lip hMap_track
  filter_upwards [hae] with ω ⟨hstep, hcl⟩
  refine ⟨hstep, fun xStar hcl_x ↦ ?_⟩
  obtain ⟨hxStar_mem, _, lam, _, hcomp, hvi⟩ := hcl xStar hcl_x
  have hlam0 : lam = 0 := (mul_eq_zero.mp hcomp).resolve_right hc1_pos.ne'
  refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
  have h1 := hvi y hy
  simp only [hlam0, zero_smul, add_zero] at h1
  exact h1

end AlmostSureCSSCA

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section StationarityWitnesses

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` unique KKT stationary point witness**:
on `C = Metric.closedBall 0 1` with `f₀(y) = -‖y‖² + y₀` and `f₁(y) = 1`, `xStar = (1/2, 0)` is
the unique KKT stationary point (`Optimization.IsKKTStationaryOn C f₀ f₁ xStar`). -/
private theorem isKKTStationaryOn_finTwo_unique_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := qQuad (-1) (WithLp.toLp 2 ![1, 0]) 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    IsKKTStationaryOn C f₀ f₁ xStar ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), IsKKTStationaryOn C f₀ f₁ y → y = xStar) := by
  intro C f₀ f₁ xStar
  have hε : (-1 : ℝ) < 0 := by norm_num
  have hxStar_ball : xStar = qQuadBallMax (-1) (WithLp.toLp 2 ![1, 0]) 0 1 := by
    rw [qQuadBallMax_def]
    have hcenter : -(1 / (2 * (-1 : ℝ))) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![1 / 2, 0] := by
      ext i; fin_cases i <;> simp
    have hnorm : ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ = 1 / 2 := by
      have hsq :
          ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0)]
    dsimp only
    rw [hcenter, hnorm]
    split_ifs with h
    · rfl
    · norm_num at h
  have hxStar_mem : xStar ∈ C := by
    rw [hxStar_ball]; exact qQuadBallMax_mem_closedBall (-1) _ 0 zero_le_one
  have hgrad₀_star : gradient f₀ xStar = 0 := by
    rw [gradient_qQuad]
    ext i; fin_cases i <;> simp [xStar]
  refine ⟨⟨hxStar_mem, zero_le_one, 0, le_rfl, zero_mul 1, fun y _ ↦ by simp [hgrad₀_star]⟩, ?_⟩
  rintro y ⟨hy_mem, _, lam, _, hcomp, hvi⟩
  dsimp only [f₁] at hcomp
  rw [mul_one] at hcomp
  have hvi' : ∀ z ∈ C, ⟪gradient f₀ y, z - y⟫_ℝ ≤ 0 := by
    intro z hz
    have h1 := hvi z hz
    simp only [hcomp, zero_smul, add_zero] at h1
    exact h1
  have hmax : IsMaxOn f₀ C y :=
    isMaxOn_of_concaveOn_of_inner_gradient_nonpos
      (concaveOn_qQuad_on' (convex_closedBall 0 1) hε _ 0)
      hy_mem (differentiable_qQuad (-1) _ 0 y) hvi'
  rw [hxStar_ball]
  exact eq_qQuadBallMax_of_isMaxOn_closedBall hε _ 0 0 zero_le_one hy_mem hmax

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` deterministic MM-SCA convergence witness**:
applying `Optimization.deterministic_mm_sca_monotone_and_tendsto` to `f₀(y) = -‖y‖² + y₀` and
`f₁(y) = 1` on `Metric.closedBall 0 1` from `x 0 = 0` yields monotone ascent and convergence to
the unique KKT stationary point `xStar = (1/2, 0)`. -/
private theorem deterministic_mm_sca_finTwo_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := qQuad (-1) (WithLp.toLp 2 ![1, 0]) 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec 0 (fun _ _ ↦ xStar)
    Monotone (fun r ↦ f₀ (x r)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsKKTStationaryOn C f₀ f₁ xStar := by
  intro C f₀ f₁ xStar x
  obtain ⟨hkkt_star, _⟩ := isKKTStationaryOn_finTwo_unique_witness
  have hε : (-1 : ℝ) < 0 := by norm_num
  let p₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ -((2 * (-1 : ℝ)) • x r)
  let q₁ : ℕ → ℝ := fun r ↦ 1 + (-1 : ℝ) * ‖x r‖ ^ 2
  have h1_expand : ∀ r y, qQuad (-1) (p₁ r) (q₁ r) y = 1 - ‖y - x r‖ ^ 2 := by
    intro r y
    have hid := qQuad_eq_add_inner_add_sq (-1) (p₁ r) (q₁ r) y (x r)
    have hval : qQuad (-1) (p₁ r) (q₁ r) (x r) = 1 := by
      simp only [qQuad_apply, p₁, q₁, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      ring
    have hgrad : gradient (qQuad (-1) (p₁ r) (q₁ r)) (x r) = 0 := by
      rw [gradient_qQuad]
      dsimp only [p₁]
      abel
    rw [hid, hval, hgrad, inner_zero_left, add_zero]
    ring
  have hx_dist : ∀ r, ‖xStar - x r‖ ≤ 1 / 2 := by
    intro r
    have hnorm_s : ‖xStar‖ = 1 / 2 := by
      have hsq : ‖xStar‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [xStar]
      nlinarith [norm_nonneg xStar]
    cases r with
    | zero => simp [x, hnorm_s]
    | succ r => simp [x]
  have hx_succ_eq : ∀ r, x (r + 1) = xStar := fun _ ↦ rfl
  have hxStar_ball : xStar = qQuadBallMax (-1) (WithLp.toLp 2 ![1, 0]) 0 1 := by
    rw [qQuadBallMax_def]
    have hcenter : -(1 / (2 * (-1 : ℝ))) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![1 / 2, 0] := by
      ext i; fin_cases i <;> simp
    have hnorm : ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ = 1 / 2 := by
      have hsq :
          ‖(WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) - 0)]
    dsimp only
    rw [hcenter, hnorm]
    split_ifs with h
    · rfl
    · norm_num at h
  have hgrad1 : ∀ y : EuclideanSpace ℝ (Fin 2), gradient f₁ y = 0 := fun y ↦ by
    have : f₁ = fun _ ↦ (1 : ℝ) := rfl
    rw [this]; simp
  obtain ⟨_, _, ⟨hmono, _⟩, _, _⟩ := deterministic_mm_sca_monotone_and_tendsto
    (E := EuclideanSpace ℝ (Fin 2)) (f₁ := f₁) (L₀ := 2 * (-(-1))) (L₁ := 0) (δ := 3 / 4)
    (convex_closedBall 0 1) Metric.isClosed_closedBall Metric.isBounded_closedBall hε (by norm_num)
    (fun z _ ↦ differentiable_qQuad (-1) _ 0 z) (fun z _ ↦ differentiableAt_const 1)
    (fun y _ z _ ↦ norm_gradient_qQuad_sub_le hε _ 0 y z)
    (fun y _ z _ ↦ by
      rw [hgrad1 y, hgrad1 z, sub_self, norm_zero, zero_mul])
    (x := x)
    (p₀ := fun _ ↦ WithLp.toLp 2 ![1, 0]) (p₁ := p₁) (q₀ := fun _ ↦ 0) (q₁ := q₁)
    (Metric.mem_closedBall_self zero_le_one) zero_le_one
    (fun _ y _ ↦ le_rfl) (fun r y _ ↦ by
      rw [h1_expand]; change 1 - ‖y - x r‖ ^ 2 ≤ 1; linarith [sq_nonneg ‖y - x r‖])
    (fun _ ↦ rfl) (fun r ↦ by rw [h1_expand]; change 1 - ‖x r - x r‖ ^ 2 = 1; simp)
    (fun _ ↦ rfl) (fun r ↦ by
      rw [gradient_qQuad, hgrad1 (x r)]; dsimp only [p₁]; abel)
    (fun _ ↦ hkkt_star.1) (fun r ↦ by
      rw [h1_expand, hx_succ_eq r]
      nlinarith [hx_dist r, norm_nonneg (xStar - x r)])
    (fun r y hy _ ↦ by
      rw [hx_succ_eq r, hxStar_ball]
      exact isMaxOn_qQuadBallMax_closedBall hε _ 0 0 zero_le_one hy)
    ⟨xStar, hkkt_star.1, fun r ↦ by
      rw [h1_expand]
      nlinarith [hx_dist r, norm_nonneg (xStar - x r)]⟩
  refine ⟨hmono, tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_, hkkt_star⟩
  cases n with
  | zero => omega
  | succ n => rfl

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` two-timescale CSSCA Dirac witness**:
on `(Unit, Measure.dirac ())` with `τ r = ((r + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))` and
`γ r = ((r + 2 : ℕ) : ℝ)⁻¹`, the closed-ball radial-projection CSSCA iterates converge almost
surely to `xStar = (1/2, 0)`. -/
private theorem cssca_finTwo_dirac_witness :
    let _C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := qQuad (-1) (WithLp.toLp 2 ![1, 0]) 0
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let τ : ℕ → ℝ := fun r ↦ (((r + 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))⁻¹
    let γ : ℕ → ℝ := fun r ↦ ((r + 2 : ℕ) : ℝ)⁻¹
    let st : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (0, 0) fun r prev ↦
        ((1 - γ r) • prev.1 + γ r • qQuadBallMax (-1) prev.2 0 1,
          (1 - τ r) • prev.2 + τ r • (gradient f₀ prev.1 - (2 * (-1 : ℝ)) • prev.1))
    let x : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun r _ ↦ (st r).1
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun r ↦
        ‖qQuadBallMax (-1) (quadSurrogateCoeff (-1) τ 0
          (fun k ↦ x k ω) (fun k ↦ gradient f₀ (x k ω)) r) 0 1 - x r ω‖)
        atTop (𝓝 0) ∧
      Tendsto (fun r ↦ x r ω) atTop (𝓝 xStar) := by
  intro C f₀ xStar τ γ st x
  have hε : (-1 : ℝ) < 0 := by norm_num
  have hτ_eq : τ = ProbabilityTheory.polyStepSize 1 2 (3 / 4) := by
    ext r
    simp only [τ, ProbabilityTheory.polyStepSize_apply, one_div]
    push_cast
    rfl
  have hγ_eq : γ = ProbabilityTheory.polyStepSize 1 2 1 := by
    ext r
    simp only [γ, ProbabilityTheory.polyStepSize_apply, one_div, Real.rpow_one]
    push_cast
    rfl
  have hτ_pos : ∀ r, 0 < τ r := fun r ↦ by
    rw [hτ_eq]; exact ProbabilityTheory.polyStepSize_pos zero_lt_one zero_lt_two r
  have hτ_le : ∀ r, τ r ≤ 1 := fun r ↦ by
    dsimp only [τ]
    refine inv_le_one_of_one_le₀ (Real.one_le_rpow ?_ (by norm_num))
    exact_mod_cast (by omega : 1 ≤ r + 2)
  have hτ_rm := (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff
    (c := 1) (γ := 2) (p := 3 / 4) zero_lt_one zero_lt_two).mpr ⟨by norm_num, by norm_num⟩
  rw [← hτ_eq] at hτ_rm
  have hγ_pos : ∀ r, 0 < γ r := fun r ↦ by
    rw [hγ_eq]; exact ProbabilityTheory.polyStepSize_pos zero_lt_one zero_lt_two r
  have hγ_le : ∀ r, γ r ≤ 1 := fun r ↦ by
    dsimp only [γ]
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast (by omega : 1 ≤ r + 2)
  have hγ_rm := ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one
    (c := 1) (γ := 2) zero_lt_one zero_lt_two
  rw [← hγ_eq] at hγ_rm
  have hγτ_eq : (fun r ↦ γ r ^ 2 / τ r) = ProbabilityTheory.polyStepSize 1 2 (5 / 4) := by
    ext r
    have hbase : 0 < (r : ℝ) + 2 := by positivity
    have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; rfl
    dsimp only [γ, τ]
    rw [hcast, ProbabilityTheory.polyStepSize_apply, one_div, inv_pow, div_inv_eq_mul,
      ← Real.rpow_natCast ((r : ℝ) + 2) 2, ← Real.rpow_neg hbase.le,
      ← Real.rpow_add hbase, ← Real.rpow_neg hbase.le]
    norm_num
  have hγτ_sum : Summable (fun r ↦ γ r ^ 2 / τ r) := by
    rw [hγτ_eq, ProbabilityTheory.summable_polyStepSize_iff (c := 1) (γ := 2) (p := 5 / 4)
      zero_lt_one zero_lt_two]
    norm_num
  have hp_eq : ∀ r : ℕ, (st r).2 =
      quadSurrogateCoeff (-1) τ 0 (fun k ↦ (st k).1) (fun k ↦ gradient f₀ (st k).1) r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [quadSurrogateCoeff_succ, ← ih]
  have hx_mem : ∀ r ω, x r ω ∈ C := by
    intro r _
    induction r with
    | zero => exact Metric.mem_closedBall_self zero_le_one
    | succ r ih =>
      change (1 - γ r) • (st r).1 + γ r • qQuadBallMax (-1) (st r).2 0 1 ∈ C
      exact (convex_closedBall 0 1) ih (qQuadBallMax_mem_closedBall (-1) _ 0 zero_le_one)
        (sub_nonneg.mpr (hγ_le r)) (hγ_pos r).le (sub_add_cancel _ _)
  have hx_upd : ∀ r ω, x (r + 1) ω = (1 - γ r) • x r ω +
      γ r • qQuadBallMax (-1) (quadSurrogateCoeff (-1) τ 0 (x · ω)
        (fun k ↦ gradient f₀ (x k ω)) r) 0 1 := by
    intro r ω
    change (st (r + 1)).1 = (1 - γ r) • (st r).1 +
      γ r • qQuadBallMax (-1) (quadSurrogateCoeff (-1) τ 0 (fun k ↦ (st k).1)
        (fun k ↦ gradient f₀ (st k).1) r) 0 1
    rw [← hp_eq r]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_top
  let v₀ : ℕ → Unit → ℝ := fun r ω ↦ f₀ (x r ω)
  let g₀ : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun r ω ↦ gradient f₀ (x r ω)
  have hunit_meas : ∀ {α : Type} [TopologicalSpace α] (h : Unit → α),
      StronglyMeasurable[⊤] h := by
    intro α _ h
    have heq : h = fun _ ↦ h () := by ext ⟨⟩; rfl
    rw [heq]; exact stronglyMeasurable_const
  have hunit_memLp : ∀ {α : Type} [NormedAddCommGroup α] (h : Unit → α),
      MemLp h 2 (Measure.dirac ()) := by
    intro α _ h
    have heq : h = fun _ ↦ h () := by ext ⟨⟩; rfl
    rw [heq]; exact memLp_const (h ())
  have hae := cssca_qQuadBallMax_ae_stationarity (μ := Measure.dirac ()) (ℱ := ℱ)
    0 zero_lt_one (f₀ := f₀) (L₀ := 2 * (-(-1))) (ε := -1) (q₀₀ := 0) (σ_v₀ := 0) (σ_g₀ := 0)
    (p₀₀ := 0) hε (fun z _ ↦ differentiable_qQuad (-1) _ 0 z)
    (fun y _ z _ ↦ norm_gradient_qQuad_sub_le hε _ 0 y z)
    hτ_pos hτ_le hτ_rm.not_summable hτ_rm.summable_sq hγ_pos hγ_le hγ_rm.not_summable
    hγ_rm.tendsto_zero hγτ_sum (x := x) (v₀ := v₀) (g₀ := g₀) hx_mem
    (hunit_meas _) (fun _ ↦ hunit_meas _) (fun _ ↦ hunit_meas _)
    (fun _ ↦ hunit_memLp _) (fun _ ↦ hunit_memLp _)
    (fun r ↦ EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_top (hunit_meas (v₀ r))
      ((hunit_memLp (v₀ r)).integrable one_le_two)))
    (fun r ↦ EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_top (hunit_meas (g₀ r))
      ((hunit_memLp (g₀ r)).integrable one_le_two)))
    (fun r ↦ by
      have h0 : (fun ω : Unit ↦ |v₀ r ω - f₀ (x r ω)| ^ 2) = fun _ ↦ 0 := by ext _; simp [v₀]
      rw [h0, condExp_const le_top (0 : ℝ)]; exact Eventually.of_forall fun _ ↦ by positivity)
    (fun r ↦ by
      have h0 : (fun ω : Unit ↦ ‖g₀ r ω - gradient f₀ (x r ω)‖ ^ 2) = fun _ ↦ 0 := by
        ext _; simp [g₀]
      rw [h0, condExp_const le_top (0 : ℝ)]; exact Eventually.of_forall fun _ ↦ by positivity)
    hx_upd
  obtain ⟨_, huniq⟩ := isKKTStationaryOn_finTwo_unique_witness
  filter_upwards [hae] with ω ⟨hstep, hcl⟩
  refine ⟨hstep, tendsto_of_isCompact_of_unique_mapClusterPt
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun r ↦ hx_mem r ω) fun y hy ↦ ?_⟩
  obtain ⟨hy_mem, hy_vi⟩ := hcl y hy
  exact huniq y ⟨hy_mem, zero_le_one, 0, le_rfl, zero_mul 1, fun z hz ↦ by
    simpa using hy_vi z hz⟩

end StationarityWitnesses

end Optimization

end
