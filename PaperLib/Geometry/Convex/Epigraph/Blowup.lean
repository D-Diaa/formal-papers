/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Convex Domain Blow-up Compactness

This module establishes the blow-up compactness theorem for sequences of bounded open convex
domains in `EuclideanSpace ℝ (Fin n)`
(`PaperLib.Geometry.Convex.exists_subseq_localHausdorffTendsto_blowup`), together with basic
geometric properties and exact evaluations of inradius, circumradius, and eccentricity for open
balls and centered 2D open rectangles, as well as positive and negative examples for local
Hausdorff convergence (`Convex.LocalHausdorffTendsto`).

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Convex.openRect2D`: the centered 2D open rectangle `(-a, a) × (-b, b)` in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.Geometry.Convex.exists_subseq_localHausdorffTendsto_blowup`: every sequence of bounded
  open convex domains sandwiched between concentric balls `B(0, rbar)` and `B(0, Rbar)` and
  rescaled around base points `x k ∈ Ω k` at scales `lam k → 0⁺` admits a subsequence converging
  locally in the Hausdorff sense either to `Set.univ` or to an entire Lipschitz convex epigraph.
* `PaperLib.Geometry.Convex.inradius_ball`, `PaperLib.Geometry.Convex.circumradius_ball`,
  `PaperLib.Geometry.Convex.eccentricity_ball`: exact inradius, circumradius, and unit
  eccentricity of open balls in nontrivial real normed spaces.
* `PaperLib.Geometry.Convex.openRect2D_def`, `PaperLib.Geometry.Convex.mem_openRect2D_iff`,
  `PaperLib.Geometry.Convex.openRect2D_mono`, `PaperLib.Geometry.Convex.zero_mem_openRect2D`,
  `PaperLib.Geometry.Convex.isOpen_openRect2D`, `PaperLib.Geometry.Convex.convex_openRect2D`,
  `PaperLib.Geometry.Convex.isBounded_openRect2D`,
  `PaperLib.Geometry.Convex.inradius_openRect2D`,
  `PaperLib.Geometry.Convex.circumradius_openRect2D`,
  `PaperLib.Geometry.Convex.eccentricity_openRect2D`: monotonicity, openness, convexity,
  boundedness, inradius, circumradius, and eccentricity of centered 2D open rectangles.
* `PaperLib.Geometry.Convex.localHausdorffTendsto_blowup_ball_univ`,
  `PaperLib.Geometry.Convex.not_localHausdorffTendsto_empty_univ`,
  `PaperLib.Geometry.Convex.not_localHausdorffTendsto_ball_univ`: positive and negative examples
  for `Convex.LocalHausdorffTendsto` in `EuclideanSpace ℝ (Fin 2)`.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Section 10, ISBN
  0-691-08069-0.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis* (1998), Grundlehren der mathematischen
  Wissenschaften 317, Chapter 4, ISBN 3-540-62772-3.
* [R. Schneider, *Convex bodies: the Brunn-Minkowski theory*][schneider2014] (2014), Encyclopedia of
  Mathematics and its Applications 151, Chapter 1 & §1.8, doi:10.1017/cbo9781139003858, ISBN
  978-1-107-60101-7, Zbl 1287.52001.

## Tags

convex domain, blow-up compactness, local Hausdorff convergence, inradius, circumradius,
eccentricity
-/

public section

open Filter Metric Set
open _root_.Convex (LocalHausdorffTendsto circumradius eccentricity inradius
  lipschitzOnWith_ball_half_of_convexOn localHausdorffTendsto_of_linearIsometryEquiv_tendsto_one
  localHausdorffTendsto_univ_of_eventually_ball_subset two_mul_inradius_le_diam
  two_mul_le_diam_of_ball_subset inradius_le_circumradius)
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.Geometry.Convex

/-! ### Blow-up of Bounded Convex Domains -/

section Blowup

private noncomputable def unitVectorRotation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ a)ᗮ.reflection.trans (ℝ ∙ (a + b))ᗮ.reflection

private theorem unitVectorRotation_apply_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    unitVectorRotation a b a = b := by
  rw [unitVectorRotation, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact TauCeti.reflection_orthogonal_singleton_add_apply_neg (ha.trans hb.symm)

private theorem opNorm_unitVectorRotation_sub_id_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1) (hab : a + b ≠ 0) :
    ‖(unitVectorRotation a b).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ ≤ 4 * ‖a - ‖a + b‖⁻¹ • (a + b)‖ := by
  set u := ‖a + b‖⁻¹ • (a + b)
  have hnorm_ab : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_ab.le), inv_mul_cancel₀ hnorm_ab.ne']
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set w := (ℝ ∙ a)ᗮ.reflection y
  have hw_norm : ‖w‖ = ‖y‖ := (ℝ ∙ a)ᗮ.reflection.norm_map y
  have hdiff : ((unitVectorRotation a b).toLinearIsometry.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E) y = (2 * ⟪a - u, w⟫) • a + (2 * ⟪u, w⟫) • (a - u) := by
    change (ℝ ∙ (a + b))ᗮ.reflection w - y = _
    have hy_refl : (ℝ ∙ a)ᗮ.reflection w = y := by simp [w]
    nth_rw 1 [← hy_refl]
    have hrefl_ab : (ℝ ∙ (a + b))ᗮ.reflection w = w - (2 * ⟪u, w⟫) • u := by
      rw [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq]
      congr 1; simp only [u, real_inner_smul_left, smul_smul]; congr 1; field_simp [hnorm_ab.ne']
    rw [hrefl_ab, TauCeti.reflection_orthogonal_singleton_apply ha, inner_sub_left]
    simp only [mul_sub, sub_smul, smul_sub]; abel
  rw [hdiff]
  calc ‖(2 * ⟪a - u, w⟫) • a + (2 * ⟪u, w⟫) • (a - u)‖
      ≤ ‖(2 * ⟪a - u, w⟫) • a‖ + ‖(2 * ⟪u, w⟫) • (a - u)‖ := norm_add_le _ _
    _ = 2 * |⟪a - u, w⟫| * ‖a‖ + 2 * |⟪u, w⟫| * ‖a - u‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (‖a - u‖ * ‖w‖) * 1 + 2 * (‖u‖ * ‖w‖) * ‖a - u‖ := by
        rw [ha]; gcongr <;> exact abs_real_inner_le_norm _ _
    _ = 4 * ‖a - u‖ * ‖y‖ := by rw [hu, hw_norm]; ring

private theorem eq_starProjection_add_inner_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (y : E) :
    y = (Submodule.span ℝ {v})ᗮ.starProjection y + ⟪y, v⟫ • v := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hv,
    real_inner_comm]; abel

private theorem inner_add_smul_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (w : (Submodule.span ℝ {v})ᗮ) (s : ℝ) :
    ⟪(w : E) + s • v, v⟫ = s := by
  have hwv : ⟪(w : E), v⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [inner_add_left, hwv, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one]

private theorem norm_orthogonalProjectionOnto_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v y : E) :
    ‖(Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y‖ ≤ ‖y‖ :=
  (Submodule.span ℝ {v})ᗮ.norm_starProjection_apply_le y

private theorem orthogonalProjectionOnto_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v y : E) (s : ℝ) :
    (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto (y + s • v) =
      (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y := by
  ext
  simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]

private theorem convex_epigraph_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} {g : (Submodule.span ℝ {v})ᗮ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {y | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y) ≤ ⟪y, v⟫} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  change g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto (a • y₁ + b • y₂)) ≤
    ⟪a • y₁ + b • y₂, v⟫
  rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hc := hg.2 (mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y₁))
    (mem_univ ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y₂)) ha hb hab
  simp only [smul_eq_mul] at hc
  exact le_trans hc (add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
    (mul_le_mul_of_nonneg_left hy₂ hb))

private theorem mul_dist_lt_div_three {V : Type*} [PseudoMetricSpace V] {L : ℝ≥0} {ε : ℝ}
    {x y : V} (h : dist x y < ε / (3 * ((L : ℝ) + 1))) : (L : ℝ) * dist x y < ε / 3 := by
  have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  calc (L : ℝ) * dist x y ≤ ((L : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ((L : ℝ) + 1) * (ε / (3 * ((L : ℝ) + 1))) := mul_lt_mul_of_pos_left h hpos
    _ = ε / 3 := by field_simp

private theorem exists_subseq_tendsto_locally_uniform_of_lipschitzOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℕ → V → ℝ} {r : ℕ → ℝ} {L : ℝ≥0} {M : ℝ}
    (hr_top : Tendsto r atTop atTop) (hr_pos : ∀ k, 0 < r k)
    (hg_lip : ∀ k, LipschitzOnWith L (g k) (Metric.ball (0 : V) (r k / 2)))
    (hg_zero_bdd : ∀ k, |g k 0| ≤ M) :
    ∃ (φ : ℕ → ℕ) (glim : V → ℝ), StrictMono φ ∧ LipschitzWith L glim ∧
      (∀ w, Tendsto (fun k ↦ g (φ k) w) atTop (𝓝 (glim w))) ∧
      (∀ B > 0, ∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w ∈ Metric.closedBall (0 : V) B, |g (φ k) w - glim w| < ε) := by
  -- Step 1: Extract a subsequence converging on a countable dense subset via Tychonoff.
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq V
  let bound : ℕ → ℝ := fun j ↦ M + (L : ℝ) * ‖d j‖
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hg_zero_bdd 0)
  let clip : ℕ → ℕ → ℝ := fun k j ↦ max (-bound j) (min (bound j) (g k (d j)))
  have hclip_mem : ∀ k, clip k ∈ Set.pi Set.univ fun j ↦ Set.Icc (-bound j) (bound j) := by
    intro k j _
    have hbn : 0 ≤ bound j := by positivity
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨a, _, φ, hφ, hclip_lim⟩ := (isCompact_univ_pi fun j ↦
    isCompact_Icc (a := -bound j) (b := bound j)).tendsto_subseq hclip_mem
  have hr_φ : Tendsto (r ∘ φ) atTop atTop := hr_top.comp hφ.tendsto_atTop
  have hgd_lim : ∀ j : ℕ, Tendsto (fun k ↦ g (φ k) (d j)) atTop (𝓝 (a j)) := fun j ↦ by
    refine ((continuous_apply j).continuousAt.tendsto.comp hclip_lim).congr' ?_
    filter_upwards [hr_φ.eventually (eventually_gt_atTop (2 * ‖d j‖ + 1))] with k hk
    change 2 * ‖d j‖ + 1 < r (φ k) at hk
    have hdist := (hg_lip (φ k)).dist_le_mul (d j)
      (by rw [Metric.mem_ball, dist_zero_right]; linarith) 0
      (Metric.mem_ball_self (half_pos (hr_pos (φ k))))
    rw [Real.dist_eq, dist_zero_right] at hdist
    have h0 := abs_le.mp (hg_zero_bdd (φ k))
    have hlo : -bound j ≤ g (φ k) (d j) := by simp only [bound]; linarith [(abs_le.mp hdist).1]
    have hhi : g (φ k) (d j) ≤ bound j := by simp only [bound]; linarith [(abs_le.mp hdist).2]
    simp only [clip, Function.comp_apply, min_eq_right hhi, max_eq_right hlo]
  -- Step 2: Extend pointwise convergence from `d` to all of `V` by equicontinuity.
  have hpointwise : ∀ w : V, ∃ l : ℝ, Tendsto (fun k ↦ g (φ k) w) atTop (𝓝 l) := fun w ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hd_dense w)
      (ε / (3 * ((L : ℝ) + 1))) (by positivity)
    have hj_mul : (L : ℝ) * dist w (d j) < ε / 3 := mul_dist_lt_div_three hj
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp (hgd_lim j).cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hr_φ.eventually (eventually_gt_atTop (2 * max ‖w‖ ‖d j‖ + 1)))
    refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
    have hm2 : 2 * max ‖w‖ ‖d j‖ + 1 < r (φ m) := hN₂ m (le_of_max_le_right hm)
    have hk2 : 2 * max ‖w‖ ‖d j‖ + 1 < r (φ k) := hN₂ k (le_of_max_le_right hk)
    have hdm := (hg_lip (φ m)).dist_le_mul w
      (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖w‖ ‖d j‖])
      (d j) (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖w‖ ‖d j‖])
    have hdk := (hg_lip (φ k)).dist_le_mul (d j)
      (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖w‖ ‖d j‖])
      w (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖w‖ ‖d j‖])
    have hmid : dist (g (φ m) (d j)) (g (φ k) (d j)) < ε / 3 :=
      hN₁ m (le_of_max_le_left hm) k (le_of_max_le_left hk)
    rw [dist_comm (d j) w] at hdk
    linarith [dist_triangle4 (g (φ m) w) (g (φ m) (d j)) (g (φ k) (d j)) (g (φ k) w)]
  choose glim hglim using hpointwise
  -- Step 3: Pass to the limit to get global `L`-Lipschitzness of `glim`.
  have hglim_lip : LipschitzWith L glim := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    refine le_of_tendsto ((hglim w₁).dist (hglim w₂)) ?_
    filter_upwards [hr_φ.eventually (eventually_gt_atTop (2 * max ‖w₁‖ ‖w₂‖ + 1))] with k hk
    change 2 * max ‖w₁‖ ‖w₂‖ + 1 < r (φ k) at hk
    exact (hg_lip (φ k)).dist_le_mul w₁
      (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖w₁‖ ‖w₂‖])
      w₂ (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖w₁‖ ‖w₂‖])
  -- Step 4: Upgrade pointwise convergence to uniform convergence on closed balls by compactness.
  refine ⟨φ, glim, hφ, hglim_lip, hglim, fun B hB ε hε ↦ ?_⟩
  set δ := ε / (3 * ((L : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : V) B).elim_finite_subcover
    (fun w ↦ Metric.ball w δ) (fun _ ↦ Metric.isOpen_ball)
    (fun w _ ↦ mem_iUnion.mpr ⟨w, Metric.mem_ball_self hδ⟩)
  have hF_ev : ∀ᶠ k in atTop, ∀ w ∈ F, |g (φ k) w - glim w| < ε / 3 := by
    rw [eventually_all_finset]; intro w _
    exact ((tendsto_iff_dist_tendsto_zero.mp (hglim w)).eventually
      (gt_mem_nhds (by linarith : 0 < ε / 3))).mono fun k hk ↦ by simpa [Real.dist_eq] using hk
  filter_upwards [hF_ev, hr_φ.eventually (eventually_gt_atTop (2 * (B + δ) + 1))]
    with k hkF hkR w hw
  change 2 * (B + δ) + 1 < r (φ k) at hkR
  obtain ⟨w₀, hw₀F, hww₀⟩ := mem_iUnion₂.mp (hF hw)
  rw [Metric.mem_ball] at hww₀
  have hw_norm : ‖w‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hw₀_norm : ‖w₀‖ < B + δ := by
    have hsub := norm_sub_norm_le w₀ w
    rw [← dist_eq_norm, dist_comm] at hsub
    linarith
  have h1 : |g (φ k) w - g (φ k) w₀| ≤ (L : ℝ) * dist w w₀ := by
    simpa [Real.dist_eq] using (hg_lip (φ k)).dist_le_mul w
      (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      w₀ (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have h2 : |g (φ k) w₀ - glim w₀| < ε / 3 := hkF w₀ hw₀F
  have h3 : |glim w₀ - glim w| ≤ (L : ℝ) * dist w w₀ := by
    rw [dist_comm]; simpa [Real.dist_eq] using hglim_lip.dist_le_mul w₀ w
  have hLδ : (L : ℝ) * dist w w₀ < ε / 3 := mul_dist_lt_div_three hww₀
  linarith [abs_sub_le (g (φ k) w) (g (φ k) w₀) (glim w),
    abs_sub_le (g (φ k) w₀) (glim w₀) (glim w)]

private theorem dist_convex_comb_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ y p : E} {R r d₀ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hy : dist y x₀ < R) (hp : dist p x₀ ≤ r - d₀) :
    dist ((1 - t) • y + t • p) x₀ < (1 - t) * R + t * (r - d₀) := by
  rw [dist_eq_norm] at hy hp ⊢
  rw [show (1 - t) • y + t • p - x₀ = (1 - t) • (y - x₀) + t • (p - x₀) by
    simp only [smul_sub]; module]
  calc ‖(1 - t) • (y - x₀) + t • (p - x₀)‖
      ≤ ‖(1 - t) • (y - x₀)‖ + ‖t • (p - x₀)‖ := norm_add_le _ _
    _ = (1 - t) * ‖y - x₀‖ + t * ‖p - x₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
    _ < (1 - t) * R + t * (r - d₀) := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hy (by linarith)) (mul_le_mul_of_nonneg_left hp ht0.le)

private theorem dist_self_convex_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y p : E} {t : ℝ} (ht : 0 ≤ t) :
    dist y ((1 - t) • y + t • p) = t * dist y p := by
  rw [dist_eq_norm, dist_eq_norm, show y - ((1 - t) • y + t • p) = t • (y - p) by
    simp only [sub_smul, one_smul]; module, norm_smul, Real.norm_of_nonneg ht]

private theorem localHausdorffTendsto_epigraph_of_tendsto_unif {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1)
    {U : ℕ → Set E} {g : ℕ → (Submodule.span ℝ {v})ᗮ → ℝ}
    {glim : (Submodule.span ℝ {v})ᗮ → ℝ} {r t : ℕ → ℝ}
    (hglim_conv : ConvexOn ℝ Set.univ glim)
    (hr_top : Tendsto r atTop atTop) (ht_top : Tendsto t atTop atTop)
    (hg_lt : ∀ k (w : (Submodule.span ℝ {v})ᗮ) (s : ℝ), (w : E) + s • v ∈ U k → g k w < s)
    (hmem_of : ∀ k (w : (Submodule.span ℝ {v})ᗮ) (s : ℝ),
      w ∈ Metric.ball (0 : (Submodule.span ℝ {v})ᗮ) (r k) →
      g k w < s → s ≤ t k → (w : E) + s • v ∈ U k)
    (hunif : ∀ B > 0, ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ w ∈ Metric.closedBall (0 : (Submodule.span ℝ {v})ᗮ) B, |g k w - glim w| < ε) :
    LocalHausdorffTendsto U
      {y | glim ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y) ≤ ⟪y, v⟫} := by
  -- Step 1: Fix `x₀`, `ρ > 0`, a point `p ∈ B(x₀, ρ) ∩ H`, and push `p` vertically into `int(H)`.
  let P : E →L[ℝ] (Submodule.span ℝ {v})ᗮ := (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto
  let H : Set E := {y | glim (P y) ≤ ⟪y, v⟫}
  have hH_conv : Convex ℝ H := convex_epigraph_of_convexOn hglim_conv
  intro x₀ ρ hρ ⟨p, hpB, hpH⟩
  rw [Metric.mem_ball] at hpB
  set d₀ := ρ - dist p x₀
  have hd₀ : 0 < d₀ := sub_pos.mpr hpB
  rw [ENNReal.tendsto_nhds_zero]; intro ε_e hε_e
  obtain ⟨ε, _, hε_pos_e, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_e
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp hε_pos_e
  have hε_le : ENNReal.ofReal ε ≤ ε_e := hε_lt.le
  set η := min (d₀ / 2) (ε / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  set p' := p + η • v
  have hp'B : dist p' x₀ ≤ ρ - d₀ / 2 := by
    have hpp' : dist p' p = η := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hη.le]
    linarith [dist_triangle p' p x₀, min_le_left (d₀ / 2) (ε / 4)]
  have hp'H_strict : glim (P p') + η ≤ ⟪p', v⟫ := by
    have hip' : ⟪p', v⟫ = ⟪p, v⟫ + η := by
      simp only [p', inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
        mul_one]
    rw [show P p' = P p from orthogonalProjectionOnto_add_smul v p η, hip']
    linarith [show glim (P p) ≤ ⟪p, v⟫ from hpH]
  have hp'H : p' ∈ H := by change glim (P p') ≤ ⟪p', v⟫; linarith
  set s := min (1 / 2 : ℝ) (ε / (6 * (2 * ρ + 1)))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs_mul : s * (2 * ρ + 1) < ε / 3 := by
    have hpos : (0 : ℝ) < 2 * ρ + 1 := by positivity
    calc s * (2 * ρ + 1) ≤ (ε / (6 * (2 * ρ + 1))) * (2 * ρ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = ε / 6 := by field_simp
      _ < ε / 3 := by linarith
  set δ' := min (s * η) (min (s * (d₀ / 2) / 2) (min (ε / 3) (1 / 2)))
  have hδ' : 0 < δ' :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set B := ‖x₀‖ + ρ + 1
  have hB : 0 < B := by linarith [norm_nonneg x₀]
  filter_upwards [hr_top.eventually (eventually_gt_atTop (2 * B + 1)),
    ht_top.eventually (eventually_ge_atTop B), hunif B hB δ' hδ'] with k hk1 hk2 hk3
  refine le_trans (Metric.hausdorffEDist_le_of_mem_edist ?_ ?_) hε_le
  -- Step 2: Approximate every `z ∈ U k ∩ B(x₀, ρ)` by a point `y ∈ H ∩ B(x₀, ρ)`.
  · rintro z ⟨hzU, hzB⟩
    have hz_norm : ‖z‖ < B := by
      rw [Metric.mem_ball, dist_eq_norm] at hzB; linarith [norm_sub_norm_le z x₀]
    have hgz_lt : g k (P z) < ⟪z, v⟫ := hg_lt k (P z) ⟪z, v⟫ (by
      change (Submodule.span ℝ {v})ᗮ.starProjection z + ⟪z, v⟫ • v ∈ U k
      rwa [← eq_starProjection_add_inner_smul hv z])
    have hdiff := hk3 (P z) (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (norm_orthogonalProjectionOnto_le v z) hz_norm.le)
    set z₁ := z + δ' • v
    have hzz₁ : dist z₁ z = δ' := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hδ'.le]
    have hz₁H : z₁ ∈ H := by
      change glim (P z₁) ≤ ⟪z₁, v⟫
      have hiz₁ : ⟪z₁, v⟫ = ⟪z, v⟫ + δ' := by
        simp only [z₁, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv,
          one_pow, mul_one]
      rw [show P z₁ = P z from orthogonalProjectionOnto_add_smul v z δ', hiz₁]
      linarith [(abs_lt.mp hdiff).1]
    have hz₁_dist : dist z₁ x₀ < ρ + δ' := by
      rw [Metric.mem_ball] at hzB; linarith [dist_triangle z₁ z x₀]
    set y := (1 - s) • z₁ + s • p'
    have hyB : y ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball]
      have hlt := dist_convex_comb_lt hs_pos hs_lt1 hz₁_dist hp'B
      have hδ'in : δ' ≤ s * (d₀ / 2) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      nlinarith
    have hz₁y : dist z₁ y < ε / 3 := by
      rw [dist_self_convex_comb hs_pos.le]
      have hδ'1 : δ' ≤ 1 / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hdist_z₁p' : dist z₁ p' < 2 * ρ + 1 := by linarith [dist_triangle_right z₁ p' x₀]
      exact (mul_lt_mul_of_pos_left hdist_z₁p' hs_pos).trans hs_mul
    refine ⟨y, ⟨hH_conv hz₁H hp'H (by linarith) hs_pos.le (by ring), hyB⟩, ?_⟩
    rw [edist_dist]
    have hδ'e : δ' ≤ ε / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [dist_comm] at hzz₁; exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle z z₁ y])
  -- Step 3: Conversely, pull `y ∈ H ∩ B(x₀, ρ)` toward `p'` to obtain `y' ∈ U k ∩ B(x₀, ρ)`.
  · rintro y ⟨hyH, hyB⟩
    set y' := (1 - s) • y + s • p'
    have hy'B : y' ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball]
      have hlt := dist_convex_comb_lt hs_pos hs_lt1 (Metric.mem_ball.mp hyB) hp'B; nlinarith
    have hy'_norm : ‖y'‖ < B := by
      rw [Metric.mem_ball, dist_eq_norm] at hy'B; linarith [norm_sub_norm_le y' x₀]
    have hgap : glim (P y') + s * η ≤ ⟪y', v⟫ := by
      have hc := hglim_conv.2 (mem_univ (P y)) (mem_univ (P p'))
        (by linarith) hs_pos.le (by ring : (1 - s) + s = 1)
      simp only [smul_eq_mul] at hc
      have hco : y' = (1 - s) • y + s • p' := rfl
      rw [hco, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      have hhy : glim (P y) ≤ ⟪y, v⟫ := hyH
      have h1s : (1 - s) * glim (P y) ≤ (1 - s) * ⟪y, v⟫ :=
        mul_le_mul_of_nonneg_left hhy (by linarith)
      have hs1 : s * (glim (P p') + η) ≤ s * ⟪p', v⟫ :=
        mul_le_mul_of_nonneg_left hp'H_strict hs_pos.le
      linarith
    have hdiff := hk3 (P y') (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (norm_orthogonalProjectionOnto_le v y') hy'_norm.le)
    have hδ'gap : δ' ≤ s * η := min_le_left _ _
    have hgy'_lt : g k (P y') < ⟪y', v⟫ := by linarith [(abs_lt.mp hdiff).2]
    have hiy'_le_t : ⟪y', v⟫ ≤ t k := by
      have habs : |⟪y', v⟫| ≤ ‖y'‖ := by simpa [hv] using abs_real_inner_le_norm y' v
      linarith [(abs_le.mp habs).2]
    have hy'U : y' ∈ U k := by
      have hmem := hmem_of k (P y') ⟪y', v⟫
        (by rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_le_of_lt (norm_orthogonalProjectionOnto_le v y') (by linarith))
        hgy'_lt hiy'_le_t
      change (Submodule.span ℝ {v})ᗮ.starProjection y' + ⟪y', v⟫ • v ∈ U k at hmem
      rwa [← eq_starProjection_add_inner_smul hv y'] at hmem
    have hyy' : dist y y' < ε / 3 := by
      rw [dist_self_convex_comb hs_pos.le]
      have hdist_yp' : dist y p' < 2 * ρ + 1 := by
        rw [Metric.mem_ball] at hyB; linarith [dist_triangle_right y p' x₀]
      exact (mul_lt_mul_of_pos_left hdist_yp' hs_pos).trans hs_mul
    exact ⟨y', ⟨hy'U, hy'B⟩, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

private theorem exists_subseq_localHausdorffTendsto_aligned {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : 0 < c) {U : ℕ → Set E} {t r : ℕ → ℝ}
    (hU_open : ∀ k, IsOpen (U k)) (hU_conv : ∀ k, Convex ℝ (U k))
    (hU_zero : ∀ k, (0 : E) ∈ U k) (hr_pos : ∀ k, 0 < r k)
    (hU_sub : ∀ k, Metric.ball (t k • v) (r k) ⊆ U k)
    (hU_sup : ∀ k, U k ⊆ Metric.ball (t k • v) (c * r k))
    (ht_top : Tendsto t atTop atTop) (hr_top : Tendsto r atTop atTop) :
    ∃ (φ : ℕ → ℕ) (H : Set E), StrictMono φ ∧ LocalHausdorffTendsto (U ∘ φ) H ∧
      (H = Set.univ ∨
        ∃ g : (Submodule.span ℝ {v})ᗮ → ℝ,
          ConvexOn ℝ Set.univ g ∧ (∃ L : ℝ≥0, LipschitzWith L g) ∧ g 0 ≤ 0 ∧
          H = {y | g ((Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto y) ≤ ⟪y, v⟫}) := by
  -- Step 1: Define the lower profile functions `g k w = inf {s | w + s v ∈ U k}` and bound them.
  let P : E →L[ℝ] (Submodule.span ℝ {v})ᗮ := (Submodule.span ℝ {v})ᗮ.orthogonalProjectionOnto
  let V := (Submodule.span ℝ {v})ᗮ
  let g : ℕ → V → ℝ := fun k w ↦ sInf {s : ℝ | (w : E) + s • v ∈ U k}
  have hI_mem_t : ∀ k (w : V), w ∈ Metric.ball (0 : V) (r k) → (w : E) + t k • v ∈ U k :=
    fun k w hw ↦ hU_sub k (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hI_bdd : ∀ k (w : V), ∀ s, (w : E) + s • v ∈ U k → t k - c * r k ≤ s := fun k w s hs ↦ by
    have hball := hU_sup k hs
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have hinner : |s - t k| ≤ ‖(w : E) + s • v - t k • v‖ := by
      have h1 : ⟪(w : E) + s • v - t k • v, v⟫ = s - t k := by
        rw [show (w : E) + s • v - t k • v = (w : E) + (s - t k) • v by rw [sub_smul]; abel]
        exact inner_add_smul_unit hv w (s - t k)
      rw [← h1]; simpa [hv] using abs_real_inner_le_norm ((w : E) + s • v - t k • v) v
    linarith [(abs_le.mp (le_trans hinner hball.le)).1]
  have hg_lt_of_mem : ∀ k (w : V) (s : ℝ), (w : E) + s • v ∈ U k → g k w < s := fun k w s hs ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open k) _ hs
    have hmem : s - ε / 2 ∈ {s' : ℝ | (w : E) + s' • v ∈ U k} := hball <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show (w : E) + (s - ε / 2) • v - ((w : E) + s • v) = (-(ε / 2)) • v by
          rw [sub_smul, neg_smul]; abel,
        norm_smul, hv, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith
    linarith [csInf_le ⟨t k - c * r k, fun s' hs' ↦ hI_bdd k w s' hs'⟩ hmem]
  have hg_ge : ∀ k (w : V), w ∈ Metric.ball (0 : V) (r k) → t k - c * r k ≤ g k w :=
    fun k w hw ↦ le_csInf ⟨t k, hI_mem_t k w hw⟩ fun s hs ↦ hI_bdd k w s hs
  have hg_lt_t : ∀ k (w : V), w ∈ Metric.ball (0 : V) (r k) → g k w < t k := fun k w hw ↦
    hg_lt_of_mem k w (t k) (hI_mem_t k w hw)
  have hg_zero_neg : ∀ k, g k 0 < 0 := fun k ↦ hg_lt_of_mem k 0 0 (by simpa using hU_zero k)
  have hmem_of_gt_le : ∀ k (w : V) (s : ℝ), w ∈ Metric.ball (0 : V) (r k) →
      g k w < s → s ≤ t k → (w : E) + s • v ∈ U k := fun k w s hw hgs hst ↦ by
    obtain ⟨s₀, hs₀_mem, hs₀_lt⟩ := exists_lt_of_csInf_lt
      (⟨t k, hI_mem_t k w hw⟩ : {s' : ℝ | (w : E) + s' • v ∈ U k}.Nonempty) hgs
    have hpos : 0 < t k - s₀ := by linarith
    set a := (t k - s) / (t k - s₀)
    set b := (s - s₀) / (t k - s₀)
    have hab : a + b = 1 := by simp only [a, b]; rw [← add_div]; field_simp; ring
    convert hU_conv k hs₀_mem (hI_mem_t k w hw) (div_nonneg (by linarith) hpos.le)
      (div_nonneg (by linarith) hpos.le) hab using 1
    have hcoeff : a * s₀ + b * t k = s := by simp only [a, b]; field_simp; ring
    calc (w : E) + s • v = (a + b) • (w : E) + (a * s₀ + b * t k) • v := by
          rw [hab, one_smul, hcoeff]
      _ = a • ((w : E) + s₀ • v) + b • ((w : E) + t k • v) := by
          simp only [smul_add, add_smul, smul_smul]; abel
  -- Step 2: Establish convexity of `g k` on `B(0, r k)` and `L`-Lipschitzness on `B(0, r k / 2)`.
  have hg_conv : ∀ k, ConvexOn ℝ (Metric.ball (0 : V) (r k)) (g k) := fun k ↦
    ⟨convex_ball 0 (r k), fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
      le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨s₁, hs₁, hlt₁⟩ := exists_lt_of_csInf_lt
        (⟨t k, hI_mem_t k w₁ hw₁⟩ : {s : ℝ | (w₁ : E) + s • v ∈ U k}.Nonempty)
        (lt_add_of_pos_right _ hε)
      obtain ⟨s₂, hs₂, hlt₂⟩ := exists_lt_of_csInf_lt
        (⟨t k, hI_mem_t k w₂ hw₂⟩ : {s : ℝ | (w₂ : E) + s • v ∈ U k}.Nonempty)
        (lt_add_of_pos_right _ hε)
      have hcomb : ((a • w₁ + b • w₂ : V) : E) + (a * s₁ + b * s₂) • v ∈ U k := by
        convert hU_conv k hs₁ hs₂ ha hb hab using 1
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, add_smul, smul_smul]; abel
      have hle : g k (a • w₁ + b • w₂) ≤ a * s₁ + b * s₂ :=
        csInf_le ⟨t k - c * r k, fun s hs ↦ hI_bdd k _ s hs⟩ hcomb
      have hlin := add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha)
        (mul_le_mul_of_nonneg_left hlt₂.le hb)
      have hrhs : a * (g k w₁ + ε) + b * (g k w₂ + ε) = a • g k w₁ + b • g k w₂ + ε := by
        simp only [smul_eq_mul]; nlinarith
      linarith⟩
  set L : ℝ≥0 := (2 * c).toNNReal
  have hg_lip : ∀ k, LipschitzOnWith L (g k) (Metric.ball (0 : V) (r k / 2)) := fun k ↦ by
    have h := lipschitzOnWith_ball_half_of_convexOn (hr_pos k) (hg_conv k)
      fun w₁ hw₁ w₂ hw₂ ↦ (abs_le (b := c * r k)).mpr
        ⟨by linarith [hg_ge k w₁ hw₁, hg_lt_t k w₂ hw₂],
          by linarith [hg_ge k w₂ hw₂, hg_lt_t k w₁ hw₁]⟩
    rwa [show (2 * (c * r k) / r k).toNNReal = L by congr 1; field_simp [(hr_pos k).ne']] at h
  -- Step 3: Split into `g k 0 → -∞` (limit `Set.univ`) vs bounded `g k 0` (epigraph limit).
  by_cases hbot : Tendsto (fun k ↦ g k 0) atTop atBot
  · refine ⟨id, Set.univ, strictMono_id, ?_, Or.inl rfl⟩
    refine localHausdorffTendsto_univ_of_eventually_ball_subset fun x₀ ρ hρ ↦ ?_
    set B := ‖x₀‖ + ρ
    filter_upwards [hr_top.eventually (eventually_gt_atTop (2 * B + 1)),
      ht_top.eventually (eventually_ge_atTop B),
      hbot.eventually (Filter.eventually_lt_atBot (-B - (L : ℝ) * B))] with k hk1 hk2 hk3 y hy
    have hy_norm : ‖y‖ < B := by
      rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_sub_norm_le y x₀]
    have hPy_le : ‖P y‖ ≤ B := le_trans (norm_orthogonalProjectionOnto_le v y) hy_norm.le
    have hPy : P y ∈ Metric.ball (0 : V) (r k / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hdist := (hg_lip k).dist_le_mul (P y) hPy 0
      (Metric.mem_ball_self (half_pos (hr_pos k)))
    rw [Real.dist_eq, dist_zero_right] at hdist
    have hgy_le : g k (P y) ≤ g k 0 + (L : ℝ) * B := by
      have hLB : (L : ℝ) * ‖P y‖ ≤ (L : ℝ) * B := mul_le_mul_of_nonneg_left hPy_le L.coe_nonneg
      linarith [(abs_le.mp hdist).2]
    have habs : |⟪y, v⟫| ≤ ‖y‖ := by simpa [hv] using abs_real_inner_le_norm y v
    have hmem := hmem_of_gt_le k (P y) ⟪y, v⟫
      (Metric.ball_subset_ball (by linarith [hr_pos k]) hPy)
      (by linarith [(abs_le.mp habs).1]) (by linarith [(abs_le.mp habs).2])
    change (Submodule.span ℝ {v})ᗮ.starProjection y + ⟪y, v⟫ • v ∈ U k at hmem
    rwa [← eq_starProjection_add_inner_smul hv y] at hmem
  · rw [tendsto_atBot] at hbot; push Not at hbot
    obtain ⟨M, hM_freq⟩ := hbot
    obtain ⟨φ₁, hφ₁, hM_le⟩ := Filter.extraction_of_frequently_atTop hM_freq
    have hbdd0 : ∀ k, |g (φ₁ k) 0| ≤ |M| := fun k ↦ abs_le.mpr
      ⟨by linarith [hM_le k, neg_abs_le M], by linarith [hg_zero_neg (φ₁ k), abs_nonneg M]⟩
    obtain ⟨φ₂, glim, hφ₂, hglim_lip, hglim_pt, hglim_unif⟩ :=
      exists_subseq_tendsto_locally_uniform_of_lipschitzOn
        (hr_top.comp hφ₁.tendsto_atTop) (fun k ↦ hr_pos (φ₁ k))
        (fun k ↦ hg_lip (φ₁ k)) hbdd0
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ : StrictMono φ := hφ₁.comp hφ₂
    have hr_φ : Tendsto (r ∘ φ) atTop atTop := hr_top.comp hφ.tendsto_atTop
    have hglim_conv : ConvexOn ℝ Set.univ glim :=
      ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ by
      refine le_of_tendsto_of_tendsto (hglim_pt (a • w₁ + b • w₂))
        (((hglim_pt w₁).const_smul a).add ((hglim_pt w₂).const_smul b)) ?_
      filter_upwards [hr_φ.eventually (eventually_gt_atTop (max ‖w₁‖ ‖w₂‖ + 1))] with k hk
      change max ‖w₁‖ ‖w₂‖ + 1 < r (φ k) at hk
      exact (hg_conv (φ k)).2
        (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖w₁‖ ‖w₂‖])
        (by rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖w₁‖ ‖w₂‖])
        ha hb hab⟩
    have hglim_zero : glim 0 ≤ 0 :=
      le_of_tendsto (hglim_pt 0) (Eventually.of_forall fun k ↦ (hg_zero_neg (φ k)).le)
    refine ⟨φ, {y | glim (P y) ≤ ⟪y, v⟫}, hφ, ?_,
      Or.inr ⟨glim, hglim_conv, ⟨L, hglim_lip⟩, hglim_zero, rfl⟩⟩
    exact localHausdorffTendsto_epigraph_of_tendsto_unif hv hglim_conv hr_φ
      (ht_top.comp hφ.tendsto_atTop) (fun k ↦ hg_lt_of_mem (φ k))
      (fun k ↦ hmem_of_gt_le (φ k)) hglim_unif

/-- **Blow-up convergence of bounded convex domains**:
Let `n ≥ 1`, `0 < rbar < Rbar`, and let `Ω k ⊆ EuclideanSpace ℝ (Fin n)` be open convex sets
with `Metric.ball 0 rbar ⊆ Ω k ⊆ Metric.ball 0 Rbar`, `x k ∈ Ω k`, and `0 < lam k → 0`.
Setting `Ωtilde k := (fun y ↦ (lam k)⁻¹ • (y - x k)) '' Ω k`, there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and `H : Set (EuclideanSpace ℝ (Fin n))` such that
`Convex.LocalHausdorffTendsto (Ωtilde ∘ φ) H`, and either `H = Set.univ` or there exist a unit
vector `v` and a globally Lipschitz convex function `g : (Submodule.span ℝ {v})ᗮ → ℝ` with
`g 0 ≤ 0` such that
`H = {y | g ⟨(Submodule.span ℝ {v})ᗮ.starProjection y, _⟩ ≤ ⟪y, v⟫}`. -/
theorem exists_subseq_localHausdorffTendsto_blowup {n : ℕ} (hn : 1 ≤ n)
    {rbar Rbar : ℝ} (hr : 0 < rbar) (hrR : rbar < Rbar)
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : ∀ k, IsOpen (Ω k)) (hΩ_conv : ∀ k, Convex ℝ (Ω k))
    (hΩ_sub : ∀ k, Metric.ball 0 rbar ⊆ Ω k) (hΩ_sup : ∀ k, Ω k ⊆ Metric.ball 0 Rbar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ k, x k ∈ Ω k)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_zero : Tendsto lam atTop (𝓝 0)) :
    let Ωtilde : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ (fun y ↦ (lam k)⁻¹ • (y - x k)) '' Ω k
    ∃ (φ : ℕ → ℕ) (H : Set (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ LocalHausdorffTendsto (Ωtilde ∘ φ) H ∧
      (H = Set.univ ∨
        ∃ (v : EuclideanSpace ℝ (Fin n)) (g : (Submodule.span ℝ {v})ᗮ → ℝ),
          ‖v‖ = 1 ∧ ConvexOn ℝ Set.univ g ∧ (∃ L : ℝ≥0, LipschitzWith L g) ∧
          g 0 ≤ 0 ∧
          H = {y | g ⟨(Submodule.span ℝ {v})ᗮ.starProjection y,
            Submodule.starProjection_apply_mem _ y⟩ ≤ ⟪y, v⟫}) := by
  intro Ωtilde
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Step 1: Establish openness, convexity, and ball sandwiching around `z k = -(lam k)⁻¹ • x k`.
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -(lam k)⁻¹ • x k
  let r : ℕ → ℝ := fun k ↦ rbar / lam k
  let R : ℕ → ℝ := fun k ↦ Rbar / lam k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ div_pos hr (hlam_pos k)
  have hRbar : 0 < Rbar := lt_trans hr hrR
  have hr_top : Tendsto r atTop atTop := by
    have hinv : Tendsto (fun k ↦ (lam k)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_zero
          (Eventually.of_forall hlam_pos))
    simpa [r, div_eq_mul_inv] using Tendsto.const_mul_atTop hr hinv
  have hΩtilde_zero : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωtilde k := fun k ↦
    ⟨x k, hx k, by simp⟩
  have hΩtilde_smul : ∀ k, Ωtilde k = (lam k)⁻¹ • ((fun y ↦ y - x k) '' Ω k) :=
    fun k ↦ by ext y; simp [Ωtilde, Set.mem_smul_set]
  have hΩtilde_open : ∀ k, IsOpen (Ωtilde k) := fun k ↦ by
    have h1 : IsOpen ((fun y ↦ y - x k) '' Ω k) := by
      convert (Homeomorph.addRight (-x k)).isOpenMap _ (hΩ_open k) using 1
      ext y; simp [sub_eq_add_neg]
    rw [hΩtilde_smul k]; exact h1.smul₀ (inv_ne_zero (hlam_pos k).ne')
  have hΩtilde_conv : ∀ k, Convex ℝ (Ωtilde k) := fun k ↦ by
    have h1 : Convex ℝ ((fun y ↦ y - x k) '' Ω k) := by
      convert (hΩ_conv k).translate (-x k) using 1
      ext y; simp [sub_eq_add_neg, add_comm]
    rw [hΩtilde_smul k]; exact h1.smul (lam k)⁻¹
  have hΩtilde_sub : ∀ k, Metric.ball (z k) (r k) ⊆ Ωtilde k := fun k w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    refine ⟨x k + lam k • w, hΩ_sub k ?_,
      by simp [smul_smul, inv_mul_cancel₀ (hlam_pos k).ne']⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hvec : x k + lam k • w = lam k • (w - z k) := by
      simp only [z, neg_smul, sub_neg_eq_add, smul_add, smul_smul,
        mul_inv_cancel₀ (hlam_pos k).ne', one_smul]; abel
    rw [hvec, norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
    calc lam k * ‖w - z k‖ < lam k * (rbar / lam k) := mul_lt_mul_of_pos_left hw (hlam_pos k)
      _ = rbar := mul_div_cancel₀ _ (hlam_pos k).ne'
  have hΩtilde_sup : ∀ k, Ωtilde k ⊆ Metric.ball (z k) (R k) := by
    rintro k _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ < Rbar := by simpa [Metric.mem_ball, dist_zero_right] using hΩ_sup k hy
    have hdiff : (lam k)⁻¹ • (y - x k) - z k = (lam k)⁻¹ • y := by
      simp only [z, smul_sub, neg_smul]; abel
    rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos k).le)]
    calc (lam k)⁻¹ * ‖y‖ < (lam k)⁻¹ * Rbar :=
          mul_lt_mul_of_pos_left hyR (inv_pos.mpr (hlam_pos k))
      _ = R k := by simp [R, div_eq_inv_mul]
  -- Step 2: Case split on whether `‖z k‖ → +∞`.
  by_cases hz_top : Tendsto (fun k ↦ ‖z k‖) atTop atTop
  · -- Step 2a: Extract a convergent unit direction `u' k → v₀` and rotate `z` onto `ℝ≥0 • v₀`.
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hz_top.eventually (eventually_gt_atTop (0 : ℝ)))
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    have hshift : StrictMono shift := fun _ _ h ↦ Nat.add_lt_add_right h N₀
    have hz_pos : ∀ k, 0 < ‖z (shift k)‖ := fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖z (shift k)‖⁻¹ • z (shift k)
    have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hz_pos k).le),
        inv_mul_cancel₀ (hz_pos k).ne']
    obtain ⟨v₀, hv₀_mem, φ₁, hφ₁, hu_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq
        (fun k ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm k)
    have hv₀ : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_iff_dist_tendsto_zero.mp hu_lim).eventually (gt_mem_nhds one_pos))
    let ψ : ℕ → ℕ := fun k ↦ shift (φ₁ (k + N₁))
    have hψ : StrictMono ψ := hshift.comp (hφ₁.comp (fun _ _ h ↦ Nat.add_lt_add_right h N₁))
    let u' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ u (φ₁ (k + N₁))
    have hu'_lim : Tendsto u' atTop (𝓝 v₀) := hu_lim.comp (tendsto_add_atTop_nat N₁)
    have hu'_add_ne : ∀ k, u' k + v₀ ≠ 0 := fun k h0 ↦ by
      have hdist : dist (u' k) v₀ < 1 := hN₁ (k + N₁) (Nat.le_add_left N₁ k)
      rw [eq_neg_of_add_eq_zero_left h0, dist_eq_norm,
        show -v₀ - v₀ = (-2 : ℝ) • v₀ by rw [neg_smul, two_smul]; abel,
        norm_smul, hv₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos] at hdist
      linarith
    let O : ℕ → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun k ↦ unitVectorRotation (u' k) v₀
    have hO_tendsto : Tendsto (fun k ↦
        ‖(O k).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ opNorm_unitVectorRotation_sub_id_le (hu_norm _) (hu'_add_ne k)) ?_
      have hadd : Tendsto (fun k ↦ u' k + v₀) atTop (𝓝 ((2 : ℝ) • v₀)) := by
        simpa [two_smul] using hu'_lim.add tendsto_const_nhds
      have hnorm2 : ‖(2 : ℝ) • v₀‖ = 2 := by
        rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg (by norm_num)]
      have hunit : Tendsto (fun k ↦ ‖u' k + v₀‖⁻¹ • (u' k + v₀)) atTop (𝓝 v₀) := by
        have h1 : Tendsto (fun k ↦ ‖u' k + v₀‖⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := by
          simpa [hnorm2] using ((continuous_norm.tendsto _).comp hadd).inv₀
            (by rw [hnorm2]; norm_num)
        simpa [smul_smul] using h1.smul hadd
      have hsub : Tendsto (fun k ↦ u' k - ‖u' k + v₀‖⁻¹ • (u' k + v₀)) atTop (𝓝 0) := by
        simpa [sub_self] using hu'_lim.sub hunit
      have hc : Tendsto (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖) (𝓝 0) (𝓝 0) := by
        simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
      simpa using (hc.comp hsub).const_mul 4
    -- Step 2b: Apply aligned blow-up convergence to `U k = O k '' Ωtilde (ψ k)` and pull back.
    let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ O k '' Ωtilde (ψ k)
    let t : ℕ → ℝ := fun k ↦ ‖z (ψ k)‖
    have hOz : ∀ k, O k (z (ψ k)) = t k • v₀ := fun k ↦ by
      have hz_eq : z (ψ k) = t k • u' k := by
        simp only [t, u', u, ψ]
        rw [smul_smul, mul_inv_cancel₀ (hz_pos _).ne', one_smul]
      rw [hz_eq, map_smul, unitVectorRotation_apply_self (hu_norm _) hv₀]
    have hU_sub : ∀ k, Metric.ball (t k • v₀) (r (ψ k)) ⊆ U k := fun k w hw ↦ by
      rw [← hOz k] at hw
      refine ⟨(O k).symm w, hΩtilde_sub (ψ k) ?_, (O k).apply_symm_apply w⟩
      rw [Metric.mem_ball] at hw ⊢
      have heq : dist ((O k).symm w) (z (ψ k)) = dist w (O k (z (ψ k))) := by
        calc dist ((O k).symm w) (z (ψ k))
            = dist (O k ((O k).symm w)) (O k (z (ψ k))) :=
              ((O k).isometry.dist_eq ((O k).symm w) (z (ψ k))).symm
          _ = dist w (O k (z (ψ k))) := by rw [(O k).apply_symm_apply w]
      rwa [heq]
    have hU_sup : ∀ k, U k ⊆ Metric.ball (t k • v₀) ((Rbar / rbar) * r (ψ k)) := by
      rintro k _ ⟨w, hw, rfl⟩
      rw [show (Rbar / rbar) * r (ψ k) = R (ψ k) by simp only [r, R]; field_simp [hr.ne'],
        ← hOz k, Metric.mem_ball, (O k).isometry.dist_eq]
      exact hΩtilde_sup (ψ k) hw
    obtain ⟨φ₂, H, hφ₂, hU_lim, hH_cases⟩ :=
      exists_subseq_localHausdorffTendsto_aligned hv₀ (div_pos hRbar hr)
        (fun k ↦ (O k).toHomeomorph.isOpenMap _ (hΩtilde_open (ψ k)))
        (fun k ↦ (hΩtilde_conv (ψ k)).linear_image (O k).toLinearMap)
        (fun k ↦ ⟨0, hΩtilde_zero (ψ k), map_zero (O k)⟩)
        (fun k ↦ hr_pos (ψ k)) hU_sub hU_sup
        (hz_top.comp hψ.tendsto_atTop) (hr_top.comp hψ.tendsto_atTop)
    have hH_conv : Convex ℝ H := by
      rcases hH_cases with rfl | ⟨g, hg_conv, _, _, rfl⟩
      · exact convex_univ
      · exact convex_epigraph_of_convexOn hg_conv
    refine ⟨ψ ∘ φ₂, H, hψ.comp hφ₂,
      localHausdorffTendsto_of_linearIsometryEquiv_tendsto_one (O := O ∘ φ₂) hH_conv
        (hO_tendsto.comp hφ₂.tendsto_atTop) hU_lim, ?_⟩
    rcases hH_cases with rfl | ⟨g, hg_conv, hg_lip, hg_zero, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v₀, g, hv₀, hg_conv, hg_lip, hg_zero, rfl⟩
  · -- Step 2c: Bounded `‖z (φ k)‖ ≤ M` yields `B(y₀, ρ) ⊆ Ωtilde (φ k)` eventually.
    rw [Filter.tendsto_atTop] at hz_top; push Not at hz_top
    obtain ⟨M, hM_freq⟩ := hz_top
    obtain ⟨φ, hφ, hM_le⟩ := Filter.extraction_of_frequently_atTop hM_freq
    refine ⟨φ, Set.univ, hφ, ?_, Or.inl rfl⟩
    refine localHausdorffTendsto_univ_of_eventually_ball_subset fun y₀ ρ hρ ↦ ?_
    filter_upwards [(hr_top.comp hφ.tendsto_atTop).eventually
      (eventually_gt_atTop (‖y₀‖ + ρ + M))] with k hk y hy
    change ‖y₀‖ + ρ + M < r (φ k) at hk
    refine hΩtilde_sub (φ k) ?_; rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have htri := norm_sub_le (y - y₀) (z (φ k) - y₀)
    have htri2 := norm_sub_le (z (φ k)) y₀
    rw [show (y - y₀) - (z (φ k) - y₀) = y - z (φ k) by abel] at htri
    linarith [hM_le k]

end Blowup

/-! ### Explicit Radii and Local Hausdorff Convergence Examples -/

section RadiiAndExamples

/-- The inradius of an open ball `Metric.ball x r` (`0 < r`) in a nontrivial real normed space
is `r`. -/
theorem inradius_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : E} {r : ℝ} (hr : 0 < r) : inradius (Metric.ball x r) = r := by
  have hdiam : Metric.diam (Metric.ball x r) ≤ 2 * r := Metric.diam_ball hr.le
  refine le_antisymm
    (by linarith [two_mul_inradius_le_diam (Metric.isBounded_ball (x := x) (r := r))]) ?_
  exact le_csSup ⟨r, fun s ⟨_, _, _, hsub⟩ ↦ by
    linarith [two_mul_le_diam_of_ball_subset Metric.isBounded_ball hsub]⟩
    ⟨hr, x, Metric.mem_ball_self hr, subset_rfl⟩

/-- The circumradius of an open ball `Metric.ball x r` (`0 < r`) in a nontrivial real normed space
is `r`. -/
theorem circumradius_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : E} {r : ℝ} (hr : 0 < r) : circumradius (Metric.ball x r) = r := by
  refine le_antisymm
    (csInf_le ⟨0, fun _ hR ↦ hR.1.le⟩ ⟨hr, x, Metric.mem_ball_self hr, subset_rfl⟩) ?_
  calc r = inradius (Metric.ball x r) := (inradius_ball hr).symm
    _ ≤ circumradius (Metric.ball x r) :=
        inradius_le_circumradius ⟨x, Metric.mem_ball_self hr⟩ Metric.isBounded_ball

/-- The eccentricity of any open ball `Metric.ball x r` (`0 < r`) in a nontrivial real normed space
equals `1`. -/
theorem eccentricity_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : E} {r : ℝ} (hr : 0 < r) : eccentricity (Metric.ball x r) = 1 := by
  rw [_root_.Convex.eccentricity_def, circumradius_ball hr, inradius_ball hr, div_self hr.ne']

/-- The centered 2D open rectangle `(-a, a) × (-b, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def openRect2D (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < a ∧ |x 1| < b}

/-- Unfolding lemma for `PaperLib.Geometry.Convex.openRect2D`. -/
theorem openRect2D_def (a b : ℝ) :
    openRect2D a b = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < a ∧ |x 1| < b} := rfl

/-- Membership characterization for `PaperLib.Geometry.Convex.openRect2D`. -/
@[grind =]
theorem mem_openRect2D_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openRect2D a b ↔ |x 0| < a ∧ |x 1| < b := Iff.rfl

/-- Monotonicity of `openRect2D` in both half-side-lengths. -/
@[gcongr]
theorem openRect2D_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    openRect2D a₁ b₁ ⊆ openRect2D a₂ b₂ :=
  fun _ ⟨h0, h1⟩ ↦ ⟨lt_of_lt_of_le h0 ha, lt_of_lt_of_le h1 hb⟩

/-- The origin belongs to `openRect2D a b` whenever `0 < a` and `0 < b`. -/
theorem zero_mem_openRect2D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ openRect2D a b := by
  refine ⟨?_, ?_⟩ <;> simp [ha, hb]

/-- The centered 2D open rectangle `openRect2D a b` is open. -/
theorem isOpen_openRect2D (a b : ℝ) : IsOpen (openRect2D a b) :=
  (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs) continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs) continuous_const)

/-- The centered 2D open rectangle `openRect2D a b` is convex. -/
theorem convex_openRect2D (a b : ℝ) : Convex ℝ (openRect2D a b) := by
  have hpre : openRect2D a b =
      ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Metric.ball 0 a) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Metric.ball 0 b) := by
    ext x; simp [mem_openRect2D_iff, Metric.mem_ball]
  rw [hpre]
  exact ((convex_ball (0 : ℝ) a).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_ball (0 : ℝ) b).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem norm_sq_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- The centered 2D open rectangle `openRect2D a b` is bounded. -/
theorem isBounded_openRect2D (a b : ℝ) : Bornology.IsBounded (openRect2D a b) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := Real.sqrt ((max a 1) ^ 2 + (max b 1) ^ 2))).subset ?_
  intro x ⟨hx0, hx1⟩
  have hxa : |x 0| < max a 1 := lt_of_lt_of_le hx0 (le_max_left _ _)
  have hxb : |x 1| < max b 1 := lt_of_lt_of_le hx1 (le_max_left _ _)
  rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [norm_sq_euclidean2]
  nlinarith [abs_lt.mp hxa, abs_lt.mp hxb]

/-- The inradius of `openRect2D a b` for `0 < a ≤ b` equals `a`. -/
theorem inradius_openRect2D {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    inradius (openRect2D a b) = a := by
  have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a ⊆ openRect2D a b := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have h1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    exact ⟨lt_of_le_of_lt h0 hx, lt_of_le_of_lt h1 (lt_of_lt_of_le hx hab)⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openRect2D a b :=
    zero_mem_openRect2D ha (lt_of_lt_of_le ha hab)
  have hle : ∀ r, 0 < r → (∃ x ∈ openRect2D a b, Metric.ball x r ⊆ openRect2D a b) → r ≤ a := by
    rintro r _ ⟨x, _, hball⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hεr : r ≤ ε / 2
    · linarith
    · push Not at hεr; let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have ht : 0 < r - ε / 2 := by linarith
      have hp : x + (r - ε / 2) • e0 ∈ openRect2D a b := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm, mul_one,
          Real.norm_of_nonneg ht.le]; linarith
      have hm : x - (r - ε / 2) • e0 ∈ openRect2D a b := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he0_norm,
          mul_one, Real.norm_of_nonneg ht.le]; linarith
      have hp0 : |x 0 + (r - ε / 2)| < a := by simpa [e0] using hp.1
      have hm0 : |x 0 - (r - ε / 2)| < a := by simpa [e0] using hm.1
      linarith [(abs_lt.mp hp0).2, (abs_lt.mp hm0).1]
  refine le_antisymm
    (csSup_le ⟨a, ha, 0, h0_mem, hsub_ball⟩ fun r ⟨hr, hex⟩ ↦ hle r hr hex)
    (le_csSup ⟨a, fun r ⟨hr, hex⟩ ↦ hle r hr hex⟩ ⟨ha, 0, h0_mem, hsub_ball⟩)

/-- The circumradius of `openRect2D a b` for `0 < a` and `0 < b` equals `√(a ^ 2 + b ^ 2)`. -/
theorem circumradius_openRect2D {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    circumradius (openRect2D a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openRect2D a b := zero_mem_openRect2D ha hb
  have hsub : openRect2D a b ⊆ Metric.ball 0 (Real.sqrt (a ^ 2 + b ^ 2)) := by
    intro x ⟨hx0, hx1⟩
    rw [Metric.mem_ball, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [norm_sq_euclidean2]; nlinarith [abs_lt.mp hx0, abs_lt.mp hx1]
  have hge : ∀ R, 0 < R → (∃ x ∈ openRect2D a b, openRect2D a b ⊆ Metric.ball x R) →
      Real.sqrt (a ^ 2 + b ^ 2) ≤ R := by
    rintro R _ ⟨x, _, hball⟩; refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_
    by_cases hs0 : s ≤ 0
    · linarith
    · push Not at hs0; set t := s / Real.sqrt (a ^ 2 + b ^ 2)
      have ht_pos : 0 < t := div_pos hs0 (Real.sqrt_pos.mpr hsq_pos)
      have ht_lt1 : t < 1 := (div_lt_one (Real.sqrt_pos.mpr hsq_pos)).mpr hs
      let s0 : ℝ := if 0 ≤ x 0 then -1 else 1; let s1 : ℝ := if 0 ≤ x 1 then -1 else 1
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t * s0 * a, t * s1 * b]
      have hy_mem : y ∈ openRect2D a b := by
        have hs0_abs : |s0| = 1 := by simp only [s0]; split_ifs <;> norm_num
        have hs1_abs : |s1| = 1 := by simp only [s1]; split_ifs <;> norm_num
        refine ⟨?_, ?_⟩
        · change |t * s0 * a| < a
          rw [abs_mul, abs_mul, abs_of_pos ht_pos, hs0_abs, mul_one, abs_of_pos ha]; nlinarith
        · change |t * s1 * b| < b
          rw [abs_mul, abs_mul, abs_of_pos ht_pos, hs1_abs, mul_one, abs_of_pos hb]; nlinarith
      have hdist : ‖y - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hball hy_mem
      have hta : 0 < t * a := mul_pos ht_pos ha; have htb : 0 < t * b := mul_pos ht_pos hb
      have h0_sq : (t * a) ^ 2 ≤ (y 0 - x 0) ^ 2 := by
        change (t * a) ^ 2 ≤ (t * s0 * a - x 0) ^ 2; simp only [s0]; split_ifs <;> nlinarith
      have h1_sq : (t * b) ^ 2 ≤ (y 1 - x 1) ^ 2 := by
        change (t * b) ^ 2 ≤ (t * s1 * b - x 1) ^ 2; simp only [s1]; split_ifs <;> nlinarith
      have hnsq : s ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [norm_sq_euclidean2]
        have hs_eq : s ^ 2 = (t * a) ^ 2 + (t * b) ^ 2 := by
          have ht_sq : t ^ 2 * (a ^ 2 + b ^ 2) = s ^ 2 := by
            simp only [t, div_pow, Real.sq_sqrt hsq_pos.le]; exact div_mul_cancel₀ _ hsq_pos.ne'
          linarith
        have hy0 : (y - x) 0 = y 0 - x 0 := rfl; have hy1 : (y - x) 1 = y 1 - x 1 := rfl
        rw [hy0, hy1]; linarith
      nlinarith [norm_nonneg (y - x)]
  refine le_antisymm
    (csInf_le ⟨0, fun _ hR ↦ hR.1.le⟩ ⟨Real.sqrt_pos.mpr hsq_pos, 0, h0_mem, hsub⟩)
    (le_csInf ⟨Real.sqrt (a ^ 2 + b ^ 2), Real.sqrt_pos.mpr hsq_pos, 0, h0_mem, hsub⟩
      fun R ⟨hR, hex⟩ ↦ hge R hR hex)

/-- The eccentricity of `openRect2D a b` (`0 < a ≤ b`) is `√(a ^ 2 + b ^ 2) / a`. -/
theorem eccentricity_openRect2D {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    eccentricity (openRect2D a b) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
  rw [_root_.Convex.eccentricity_def, circumradius_openRect2D ha (lt_of_lt_of_le ha hab),
    inradius_openRect2D ha hab]

/-- Nontrivial blow-up example with limit `Set.univ`: dilating `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 2)` by `(k + 1)` converges locally in the Hausdorff sense to `Set.univ`. -/
theorem localHausdorffTendsto_blowup_ball_univ :
    LocalHausdorffTendsto (fun k : ℕ ↦
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (k + 1 : ℝ) • y) '' Metric.ball 0 1)
      Set.univ := by
  refine localHausdorffTendsto_univ_of_eventually_ball_subset fun x₀ r _ ↦ ?_
  have htop : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [htop.eventually (eventually_gt_atTop (‖x₀‖ + r))] with k hk y hy
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  refine ⟨(k + 1 : ℝ)⁻¹ • y, ?_, smul_inv_smul₀ hk_pos.ne' y⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  have hy_norm : ‖y‖ < ‖x₀‖ + r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_sub_norm_le y x₀]
  calc (k + 1 : ℝ)⁻¹ * ‖y‖ < (k + 1 : ℝ)⁻¹ * (k + 1 : ℝ) :=
        mul_lt_mul_of_pos_left (lt_trans hy_norm hk) (inv_pos.mpr hk_pos)
    _ = 1 := inv_mul_cancel₀ hk_pos.ne'

/-- Negative example for `Convex.LocalHausdorffTendsto`: the constant sequence `∅` does not
converge locally in the Hausdorff sense to `Set.univ` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_localHausdorffTendsto_empty_univ :
    ¬ LocalHausdorffTendsto
      (fun _ : ℕ ↦ (∅ : Set (EuclideanSpace ℝ (Fin 2)))) Set.univ := fun h ↦ by
  obtain ⟨_, ⟨_, hmem, _⟩⟩ := (h.eventually_nonempty (x := 0) (r := 1) one_pos
    ⟨0, Metric.mem_ball_self one_pos, trivial⟩).exists
  exact hmem

/-- Negative example for `Convex.LocalHausdorffTendsto` with nonempty sets: the constant unit ball
in `EuclideanSpace ℝ (Fin 2)` does not converge locally in the Hausdorff sense to `Set.univ`. -/
theorem not_localHausdorffTendsto_ball_univ :
    ¬ LocalHausdorffTendsto
      (fun _ : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ := fun h ↦ by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  have hp_norm : ‖p‖ = 3 := by
    have hsq : ‖p‖ ^ 2 = 3 ^ 2 := by rw [norm_sq_euclidean2]; simp [p]
    nlinarith [norm_nonneg p]
  obtain ⟨_, ⟨y, hy0, hyp⟩⟩ := (h.eventually_nonempty (x := p) (r := 1) one_pos
    ⟨p, Metric.mem_ball_self one_pos, trivial⟩).exists
  rw [Metric.mem_ball, dist_zero_right] at hy0
  rw [Metric.mem_ball, dist_eq_norm] at hyp
  have hsub := norm_sub_norm_le p y
  rw [norm_sub_rev] at hsub
  linarith

example :
    ∃ (φ : ℕ → ℕ) (H : Set (EuclideanSpace ℝ (Fin 2))),
      StrictMono φ ∧
      LocalHausdorffTendsto
        ((fun k : ℕ ↦ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / (k + 1 : ℝ))⁻¹ • (y - 0)) '' Metric.ball 0 1) ∘ φ) H := by
  obtain ⟨φ, H, hφ, hlim, _⟩ := exists_subseq_localHausdorffTendsto_blowup
    (n := 2) (by norm_num) (rbar := 1) (Rbar := 2) one_pos one_lt_two
    (Ω := fun _ ↦ Metric.ball 0 1) (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ convex_ball 0 1)
    (fun _ ↦ subset_rfl) (fun _ ↦ Metric.ball_subset_ball one_le_two)
    (x := fun _ ↦ 0) (fun _ ↦ Metric.mem_ball_self one_pos)
    (lam := fun k ↦ 1 / (k + 1 : ℝ)) (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨φ, H, hφ, hlim⟩

end RadiiAndExamples

end PaperLib.Geometry.Convex
