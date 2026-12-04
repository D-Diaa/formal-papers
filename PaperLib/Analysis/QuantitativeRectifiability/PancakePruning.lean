/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.DyadicDorronsoro
public import PaperLib.Analysis.QuantitativeRectifiability.GraphPatchTree

/-!
# Degenerate Pancake Bounds, Dyadic Cell Combinatorics, and Flat-Cell Pruning

This module establishes geometric and measure-theoretic ingredients for quantitative rectifiability
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. An unrestricted upper Ahlfors–David regularity bound at all positive radii
   (`IsADRegularSetWith.measure_inter_ball_le_all`).
2. Quantitative Hausdorff measure bounds for dyadic cubes approximated by affine maps with a
   degenerate direction (`degenerate_cube_measure_le`, `degenerate_cube_measure_le_of_le`) via
   orthogonal hyperplane quantization.
3. Dyadic cell combinatorics (`DyadicCell`), parametric cube dilations (`DyadicCell.dilate`),
   and maximal disjoint subcube extraction (`exists_isMaximalSubcube_of_subcube`,
   `pairwiseDisjoint_isMaximalSubcube`).
4. Uniform flatness approximation (`flatCell_approx`) and measure bounds for pruning degenerate
   flat subcubes (`measure_iUnion_degenerateFlatCell_le`, `prunedSubset_measure_lower`).

## Main definitions

* `PaperLib.Analysis.QuantitativeRectifiability.degenerateConst`: quantitative constant in the
  degenerate-cube Hausdorff measure bound.
* `PaperLib.Analysis.QuantitativeRectifiability.DyadicCell`,
  `PaperLib.Analysis.QuantitativeRectifiability.DyadicCell.dilate`,
  `PaperLib.Analysis.QuantitativeRectifiability.DyadicCell.subcube`: dyadic cells, parametric
  dilations, and subcube order.
* `PaperLib.Analysis.QuantitativeRectifiability.isMaximalSubcube`: maximal subcubes satisfying a
  predicate.
* `PaperLib.Analysis.QuantitativeRectifiability.isFlatCell`,
  `PaperLib.Analysis.QuantitativeRectifiability.isNonDegenerateCell`,
  `PaperLib.Analysis.QuantitativeRectifiability.isDegenerateFlatCell`,
  `PaperLib.Analysis.QuantitativeRectifiability.prunedSubset`: flat-cell predicates and pruning.

## Main results

* `PaperLib.Analysis.QuantitativeRectifiability.IsADRegularSetWith.measure_inter_ball_le_all`:
  unrestricted upper Ahlfors–David regularity bound at all centers and positive radii.
* `PaperLib.Analysis.QuantitativeRectifiability.degenerate_cube_measure_le`,
  `PaperLib.Analysis.QuantitativeRectifiability.degenerate_cube_measure_le_of_le`:
  degenerate-cube `H^n` measure bounds.
* `PaperLib.Analysis.QuantitativeRectifiability.flatCell_approx`: quantitative affine and slope
  approximation on flat dyadic cells.
* `PaperLib.Analysis.QuantitativeRectifiability.measure_iUnion_degenerateFlatCell_le`,
  `PaperLib.Analysis.QuantitativeRectifiability.prunedSubset_measure_lower`: measure bounds for
  the union of degenerate flat subcubes and the pruned subset.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter

namespace PaperLib.Analysis.QuantitativeRectifiability

section ADRUpperAll

/-- Dimension-dependent constant for the unrestricted ADR upper ball bound. -/
def adrAllScaleFactor (n : ℕ) : ℝ :=
  ((4 * (n : ℝ) + 5) ^ (n + 1)) * (2 : ℝ) ^ n

lemma adrAllScaleFactor_pos (n : ℕ) : 0 < adrAllScaleFactor n := by
  unfold adrAllScaleFactor
  positivity

private lemma IsADRegularSetWith.measure_le_of_ediam_ne_top {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (hfin : Metric.ediam E ≠ ⊤) :
    μH[n] E ≤
      ENNReal.ofReal (((4 * (n : ℝ) + 5) ^ (n + 1)) * C * ((Metric.ediam E).toReal) ^ n) := by
  obtain ⟨x₀, hx₀⟩ := hE.nonempty
  have hdiam_pos : 0 < Metric.ediam E := hE.ediam_pos hn
  let D : ℝ := (Metric.ediam E).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hfin
  have hD_eq : ENNReal.ofReal D = Metric.ediam E := ENNReal.ofReal_toReal hfin
  let N : ℕ := 4 * (n + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let step : ℝ := 2 * D / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (by positivity) hN_pos
  let box : (Fin (n + 1) → Fin (N + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun a ↦ {y | ∀ i : Fin (n + 1),
      x₀ i - D + (a i : ℝ) * step ≤ y i ∧ y i ≤ x₀ i - D + ((a i : ℝ) + 1) * step}
  have hcov : E ⊆ ⋃ a : Fin (n + 1) → Fin (N + 1), E ∩ box a := by
    intro y hy
    have hdist : dist y x₀ ≤ D := by
      have hed : edist y x₀ ≤ ENNReal.ofReal D := by
        rw [hD_eq]
        exact Metric.edist_le_ediam_of_mem hy hx₀
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hed
    have hcoord : ∀ i : Fin (n + 1), |y i - x₀ i| ≤ D := by
      intro i
      have hi : ‖(y - x₀) i‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) i
      simpa [dist_eq_norm, Real.norm_eq_abs] using hi.trans hdist
    let a : Fin (n + 1) → Fin (N + 1) := fun i ↦
      ⟨Nat.floor ((y i - (x₀ i - D)) / step), by
        have hhi : (y i - (x₀ i - D)) / step ≤ (N : ℝ) := by
          have h1 : y i - (x₀ i - D) ≤ 2 * D := by linarith [(abs_le.mp (hcoord i)).2]
          rw [div_le_iff₀ hstep_pos]
          have h2 : (N : ℝ) * step = 2 * D := by
            simp only [step]
            field_simp [hN_pos.ne']
          linarith
        exact Nat.lt_succ_of_le (Nat.floor_le_of_le hhi)⟩
    refine Set.mem_iUnion.mpr ⟨a, hy, fun i ↦ ?_⟩
    have hnonneg : 0 ≤ (y i - (x₀ i - D)) / step := by
      have h1 : 0 ≤ y i - (x₀ i - D) := by linarith [(abs_le.mp (hcoord i)).1]
      exact div_nonneg h1 hstep_pos.le
    have hfl_le : ((Nat.floor ((y i - (x₀ i - D)) / step) : ℕ) : ℝ) ≤
        (y i - (x₀ i - D)) / step := Nat.floor_le hnonneg
    have hlt_fl : (y i - (x₀ i - D)) / step <
        ((Nat.floor ((y i - (x₀ i - D)) / step) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul1 : (a i : ℝ) * step ≤ y i - (x₀ i - D) :=
      (le_div_iff₀ hstep_pos).mp hfl_le
    have hmul2 : y i - (x₀ i - D) < ((a i : ℝ) + 1) * step :=
      (div_lt_iff₀ hstep_pos).mp hlt_fl
    exact ⟨by linarith, by linarith⟩
  have hbox_le : ∀ a : Fin (n + 1) → Fin (N + 1),
      μH[n] (E ∩ box a) ≤ ENNReal.ofReal (C * D ^ n) := by
    intro a
    by_cases hne : (E ∩ box a).Nonempty
    · obtain ⟨z, hzE, hzbox⟩ := hne
      have hsub : E ∩ box a ⊆ E ∩ Metric.ball z D := by
        rintro y ⟨hyE, hybox⟩
        refine ⟨hyE, Metric.mem_ball.mpr ?_⟩
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin (n + 1), ‖(y - z) i‖ ^ 2 ≤ ((n : ℝ) + 1) * step ^ 2 := by
          calc ∑ i : Fin (n + 1), ‖(y - z) i‖ ^ 2
              ≤ ∑ _i : Fin (n + 1), step ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 := hybox i
                have h2 := hzbox i
                have habs : |y i - z i| ≤ step := abs_le.mpr ⟨by linarith, by linarith⟩
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = ((n : ℝ) + 1) * step ^ 2 := by simp
        have hsq_lt : ((n : ℝ) + 1) * step ^ 2 < D ^ 2 := by
          have hN_eq : (N : ℝ) = 4 * ((n : ℝ) + 1) := by simp [N]
          have hstep_eq : step = D / (2 * ((n : ℝ) + 1)) := by
            simp only [step, hN_eq]
            have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne1]
            ring
          rw [hstep_eq, div_pow]
          have hden : (0 : ℝ) < (2 * ((n : ℝ) + 1)) ^ 2 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          rw [mul_comm (D ^ 2)]
          exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hD_pos)
        calc √(∑ i : Fin (n + 1), ‖(y - z) i‖ ^ 2)
            ≤ √(((n : ℝ) + 1) * step ^ 2) := Real.sqrt_le_sqrt hsum
          _ < √(D ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
          _ = D := Real.sqrt_sq hD_pos.le
      exact (measure_mono hsub).trans (hE.upper_bound hzE hD_pos hD_eq.le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact bot_le
  have hcard :
      (Fintype.card (Fin (n + 1) → Fin (N + 1)) : ℝ) = (4 * (n : ℝ) + 5) ^ (n + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, N]
    congr 1
    ring
  calc μH[n] E
      ≤ μH[n] (⋃ a : Fin (n + 1) → Fin (N + 1), E ∩ box a) := measure_mono hcov
    _ ≤ ∑ a : Fin (n + 1) → Fin (N + 1), μH[n] (E ∩ box a) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin (n + 1) → Fin (N + 1), ENNReal.ofReal (C * D ^ n) :=
        Finset.sum_le_sum fun a _ ↦ hbox_le a
    _ = ENNReal.ofReal (((4 * (n : ℝ) + 5) ^ (n + 1)) * C * D ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Unrestricted upper Ahlfors–David regularity bound for all centers `x` (not necessarily in `E`)
and all positive radii `r > 0`, without any upper bound on `r` relative to `Metric.ediam E`. -/
theorem IsADRegularSetWith.measure_inter_ball_le_all {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (x : EuclideanSpace ℝ (Fin (n + 1)))
    {r : ℝ} (hr : 0 < r) :
    μH[n] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (adrAllScaleFactor n * C * r ^ n) := by
  by_cases hne : (E ∩ Metric.ball x r).Nonempty
  · obtain ⟨y, hyE, hyx⟩ := hne
    have hsub : E ∩ Metric.ball x r ⊆ E ∩ Metric.ball y (2 * r) := by
      rintro z ⟨hzE, hzx⟩
      refine ⟨hzE, Metric.mem_ball.mpr ?_⟩
      have h1 : dist z x < r := Metric.mem_ball.mp hzx
      have h2 : dist y x < r := Metric.mem_ball.mp hyx
      linarith [dist_triangle_right z y x]
    have hC_pos : 0 < C := hE.pos_constant
    by_cases hdiam : ENNReal.ofReal (2 * r) ≤ Metric.ediam E
    · have h1 : μH[n] (E ∩ Metric.ball y (2 * r)) ≤ ENNReal.ofReal (C * (2 * r) ^ n) :=
        hE.upper_bound hyE (by positivity) hdiam
      have hge1 : (1 : ℝ) ≤ (4 * (n : ℝ) + 5) ^ (n + 1) := one_le_pow₀ (by linarith)
      have hle : C * (2 * r) ^ n ≤ adrAllScaleFactor n * C * r ^ n := by
        unfold adrAllScaleFactor
        rw [mul_pow]
        have hpos : 0 ≤ (2 : ℝ) ^ n * C * r ^ n := by positivity
        nlinarith
      exact (measure_mono hsub).trans (h1.trans (ENNReal.ofReal_le_ofReal hle))
    · push Not at hdiam
      have hfin : Metric.ediam E ≠ ⊤ := ne_of_lt (hdiam.trans ENNReal.ofReal_lt_top)
      have hD_le : (Metric.ediam E).toReal ≤ 2 * r := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiam.le
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      have h1 := IsADRegularSetWith.measure_le_of_ediam_ne_top hn hE hfin
      have hle : ((4 * (n : ℝ) + 5) ^ (n + 1)) * C * ((Metric.ediam E).toReal) ^ n ≤
          adrAllScaleFactor n * C * r ^ n := by
        unfold adrAllScaleFactor
        have hpow : ((Metric.ediam E).toReal) ^ n ≤ (2 * r) ^ n :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hD_le n
        calc ((4 * (n : ℝ) + 5) ^ (n + 1)) * C * ((Metric.ediam E).toReal) ^ n
            ≤ ((4 * (n : ℝ) + 5) ^ (n + 1)) * C * (2 * r) ^ n :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((4 * (n : ℝ) + 5) ^ (n + 1)) * (2 : ℝ) ^ n * C * r ^ n := by rw [mul_pow]; ring
      exact ((measure_mono Set.inter_subset_left).trans h1).trans (ENNReal.ofReal_le_ofReal hle)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

end ADRUpperAll

section DegeneratePancake

/-- Dimension- and slope-dependent constant in the degenerate-cube pancake `H^n` bound. -/
def degenerateConst (n : ℕ) (L : ℝ) : ℝ :=
  adrAllScaleFactor n * (4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n

lemma degenerateConst_pos {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
    0 < degenerateConst n L := by
  unfold degenerateConst
  have h1 := adrAllScaleFactor_pos n
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma degenerateConst_mono {n : ℕ} {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (h : L₁ ≤ L₂) :
    degenerateConst n L₁ ≤ degenerateConst n L₂ := by
  unfold degenerateConst
  have hadr : 0 ≤ adrAllScaleFactor n := (adrAllScaleFactor_pos n).le
  have hpow : (4 * L₁ * (n : ℝ) ^ 2) ^ (n - 1) ≤ (4 * L₂ * (n : ℝ) ^ 2) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) (by gcongr) (n - 1)
  gcongr

/-- If `g` is `σ s`-approximated on a dyadic cube `Q` of side `s` by an affine map whose linear
part `M` has `‖M v‖ ≤ L * ‖v‖` and `‖M v₀‖ ≤ σ` for some unit `v₀`, then `E ∩ g(Q)` has
`H^n`-measure at most `degenerateConst n (max L σ) * C * σ * s^n`. -/
theorem degenerate_cube_measure_le {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {j : ℕ} {k : Fin n → ℤ} {σ L : ℝ} (hσ_pos : 0 < σ) (hL : 0 < L)
    (hM_op : ∀ v, ‖M v‖ ≤ L * ‖v‖)
    (happrox : ∀ u ∈ dyadicCube n j k,
      ‖g (WithLp.toLp 2 u) -
        (y₀ + M (WithLp.toLp 2 u - WithLp.toLp 2 (dyadicCenter n j k)))‖ ≤
        σ * dyadicScale j)
    (hdeg : ∃ v₀ : EuclideanSpace ℝ (Fin n), ‖v₀‖ = 1 ∧ ‖M v₀‖ ≤ σ) :
    μH[n] (E ∩ g '' (WithLp.toLp 2 '' dyadicCube n j k)) ≤
      ENNReal.ofReal (degenerateConst n (max L σ) * C * σ * (dyadicScale j) ^ n) := by
  obtain ⟨v₀, hv₀_norm, hMv₀⟩ := hdeg
  let s : ℝ := dyadicScale j
  have hs_pos : 0 < s := dyadicScale_pos j
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < C := hE.pos_constant
  let rad : ℝ := 4 * (n : ℝ) * σ * s
  have hrad_pos : 0 < rad := by positivity
  by_cases hσL : σ ≤ L
  · rw [max_eq_left hσL]
    have hv₀_ne : v₀ ≠ 0 := by intro h; simp [h] at hv₀_norm
    let L0 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {v₀}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := L0ᗮ
    have hL0_rank : Module.finrank ℝ L0 = 1 := finrank_span_singleton hv₀_ne
    have hW_rank : Module.finrank ℝ W = n - 1 := by
      have hsum : Module.finrank ℝ L0 + Module.finrank ℝ W =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := L0.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hL0_rank] at hsum
      omega
    let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hW_rank)
    let K : ℕ := Nat.ceil (2 * L * (n : ℝ) ^ 2 / σ)
    have h2_le : (2 : ℝ) ≤ 2 * L * (n : ℝ) ^ 2 / σ := by
      have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [le_div_iff₀ hσ_pos]
      nlinarith
    have hK_ge : 2 * L * (n : ℝ) ^ 2 / σ ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
    let step : ℝ := 2 * (n : ℝ) * s / (K : ℝ)
    have hstep_pos : 0 < step := by positivity
    have hstep_le : step ≤ σ * s / (L * (n : ℝ)) := by
      have h1 : 2 * L * (n : ℝ) ^ 2 ≤ (K : ℝ) * σ := (div_le_iff₀ hσ_pos).mp hK_ge
      simp only [step]
      rw [div_le_div_iff₀ hK_pos (by positivity)]
      nlinarith
    let gridVec : (Fin (n - 1) → Fin (K + 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
      fun a ↦ WithLp.toLp 2 fun i ↦ -(n : ℝ) * s + (a i : ℝ) * step
    let center : (Fin (n - 1) → Fin (K + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun a ↦ y₀ + M (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))
    have hcov : g '' (WithLp.toLp 2 '' dyadicCube n j k) ⊆
        ⋃ a : Fin (n - 1) → Fin (K + 1), Metric.ball (center a) rad := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 u - WithLp.toLp 2 (dyadicCenter n j k)
      have hw_norm : ‖w‖ ≤ (n : ℝ) * s := by
        have h1 := dyadicCube_dist_center_le hu
        have hsq : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        change ‖w‖ ≤ (1 / 2 : ℝ) * Real.sqrt n * s at h1
        nlinarith
      let t : ℝ := ⟪v₀, w⟫
      let wp : EuclideanSpace ℝ (Fin n) := w - t • v₀
      have hwp_mem : wp ∈ W := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hv₀_norm, one_pow, mul_one, sub_self, mul_zero]
      have ht_le : |t| ≤ (n : ℝ) * s := by
        calc |t| = ‖⟪v₀, w⟫‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖v₀‖ * ‖w‖ := norm_inner_le_norm v₀ w
          _ = ‖w‖ := by rw [hv₀_norm, one_mul]
          _ ≤ (n : ℝ) * s := hw_norm
      have hwp_norm : ‖wp‖ ≤ (n : ℝ) * s := by
        have horth : ⟪t • v₀, wp⟫ = 0 := by
          have h1 := Submodule.inner_left_of_mem_orthogonal
            (Submodule.smul_mem L0 t (Submodule.subset_span (Set.mem_singleton v₀))) hwp_mem
          simpa [real_inner_comm] using h1
        have hpyth : ‖w‖ ^ 2 = ‖t • v₀‖ ^ 2 + ‖wp‖ ^ 2 := by
          have hw_eq : w = t • v₀ + wp := by simp [wp]
          conv_lhs => rw [hw_eq]
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
        have hsq : ‖wp‖ ^ 2 ≤ ((n : ℝ) * s) ^ 2 := by
          nlinarith [sq_nonneg ‖t • v₀‖, pow_le_pow_left₀ (norm_nonneg w) hw_norm 2]
        exact (sq_le_sq₀ (norm_nonneg wp) (by positivity)).mp hsq
      let coords : EuclideanSpace ℝ (Fin (n - 1)) := bW.repr ⟨wp, hwp_mem⟩
      have hcoords_norm : ‖coords‖ = ‖wp‖ := by simp [coords]
      have hcoords_i : ∀ i : Fin (n - 1), |coords i| ≤ (n : ℝ) * s := fun i ↦ by
        have hi : ‖coords i‖ ≤ ‖coords‖ := PiLp.norm_apply_le coords i
        rw [Real.norm_eq_abs, hcoords_norm] at hi
        exact hi.trans hwp_norm
      let a : Fin (n - 1) → Fin (K + 1) := fun i ↦
        ⟨Nat.floor ((coords i + (n : ℝ) * s) / step), by
          have hhi : (coords i + (n : ℝ) * s) / step ≤ (K : ℝ) := by
            have h1 : coords i + (n : ℝ) * s ≤ 2 * (n : ℝ) * s := by
              linarith [(abs_le.mp (hcoords_i i)).2]
            rw [div_le_iff₀ hstep_pos]
            have h2 : (K : ℝ) * step = 2 * (n : ℝ) * s := by
              simp only [step]
              field_simp [hK_pos.ne']
            linarith
          exact Nat.lt_succ_of_le (Nat.floor_le_of_le hhi)⟩
      refine Set.mem_iUnion.mpr ⟨a, Metric.mem_ball.mpr ?_⟩
      have hdiff_coord : ∀ i : Fin (n - 1), |coords i - gridVec a i| ≤ step := by
        intro i
        have hnonneg : 0 ≤ (coords i + (n : ℝ) * s) / step := by
          have h1 : 0 ≤ coords i + (n : ℝ) * s := by linarith [(abs_le.mp (hcoords_i i)).1]
          exact div_nonneg h1 hstep_pos.le
        have hfl_le : ((Nat.floor ((coords i + (n : ℝ) * s) / step) : ℕ) : ℝ) ≤
            (coords i + (n : ℝ) * s) / step := Nat.floor_le hnonneg
        have hlt_fl : (coords i + (n : ℝ) * s) / step <
            ((Nat.floor ((coords i + (n : ℝ) * s) / step) : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hmul1 : (a i : ℝ) * step ≤ coords i + (n : ℝ) * s :=
          (le_div_iff₀ hstep_pos).mp hfl_le
        have hmul2 : coords i + (n : ℝ) * s < ((a i : ℝ) + 1) * step :=
          (div_lt_iff₀ hstep_pos).mp hlt_fl
        simp only [gridVec]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist_coords : ‖coords - gridVec a‖ ≤ (n : ℝ) * step := by
        rw [EuclideanSpace.norm_eq]
        have hsum :
            ∑ i : Fin (n - 1), ‖(coords - gridVec a) i‖ ^ 2 ≤ ((n : ℝ) * step) ^ 2 := by
          calc ∑ i : Fin (n - 1), ‖(coords - gridVec a) i‖ ^ 2
              ≤ ∑ _i : Fin (n - 1), step ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord i) 2
            _ = ((n - 1 : ℕ) : ℝ) * step ^ 2 := by simp
            _ ≤ (n : ℝ) ^ 2 * step ^ 2 := by
                have hle1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
                  have : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
                  have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
                  nlinarith
                exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg step)
            _ = ((n : ℝ) * step) ^ 2 := by ring
        calc √(∑ i : Fin (n - 1), ‖(coords - gridVec a) i‖ ^ 2)
            ≤ √(((n : ℝ) * step) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = (n : ℝ) * step := Real.sqrt_sq (by positivity)
      have hwp_p : ‖wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))‖ ≤
          σ * s / L := by
        have h1 : wp = (bW.repr.symm coords : EuclideanSpace ℝ (Fin n)) := by simp [coords]
        have h2 : ‖wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))‖ =
            ‖coords - gridVec a‖ := by
          rw [h1, ← Submodule.coe_sub, ← map_sub]
          exact bW.repr.symm.norm_map (coords - gridVec a)
        rw [h2]
        calc ‖coords - gridVec a‖
            ≤ (n : ℝ) * step := hdist_coords
          _ ≤ (n : ℝ) * (σ * s / (L * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep_le (by positivity)
          _ = σ * s / L := by field_simp [hL.ne', show (n : ℝ) ≠ 0 by positivity]
      have hMwp :
          ‖M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n)))‖ ≤ σ * s := by
        calc ‖M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n)))‖
            ≤ L * ‖wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))‖ := hM_op _
          _ ≤ L * (σ * s / L) := mul_le_mul_of_nonneg_left hwp_p hL.le
          _ = σ * s := by field_simp [hL.ne']
      have hMtv : ‖M (t • v₀)‖ ≤ (n : ℝ) * σ * s := by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖M v₀‖ ≤ ((n : ℝ) * s) * σ :=
              mul_le_mul ht_le hMv₀ (norm_nonneg _) (by positivity)
          _ = (n : ℝ) * σ * s := by ring
      have hdecomp : g (WithLp.toLp 2 u) - center a =
          (g (WithLp.toLp 2 u) - (y₀ + M w)) + M (t • v₀) +
            M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))) := by
        have hw_split : w = t • v₀ + wp := by simp [wp]
        have hMw : M w = M (t • v₀) + M wp := by rw [hw_split, map_add]
        have hMsub : M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n))) =
            M wp - M (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n)) := map_sub M _ _
        simp only [center]
        rw [hMw, hMsub]
        abel
      rw [dist_eq_norm, hdecomp]
      calc ‖(g (WithLp.toLp 2 u) - (y₀ + M w)) + M (t • v₀) +
              M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n)))‖
          ≤ ‖g (WithLp.toLp 2 u) - (y₀ + M w)‖ + ‖M (t • v₀)‖ +
              ‖M (wp - (bW.repr.symm (gridVec a) : EuclideanSpace ℝ (Fin n)))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ σ * s + (n : ℝ) * σ * s + σ * s :=
            add_le_add (add_le_add (happrox u hu) hMtv) hMwp
        _ = ((n : ℝ) + 2) * (σ * s) := by ring
        _ < 4 * (n : ℝ) * (σ * s) := by nlinarith [mul_pos hσ_pos hs_pos]
        _ = rad := by simp [rad]; ring
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 4 * L * (n : ℝ) ^ 2 / σ := by
      have hlt : (K : ℝ) < 2 * L * (n : ℝ) ^ 2 / σ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hsum :
          2 * L * (n : ℝ) ^ 2 / σ + 2 * L * (n : ℝ) ^ 2 / σ = 4 * L * (n : ℝ) ^ 2 / σ := by
        ring
      push_cast
      linarith
    have hcard_le : (Fintype.card (Fin (n - 1) → Fin (K + 1)) : ℝ) ≤
        (4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hK1_le (n - 1)
    have hσ_pow : (4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) * rad ^ n =
        (4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n := by
      have hσ_cancel : (σ ^ (n - 1))⁻¹ * σ ^ n = σ := by
        have hpow : σ ^ n = σ ^ (n - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hσ_pos.ne'), one_mul]
      calc (4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) * (4 * (n : ℝ) * σ * s) ^ n
          = ((4 * L * (n : ℝ) ^ 2) ^ (n - 1) / σ ^ (n - 1)) *
              ((4 * (n : ℝ)) ^ n * σ ^ n * s ^ n) := by
            rw [div_pow, mul_pow (4 * (n : ℝ) * σ) s, mul_pow (4 * (n : ℝ)) σ]
        _ = (4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n *
              ((σ ^ (n - 1))⁻¹ * σ ^ n) * s ^ n := by
            rw [div_eq_mul_inv]; ring
        _ = (4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n := by rw [hσ_cancel]
    calc μH[n] (E ∩ g '' (WithLp.toLp 2 '' dyadicCube n j k))
        ≤ μH[n] (⋃ a : Fin (n - 1) → Fin (K + 1), E ∩ Metric.ball (center a) rad) := by
          refine measure_mono fun y ⟨hyE, hyg⟩ ↦ ?_
          rcases Set.mem_iUnion.mp (hcov hyg) with ⟨a, ha⟩
          exact Set.mem_iUnion.mpr ⟨a, hyE, ha⟩
      _ ≤ ∑ a : Fin (n - 1) → Fin (K + 1), μH[n] (E ∩ Metric.ball (center a) rad) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : Fin (n - 1) → Fin (K + 1),
            ENNReal.ofReal (adrAllScaleFactor n * C * rad ^ n) :=
          Finset.sum_le_sum fun a _ ↦
            IsADRegularSetWith.measure_inter_ball_le_all hn hE (center a) hrad_pos
      _ = ENNReal.ofReal ((Fintype.card (Fin (n - 1) → Fin (K + 1)) : ℝ) *
            (adrAllScaleFactor n * C * rad ^ n)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (degenerateConst n L * C * σ * s ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (Fintype.card (Fin (n - 1) → Fin (K + 1)) : ℝ) *
              (adrAllScaleFactor n * C * rad ^ n) ≤
              (4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) * (adrAllScaleFactor n * C * rad ^ n) :=
            mul_le_mul_of_nonneg_right hcard_le (by have := adrAllScaleFactor_pos n; positivity)
          refine h1.trans_eq ?_
          unfold degenerateConst
          calc (4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) * (adrAllScaleFactor n * C * rad ^ n)
              = adrAllScaleFactor n * C * ((4 * L * (n : ℝ) ^ 2 / σ) ^ (n - 1) * rad ^ n) := by
                ring
            _ = adrAllScaleFactor n * C *
                ((4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n) := by
                rw [hσ_pow]
            _ = adrAllScaleFactor n * (4 * L * (n : ℝ) ^ 2) ^ (n - 1) * (4 * (n : ℝ)) ^ n * C *
                σ * s ^ n := by ring
  · have hLσ : L < σ := lt_of_not_ge hσL
    rw [max_eq_right hLσ.le]
    have hcov : g '' (WithLp.toLp 2 '' dyadicCube n j k) ⊆ Metric.ball y₀ rad := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 u - WithLp.toLp 2 (dyadicCenter n j k)
      have hw_norm : ‖w‖ ≤ (n : ℝ) * s := by
        have h1 := dyadicCube_dist_center_le hu
        have hsq : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        change ‖w‖ ≤ (1 / 2 : ℝ) * Real.sqrt n * s at h1
        nlinarith
      have hMw : ‖M w‖ ≤ σ * ((n : ℝ) * s) :=
        (hM_op w).trans (mul_le_mul hLσ.le hw_norm (norm_nonneg w) hσ_pos.le)
      have hsplit : g (WithLp.toLp 2 u) - y₀ = (g (WithLp.toLp 2 u) - (y₀ + M w)) + M w := by
        abel
      rw [hsplit]
      calc ‖(g (WithLp.toLp 2 u) - (y₀ + M w)) + M w‖
          ≤ ‖g (WithLp.toLp 2 u) - (y₀ + M w)‖ + ‖M w‖ := norm_add_le _ _
        _ ≤ σ * s + σ * ((n : ℝ) * s) := add_le_add (happrox u hu) hMw
        _ = ((n : ℝ) + 1) * (σ * s) := by ring
        _ < 4 * (n : ℝ) * (σ * s) := by nlinarith [mul_pos hσ_pos hs_pos]
        _ = rad := by simp [rad]; ring
    have hsub : E ∩ g '' (WithLp.toLp 2 '' dyadicCube n j k) ⊆ E ∩ Metric.ball y₀ rad :=
      Set.inter_subset_inter_right E hcov
    refine (measure_mono hsub).trans
      ((IsADRegularSetWith.measure_inter_ball_le_all hn hE y₀ hrad_pos).trans
        (ENNReal.ofReal_le_ofReal ?_))
    have hge1 : (1 : ℝ) ≤ (4 * (n : ℝ) ^ 2) ^ (n - 1) := one_le_pow₀ (by nlinarith)
    have hpow_rad : rad ^ n = σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n := by
      have hσn : σ ^ n = σ ^ (n - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hn]
      calc (4 * (n : ℝ) * σ * s) ^ n
          = (4 * (n : ℝ)) ^ n * σ ^ n * s ^ n := by
            rw [mul_pow (4 * (n : ℝ) * σ) s, mul_pow (4 * (n : ℝ)) σ]
        _ = σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n := by rw [hσn]; ring
    have hdeg_eq : degenerateConst n σ * C * σ * s ^ n =
        adrAllScaleFactor n * C *
          ((4 * (n : ℝ) ^ 2) ^ (n - 1) * (σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n)) := by
      unfold degenerateConst
      rw [mul_assoc 4 σ ((n : ℝ) ^ 2), mul_comm σ ((n : ℝ) ^ 2), ← mul_assoc 4 ((n : ℝ) ^ 2) σ,
        mul_pow (4 * (n : ℝ) ^ 2) σ]
      ring
    rw [hpow_rad, hdeg_eq]
    have hadr_nn : 0 ≤ adrAllScaleFactor n := (adrAllScaleFactor_pos n).le
    have hpos_tail : 0 ≤ σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n := by positivity
    have hle_tail : σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n ≤
        (4 * (n : ℝ) ^ 2) ^ (n - 1) * (σ ^ (n - 1) * (4 * (n : ℝ)) ^ n * σ * s ^ n) := by
      simpa using mul_le_mul_of_nonneg_right hge1 hpos_tail
    exact mul_le_mul_of_nonneg_left hle_tail (mul_nonneg hadr_nn hC_pos.le)

/-- Specialization of `degenerate_cube_measure_le` when `σ ≤ L`. -/
theorem degenerate_cube_measure_le_of_le {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {j : ℕ} {k : Fin n → ℤ} {σ L : ℝ} (hσ_pos : 0 < σ) (hσL : σ ≤ L)
    (hM_op : ∀ v, ‖M v‖ ≤ L * ‖v‖)
    (happrox : ∀ u ∈ dyadicCube n j k,
      ‖g (WithLp.toLp 2 u) -
        (y₀ + M (WithLp.toLp 2 u - WithLp.toLp 2 (dyadicCenter n j k)))‖ ≤
        σ * dyadicScale j)
    (hdeg : ∃ v₀ : EuclideanSpace ℝ (Fin n), ‖v₀‖ = 1 ∧ ‖M v₀‖ ≤ σ) :
    μH[n] (E ∩ g '' (WithLp.toLp 2 '' dyadicCube n j k)) ≤
      ENNReal.ofReal (degenerateConst n L * C * σ * (dyadicScale j) ^ n) := by
  have hL : 0 < L := lt_of_lt_of_le hσ_pos hσL
  simpa [max_eq_left hσL] using
    degenerate_cube_measure_le hn hE hσ_pos hL hM_op happrox hdeg

end DegeneratePancake

section DyadicCellCombinatorics

/-- A dyadic cell in `ℝ^n`, identified by its generation `gen : ℕ` and lattice index `idx`. -/
@[ext]
structure DyadicCell (n : ℕ) where
  /-- Dyadic generation `j`, corresponding to side length `2 ^ (-j)`. -/
  gen : ℕ
  /-- Integer lattice coordinates `k : Fin n → ℤ`. -/
  idx : Fin n → ℤ
  deriving DecidableEq

/-- Countability of `DyadicCell n` via equivalence with `ℕ × (Fin n → ℤ)`. -/
instance instCountableDyadicCell (n : ℕ) : Countable (DyadicCell n) :=
  Countable.of_equiv (ℕ × (Fin n → ℤ))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun Q ↦ (Q.gen, Q.idx)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

variable {n : ℕ}

/-- The half-open cube associated to a dyadic cell. -/
@[expose]
def DyadicCell.cube (Q : DyadicCell n) : Set (Fin n → ℝ) :=
  dyadicCube n Q.gen Q.idx

/-- The side length `2 ^ (-Q.gen)` of a dyadic cell. -/
@[expose]
def DyadicCell.scale (Q : DyadicCell n) : ℝ :=
  dyadicScale Q.gen

/-- The center point of a dyadic cell. -/
@[expose]
def DyadicCell.center (Q : DyadicCell n) : Fin n → ℝ :=
  dyadicCenter n Q.gen Q.idx

/-- The `c`-dilate of a dyadic cell, extending `(c - 1) / 2` side lengths in each coordinate
direction around `Q.cube`. -/
@[expose]
def DyadicCell.dilate (Q : DyadicCell n) (c : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun m ↦
    Set.Ico (((Q.idx m : ℝ) - (c - 1) / 2) * Q.scale)
      (((Q.idx m : ℝ) + (c + 1) / 2) * Q.scale)

/-- The parent dyadic cell (meaningful when `1 ≤ Q.gen`). -/
@[expose]
def DyadicCell.parent (Q : DyadicCell n) : DyadicCell n :=
  ⟨Q.gen - 1, dyadicParent Q.idx⟩

/-- The `d`-th ancestor dyadic cell (meaningful when `d ≤ Q.gen`). -/
@[expose]
def DyadicCell.ancestor (Q : DyadicCell n) (d : ℕ) : DyadicCell n :=
  ⟨Q.gen - d, dyadicParent^[d] Q.idx⟩

/-- Subcube relation between dyadic cells: `R` is a dyadic subcube of `Q`. -/
@[expose]
def DyadicCell.subcube (R Q : DyadicCell n) : Prop :=
  Q.gen ≤ R.gen ∧ R.cube ⊆ Q.cube

lemma DyadicCell.cube_def (Q : DyadicCell n) : Q.cube = dyadicCube n Q.gen Q.idx := by rfl

lemma DyadicCell.scale_def (Q : DyadicCell n) : Q.scale = dyadicScale Q.gen := by rfl

lemma DyadicCell.center_def (Q : DyadicCell n) : Q.center = dyadicCenter n Q.gen Q.idx := by rfl

lemma DyadicCell.dilate_def (Q : DyadicCell n) (c : ℝ) :
    Q.dilate c = Set.univ.pi fun m ↦
      Set.Ico (((Q.idx m : ℝ) - (c - 1) / 2) * Q.scale)
        (((Q.idx m : ℝ) + (c + 1) / 2) * Q.scale) := by rfl

@[simp]
lemma DyadicCell.parent_gen (Q : DyadicCell n) : Q.parent.gen = Q.gen - 1 := rfl

@[simp]
lemma DyadicCell.ancestor_gen (Q : DyadicCell n) (d : ℕ) : (Q.ancestor d).gen = Q.gen - d := rfl

@[simp]
lemma DyadicCell.ancestor_zero (Q : DyadicCell n) : Q.ancestor 0 = Q := rfl

@[simp]
lemma DyadicCell.subcube_refl (Q : DyadicCell n) : Q.subcube Q :=
  ⟨le_rfl, Subset.rfl⟩

lemma DyadicCell.scale_pos (Q : DyadicCell n) : 0 < Q.scale :=
  dyadicScale_pos Q.gen

lemma DyadicCell.center_mem (Q : DyadicCell n) : Q.center ∈ Q.cube :=
  dyadicCenter_mem_dyadicCube n Q.gen Q.idx

lemma DyadicCell.mem_dilate_iff {Q : DyadicCell n} {c : ℝ} {u : Fin n → ℝ} :
    u ∈ Q.dilate c ↔
      ∀ m : Fin n, u m ∈ Set.Ico (((Q.idx m : ℝ) - (c - 1) / 2) * Q.scale)
        (((Q.idx m : ℝ) + (c + 1) / 2) * Q.scale) :=
  Set.mem_univ_pi

lemma DyadicCell.mem_dilate_center_iff {Q : DyadicCell n} {c : ℝ} {u : Fin n → ℝ} :
    u ∈ Q.dilate c ↔
      ∀ m : Fin n, u m ∈ Set.Ico (Q.center m - (c / 2) * Q.scale)
        (Q.center m + (c / 2) * Q.scale) := by
  rw [DyadicCell.mem_dilate_iff]
  refine forall_congr' fun m ↦ ?_
  simp only [Set.mem_Ico, DyadicCell.center_def, dyadicCenter_apply, DyadicCell.scale_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma DyadicCell.dilate_one (Q : DyadicCell n) : Q.dilate 1 = Q.cube := by
  ext u
  simp only [DyadicCell.mem_dilate_iff, DyadicCell.cube_def, mem_dyadicCube_iff,
    DyadicCell.scale_def]
  refine forall_congr' fun m ↦ ?_
  norm_num

lemma DyadicCell.dilate_eleven (Q : DyadicCell n) :
    Q.dilate 11 = dyadicDilate11 n Q.gen Q.idx := by
  ext u
  simp only [DyadicCell.mem_dilate_iff, mem_dyadicDilate11_iff, DyadicCell.scale_def]
  refine forall_congr' fun m ↦ ?_
  norm_num

lemma DyadicCell.cube_subset_dilate {Q : DyadicCell n} {c : ℝ} (hc : 1 ≤ c) :
    Q.cube ⊆ Q.dilate c := by
  intro u hu
  rw [DyadicCell.cube_def, mem_dyadicCube_iff] at hu
  rw [DyadicCell.mem_dilate_iff]
  intro m
  have hm := hu m
  have hs : 0 ≤ Q.scale := Q.scale_pos.le
  simp only [Set.mem_Ico, DyadicCell.scale_def] at hm ⊢
  constructor <;> nlinarith

lemma DyadicCell.dilate_mono_factor {Q : DyadicCell n} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    Q.dilate c₁ ⊆ Q.dilate c₂ := by
  intro u hu
  rw [DyadicCell.mem_dilate_iff] at hu ⊢
  intro m
  have hm := hu m
  have hs : 0 ≤ Q.scale := Q.scale_pos.le
  simp only [Set.mem_Ico] at hm ⊢
  constructor <;> nlinarith

lemma DyadicCell.subcube_trans {R S Q : DyadicCell n} (h1 : R.subcube S) (h2 : S.subcube Q) :
    R.subcube Q :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

lemma DyadicCell.eq_of_gen_eq_of_inter_nonempty {Q₁ Q₂ : DyadicCell n}
    (hgen : Q₁.gen = Q₂.gen) (hne : (Q₁.cube ∩ Q₂.cube).Nonempty) : Q₁ = Q₂ := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  have hi1 : dyadicIndex n Q₁.gen x = Q₁.idx := dyadicIndex_eq_of_mem hx₁
  have hi2 : dyadicIndex n Q₁.gen x = Q₂.idx := dyadicIndex_eq_of_mem (hgen ▸ hx₂)
  exact DyadicCell.ext hgen (hi1.symm.trans hi2)

lemma DyadicCell.subcube_antisymm {Q₁ Q₂ : DyadicCell n} (h1 : Q₁.subcube Q₂)
    (h2 : Q₂.subcube Q₁) : Q₁ = Q₂ :=
  DyadicCell.eq_of_gen_eq_of_inter_nonempty (le_antisymm h2.1 h1.1)
    ⟨Q₁.center, Q₁.center_mem, h1.2 Q₁.center_mem⟩

lemma DyadicCell.subcube_or_disjoint {Q₁ Q₂ : DyadicCell n} (hle : Q₁.gen ≤ Q₂.gen) :
    Q₂.subcube Q₁ ∨ Disjoint Q₂.cube Q₁.cube := by
  rcases dyadicCube_subset_or_disjoint (n := n) (k₁ := Q₁.idx) (k₂ := Q₂.idx) hle with
    hsub | hdisj
  · exact Or.inl ⟨hle, hsub⟩
  · exact Or.inr hdisj

lemma DyadicCell.subcube_ancestor {Q : DyadicCell n} {d : ℕ} (hd : d ≤ Q.gen) :
    Q.subcube (Q.ancestor d) := by
  refine ⟨Nat.sub_le Q.gen d, ?_⟩
  have hadd : Q.gen - d + d = Q.gen := Nat.sub_add_cancel hd
  have h1 := dyadicCube_subset_ancestor n (Q.gen - d) d Q.idx
  simpa [DyadicCell.cube, DyadicCell.ancestor, hadd] using h1

lemma DyadicCell.ancestor_subcube_ancestor {Q : DyadicCell n} {d₁ d₂ : ℕ}
    (h1 : d₁ ≤ d₂) (h2 : d₂ ≤ Q.gen) :
    (Q.ancestor d₁).subcube (Q.ancestor d₂) := by
  refine ⟨Nat.sub_le_sub_left h1 Q.gen, ?_⟩
  have hsub : (Q.gen - d₂) + (d₂ - d₁) = Q.gen - d₁ := by omega
  have hiter :
      dyadicParent^[d₂ - d₁] (dyadicParent^[d₁] Q.idx) = dyadicParent^[d₂] Q.idx := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1]
  have h := dyadicCube_subset_ancestor n (Q.gen - d₂) (d₂ - d₁) (dyadicParent^[d₁] Q.idx)
  simpa [DyadicCell.cube, DyadicCell.ancestor, hsub, hiter] using h

lemma DyadicCell.ancestor_eq_of_subcube {R Q : DyadicCell n} (h : R.subcube Q) :
    R.ancestor (R.gen - Q.gen) = Q := by
  have hsub := R.subcube_ancestor (Nat.sub_le R.gen Q.gen)
  have hgen : (R.ancestor (R.gen - Q.gen)).gen = Q.gen := by
    have := h.1
    simp only [DyadicCell.ancestor]
    omega
  exact DyadicCell.eq_of_gen_eq_of_inter_nonempty hgen
    ⟨R.center, hsub.2 R.center_mem, h.2 R.center_mem⟩

lemma DyadicCell.parent_eq_ancestor_one (Q : DyadicCell n) :
    Q.parent = Q.ancestor 1 := rfl

lemma DyadicCell.parent_scale {Q : DyadicCell n} (hQ : 1 ≤ Q.gen) :
    Q.parent.scale = 2 * Q.scale := by
  have hgen : Q.gen = (Q.gen - 1) + 1 := (Nat.sub_add_cancel hQ).symm
  simp only [DyadicCell.scale, DyadicCell.parent]
  conv_rhs => rw [hgen, dyadicScale_succ]
  ring

lemma DyadicCell.ancestor_succ_scale {Q : DyadicCell n} {d : ℕ} (hd : d + 1 ≤ Q.gen) :
    (Q.ancestor (d + 1)).scale = 2 * (Q.ancestor d).scale := by
  have hgen : Q.gen - d = (Q.gen - (d + 1)) + 1 := by omega
  simp only [DyadicCell.scale, DyadicCell.ancestor]
  conv_rhs => rw [hgen, dyadicScale_succ]
  ring

lemma DyadicCell.scale_le_of_subcube {R Q : DyadicCell n} (h : R.subcube Q) :
    R.scale ≤ Q.scale :=
  dyadicScale_anti h.1

lemma DyadicCell.dilate_mono_of_subcube {R Q : DyadicCell n} {c : ℝ}
    (hsub : R.subcube Q) (hc : 1 ≤ c) : R.dilate c ⊆ Q.dilate c := by
  intro u hu
  rw [DyadicCell.mem_dilate_iff] at hu ⊢
  intro m
  have hu_m := hu m
  have hR_cen := (mem_dyadicCube_iff.mp R.center_mem) m
  have hQ_cen := (mem_dyadicCube_iff.mp (hsub.2 R.center_mem)) m
  have hleft : (Q.idx m : ℝ) * Q.scale ≤ (R.idx m : ℝ) * R.scale := by
    simp only [DyadicCell.scale_def]
    let x : Fin n → ℝ := Function.update R.center m ((R.idx m : ℝ) * dyadicScale R.gen)
    have hxR : x ∈ R.cube := by
      rw [DyadicCell.cube_def, mem_dyadicCube_iff]
      intro l
      by_cases hl : l = m
      · subst hl
        simp only [x, Function.update_self, Set.mem_Ico]
        exact ⟨le_rfl, by linarith [dyadicScale_pos R.gen]⟩
      · simpa [x, hl] using (mem_dyadicCube_iff.mp R.center_mem) l
    have hxQ := (mem_dyadicCube_iff.mp (hsub.2 hxR)) m
    simpa [x, Function.update_self] using hxQ.1
  have hright : ((R.idx m : ℝ) + 1) * R.scale ≤ ((Q.idx m : ℝ) + 1) * Q.scale := by
    simp only [DyadicCell.scale_def]
    by_contra hlt
    push Not at hlt
    have hlow : (R.idx m : ℝ) * dyadicScale R.gen ≤ ((Q.idx m : ℝ) + 1) * dyadicScale Q.gen := by
      simp only [Set.mem_Ico, DyadicCell.center_def, dyadicCenter_apply] at hR_cen hQ_cen
      linarith [dyadicScale_pos R.gen]
    let x : Fin n → ℝ := Function.update R.center m (((Q.idx m : ℝ) + 1) * dyadicScale Q.gen)
    have hxR : x ∈ R.cube := by
      rw [DyadicCell.cube_def, mem_dyadicCube_iff]
      intro l
      by_cases hl : l = m
      · subst hl
        simpa [x, Function.update_self, Set.mem_Ico] using ⟨hlow, hlt⟩
      · simpa [x, hl] using (mem_dyadicCube_iff.mp R.center_mem) l
    have hxQ := (mem_dyadicCube_iff.mp (hsub.2 hxR)) m
    simp only [x, Function.update_self, Set.mem_Ico] at hxQ
    linarith
  have hsc : R.scale ≤ Q.scale := R.scale_le_of_subcube hsub
  simp only [Set.mem_Ico] at hu_m ⊢
  constructor <;> nlinarith

lemma DyadicCell.mem_dilate_of_infDist_lt {P : DyadicCell n} {c : ℝ} {u : Fin n → ℝ}
    (hlt : Metric.infDist u P.cube < ((c - 1) / 2) * P.scale) : u ∈ P.dilate c := by
  have hne : P.cube.Nonempty := ⟨P.center, P.center_mem⟩
  obtain ⟨p, hp, hup⟩ := (Metric.infDist_lt_iff hne).mp hlt
  rw [DyadicCell.mem_dilate_iff]
  intro m
  rw [DyadicCell.cube_def, mem_dyadicCube_iff] at hp
  have hpm := hp m
  have hcoord : |u m - p m| < ((c - 1) / 2) * P.scale := by
    have h1 : |u m - p m| ≤ dist u p := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - p) m
    exact lt_of_le_of_lt h1 hup
  have hbounds := abs_lt.mp hcoord
  simp only [Set.mem_Ico, DyadicCell.scale_def] at hpm hbounds ⊢
  constructor <;> linarith

lemma DyadicCell.dilate_subset_unitIco_of_subcube {R Q₀ : DyadicCell n} {c a b : ℝ}
    (hc : 0 ≤ c) (hsub : R.subcube Q₀)
    (hQ₀ : Q₀.cube ⊆ Set.univ.pi fun _ ↦ Set.Ico a b)
    (ha : (c / 2) * Q₀.scale ≤ a) (hb : (c / 2) * Q₀.scale ≤ 1 - b) :
    R.dilate c ⊆ unitIcoCube n := by
  intro u hu
  rw [mem_unitIcoCube_iff]
  intro m
  have hum := (DyadicCell.mem_dilate_center_iff.mp hu) m
  have hcm := (Set.mem_univ_pi.mp (hQ₀ (hsub.2 R.center_mem))) m
  have hsc : R.scale ≤ Q₀.scale := R.scale_le_of_subcube hsub
  have hc_le : (c / 2) * R.scale ≤ (c / 2) * Q₀.scale := by nlinarith
  simp only [Set.mem_Ico] at hum hcm ⊢
  constructor <;> linarith

lemma DyadicCell.idx_mem_dyadicGrid_of_subset_unitIco {R : DyadicCell n}
    (hsub : R.cube ⊆ unitIcoCube n) : R.idx ∈ dyadicGrid n R.gen := by
  have hcen : R.center ∈ unitIcoCube n := hsub R.center_mem
  rw [unitIcoCube_eq_biUnion_dyadicGrid n R.gen] at hcen
  rcases Set.mem_iUnion₂.mp hcen with ⟨k, hk, hmem⟩
  have heq : k = R.idx :=
    (dyadicIndex_eq_of_mem hmem).symm.trans (dyadicIndex_eq_of_mem R.center_mem)
  exact heq ▸ hk

/-- `R` is a maximal (minimal-generation) subcube of `Q` satisfying predicate `P`. -/
@[expose]
def isMaximalSubcube (Q : DyadicCell n) (P : DyadicCell n → Prop) (R : DyadicCell n) : Prop :=
  R.subcube Q ∧ P R ∧ ∀ A : DyadicCell n, R.subcube A → A.subcube Q → A ≠ R → ¬ P A

lemma pairwiseDisjoint_isMaximalSubcube (Q : DyadicCell n) (P : DyadicCell n → Prop) :
    Set.Pairwise {R : DyadicCell n | isMaximalSubcube Q P R}
      fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube := by
  intro R₁ h₁ R₂ h₂ hne
  rcases le_total R₁.gen R₂.gen with hle | hle
  · rcases DyadicCell.subcube_or_disjoint hle with hsub | hdisj
    · exact absurd h₁.2.1 (h₂.2.2 R₁ hsub h₁.1 hne)
    · exact hdisj.symm
  · rcases DyadicCell.subcube_or_disjoint hle with hsub | hdisj
    · exact absurd h₂.2.1 (h₁.2.2 R₂ hsub h₂.1 hne.symm)
    · exact hdisj

lemma exists_isMaximalSubcube_of_subcube {Q R : DyadicCell n} {P : DyadicCell n → Prop}
    (hsub : R.subcube Q) (hPR : P R) :
    ∃ M : DyadicCell n, isMaximalSubcube Q P M ∧ R.subcube M := by
  classical
  let pred : ℕ → Prop := fun j ↦ Q.gen ≤ j ∧ j ≤ R.gen ∧ P (R.ancestor (R.gen - j))
  have hex : ∃ j, pred j := ⟨R.gen, hsub.1, le_rfl, by simpa [DyadicCell.ancestor] using hPR⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀ : pred j₀ := Nat.find_spec hex
  let M : DyadicCell n := R.ancestor (R.gen - j₀)
  have hRM : R.subcube M := R.subcube_ancestor (Nat.sub_le R.gen j₀)
  have hMQ : M.subcube Q := by
    have h1 : M.subcube (R.ancestor (R.gen - Q.gen)) :=
      R.ancestor_subcube_ancestor (Nat.sub_le_sub_left hj₀.1 R.gen) (Nat.sub_le R.gen Q.gen)
    rwa [R.ancestor_eq_of_subcube hsub] at h1
  refine ⟨M, ⟨hMQ, hj₀.2.2, ?_⟩, hRM⟩
  intro A hMA hAQ hne hPA
  have hRA : R.subcube A := DyadicCell.subcube_trans hRM hMA
  have hA_eq : A = R.ancestor (R.gen - A.gen) := (R.ancestor_eq_of_subcube hRA).symm
  have hM_gen : M.gen = j₀ := by simp only [M, DyadicCell.ancestor]; omega
  have hlt : A.gen < j₀ := by
    rcases lt_or_eq_of_le (hM_gen ▸ hMA.1) with h | h
    · exact h
    · exact absurd (DyadicCell.eq_of_gen_eq_of_inter_nonempty (h.trans hM_gen.symm)
        ⟨M.center, hMA.2 M.center_mem, M.center_mem⟩) hne
  exact Nat.find_min hex hlt ⟨hAQ.1, hRA.1, hA_eq ▸ hPA⟩

lemma sum_scale_pow_le_of_pairwiseDisjoint_subcube {Q : DyadicCell n}
    (S : Finset (DyadicCell n))
    (hsub : ∀ R ∈ S, R.subcube Q)
    (hdisj : Set.Pairwise (S : Set (DyadicCell n)) fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube) :
    ∑ R ∈ S, R.scale ^ n ≤ Q.scale ^ n := by
  have hvol : ∑ R ∈ S, volume R.cube ≤ volume Q.cube := by
    rw [← measure_biUnion_finset hdisj fun R _ ↦ measurableSet_dyadicCube n R.gen R.idx]
    exact measure_mono (Set.iUnion₂_subset fun R hR ↦ (hsub R hR).2)
  have hcast : ENNReal.ofReal (∑ R ∈ S, R.scale ^ n) ≤ ENNReal.ofReal (Q.scale ^ n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ ↦ pow_nonneg R.scale_pos.le n]
    simpa [DyadicCell.cube_def, DyadicCell.scale_def, volume_dyadicCube] using hvol
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg Q.scale_pos.le n)).mp hcast

lemma summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube {Q : DyadicCell n}
    (𝒮 : Set (DyadicCell n))
    (hsub : ∀ R ∈ 𝒮, R.subcube Q)
    (hdisj : Set.Pairwise 𝒮 fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube) :
    Summable (fun R : 𝒮 ↦ R.1.scale ^ n) ∧
      ∑' R : 𝒮, R.1.scale ^ n ≤ Q.scale ^ n := by
  classical
  have hfin : ∀ F : Finset 𝒮, ∑ R ∈ F, R.1.scale ^ n ≤ Q.scale ^ n := by
    intro F
    let F' : Finset (DyadicCell n) := F.image Subtype.val
    have hsum_eq : ∑ R ∈ F, R.1.scale ^ n = ∑ R ∈ F', R.scale ^ n :=
      (Finset.sum_image (f := fun R : DyadicCell n ↦ R.scale ^ n)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    rw [hsum_eq]
    refine sum_scale_pow_le_of_pairwiseDisjoint_subcube F' ?_ ?_
    · intro R hR
      rcases Finset.mem_image.mp hR with ⟨⟨R', hR'⟩, _, rfl⟩
      exact hsub R' hR'
    · intro R₁ h₁ R₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨⟨R₁', h₁'⟩, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨R₂', h₂'⟩, _, rfl⟩
      exact hdisj h₁' h₂' hne
  exact ⟨summable_of_sum_le (fun R ↦ pow_nonneg R.1.scale_pos.le n) hfin,
    Real.tsum_le_of_sum_le (fun R ↦ pow_nonneg R.1.scale_pos.le n) hfin⟩

end DyadicCellCombinatorics

section FlatCellPruning

variable {n : ℕ}

/-- A dyadic cell is flat (at threshold `η`) if its Dorronsoro oscillation is `≤ η`. -/
@[expose]
def isFlatCell (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (η : ℝ) (Q : DyadicCell n) : Prop :=
  dorronsoroOscSq g Q.gen Q.idx ≤ η

/-- A dyadic cell is `σ`-non-degenerate if its average slope map is `σ`-expanding. -/
@[expose]
def isNonDegenerateCell (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ : ℝ) (Q : DyadicCell n) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), σ * ‖v‖ ≤ ‖slopeAvgMap g Q.cube v‖

/-- A dyadic cell is flat and degenerate if it is flat at `η` and fails `σ`-non-degeneracy. -/
@[expose]
def isDegenerateFlatCell (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) : Prop :=
  isFlatCell g η Q ∧ ¬ isNonDegenerateCell g σ Q

lemma exists_unit_vector_of_not_nonDegenerate
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {σ : ℝ}
    {Q : DyadicCell n} (hnd : ¬ isNonDegenerateCell g σ Q) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n),
      ‖v₀‖ = 1 ∧ ‖slopeAvgMap g Q.cube v₀‖ ≤ σ := by
  unfold isNonDegenerateCell at hnd
  push Not at hnd
  rcases hnd with ⟨v, hv⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    subst h0
    simp at hv
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le),
      inv_mul_le_iff₀ hvn_pos]
    linarith

/-- Quantitative affine approximation, slope comparison, operator norm bound, and centered
`M_Q`-approximation on any flat cell whose `11`-dilate lies inside `[0, 1)^n`. -/
lemma flatCell_approx (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {σ ε η : ℝ}
    (hσ_pos : 0 < σ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hη_le1 : η ≤ 1)
    (hη_le : η ≤ (ε / (16 * (n : ℝ))) ^ (n + 2))
    (hε_slope : 4 * (n : ℝ) ^ 2 * ε ≤ σ / 25)
    {Q : DyadicCell n} (hsub : Q.dilate 11 ⊆ unitIcoCube n)
    (hflat : isFlatCell g η Q) :
    (∀ u ∈ Q.dilate 11,
      ‖g (WithLp.toLp 2 u) -
        (dorronsoroAffineConst g Q.gen Q.idx +
          dorronsoroAffineLinear g Q.gen Q.idx (WithLp.toLp 2 u))‖ ≤
        ε * Q.scale) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      ‖slopeAvgMap g Q.cube v - dorronsoroAffineLinear g Q.gen Q.idx v‖ ≤
        (σ / 25) * ‖v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      ‖slopeAvgMap g Q.cube v‖ ≤ (3 + σ / 25) * ‖v‖) ∧
    (∀ u ∈ Q.cube,
      ‖g (WithLp.toLp 2 u) -
        (g (WithLp.toLp 2 Q.center) +
          slopeAvgMap g Q.cube (WithLp.toLp 2 u - WithLp.toLp 2 Q.center))‖ ≤
        σ * Q.scale) := by
  have hosc_le1 : dorronsoroOscSq g Q.gen Q.idx ≤ 1 := hflat.trans hη_le1
  have hosc_le_pow : dorronsoroOscSq g Q.gen Q.idx ≤
      (ε / (16 * (n : ℝ))) ^ (n + 2) := hflat.trans hη_le
  have hosc_nn : 0 ≤ dorronsoroOscSq g Q.gen Q.idx := dorronsoroOscSq_nonneg g Q.gen Q.idx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub11 : dyadicDilate11 n Q.gen Q.idx ⊆ unitIcoCube n := Q.dilate_eleven ▸ hsub
  have hlinf : ∀ u ∈ Q.dilate 11,
      ‖g (WithLp.toLp 2 u) -
        (dorronsoroAffineConst g Q.gen Q.idx +
          dorronsoroAffineLinear g Q.gen Q.idx (WithLp.toLp 2 u))‖ ≤
        ε * Q.scale := by
    intro u hu
    have hu11 : u ∈ dyadicDilate11 n Q.gen Q.idx := Q.dilate_eleven ▸ hu
    have h1 := dorronsoro_linf_bound hn hg hsub11 hosc_le1 hu11
    have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hrpow : (dorronsoroOscSq g Q.gen Q.idx) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤
        ε / (16 * (n : ℝ)) := by
      have hbase_nn : 0 ≤ ε / (16 * (n : ℝ)) := by positivity
      calc (dorronsoroOscSq g Q.gen Q.idx) ^ ((1 : ℝ) / ((n : ℝ) + 2))
          ≤ ((ε / (16 * (n : ℝ))) ^ (n + 2)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) :=
            Real.rpow_le_rpow hosc_nn hosc_le_pow hexp_pos.le
        _ = ((ε / (16 * (n : ℝ))) ^ ((n + 2 : ℕ) : ℝ)) ^
              ((1 : ℝ) / ((n : ℝ) + 2)) := by rw [Real.rpow_natCast]
        _ = (ε / (16 * (n : ℝ))) ^
              (((n + 2 : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2))) := by
            rw [← Real.rpow_mul hbase_nn]
        _ = ε / (16 * (n : ℝ)) := by
            have hne : (n : ℝ) + 2 ≠ 0 := by positivity
            have hmul : ((n + 2 : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 2)) = 1 := by
              push_cast; field_simp [hne]
            rw [hmul, Real.rpow_one]
    have hmul :
        (16 * (n : ℝ)) * (dorronsoroOscSq g Q.gen Q.idx) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤ ε := by
      calc (16 * (n : ℝ)) * (dorronsoroOscSq g Q.gen Q.idx) ^ ((1 : ℝ) / ((n : ℝ) + 2))
          ≤ (16 * (n : ℝ)) * (ε / (16 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = ε := by field_simp [hn_pos.ne']
    exact h1.trans (mul_le_mul_of_nonneg_right hmul (dyadicScale_nonneg Q.gen))
  have hlinf11 : ∀ u ∈ dyadicDilate11 n Q.gen Q.idx,
      ‖g (WithLp.toLp 2 u) -
        (dorronsoroAffineConst g Q.gen Q.idx +
          dorronsoroAffineLinear g Q.gen Q.idx (WithLp.toLp 2 u))‖ ≤
        ε * dyadicScale Q.gen :=
    fun u hu ↦ hlinf u (Q.dilate_eleven.symm ▸ hu)
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖slopeAvgMap g Q.cube v - dorronsoroAffineLinear g Q.gen Q.idx v‖ ≤
        (σ / 25) * ‖v‖ := by
    intro v
    have h1 := norm_slopeAvgMap_sub_linear_le hg hε_pos.le hlinf11 v
    have hsq : Real.sqrt ((n : ℝ) * (n + 1)) ≤ 2 * (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hcoeff : 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε ≤ σ / 25 := by
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε
          ≤ 2 * (2 * (n : ℝ)) * ε := by nlinarith
        _ = 4 * (n : ℝ) * ε := by ring
        _ ≤ 4 * (n : ℝ) ^ 2 * ε := by nlinarith
        _ ≤ σ / 25 := hε_slope
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v))
  have hL_op : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖dorronsoroAffineLinear g Q.gen Q.idx v‖ ≤ 3 * ‖v‖ := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u0 : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hu0_norm : ‖u0‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      let c := Q.center
      let c' : Fin n → ℝ := fun m ↦ c m + Q.scale * u0 m
      have hc_mem : c ∈ Q.dilate 11 := Q.cube_subset_dilate (by norm_num) Q.center_mem
      have hc'_mem : c' ∈ Q.dilate 11 := by
        rw [DyadicCell.dilate_eleven, mem_dyadicDilate11_iff]
        intro m
        have hu0m : |u0 m| ≤ 1 := by
          have hi : ‖u0 m‖ ≤ ‖u0‖ := PiLp.norm_apply_le u0 m
          simpa [Real.norm_eq_abs, hu0_norm] using hi
        have hb := abs_le.mp hu0m
        have hs : 0 < dyadicScale Q.gen := Q.scale_pos
        simp only [c', c, DyadicCell.center_def, dyadicCenter_apply, DyadicCell.scale_def,
          Set.mem_Ico]
        constructor <;> nlinarith
      have hdiff_v : WithLp.toLp 2 c' - WithLp.toLp 2 c = Q.scale • u0 := by
        ext m; simp [c']
      let L := dorronsoroAffineLinear g Q.gen Q.idx
      let b := dorronsoroAffineConst g Q.gen Q.idx
      have hLu0 : Q.scale * ‖L u0‖ ≤ 3 * Q.scale := by
        have h1 : Q.scale • L u0 =
            ((b + L (WithLp.toLp 2 c')) - g (WithLp.toLp 2 c')) +
            (g (WithLp.toLp 2 c') - g (WithLp.toLp 2 c)) +
            (g (WithLp.toLp 2 c) - (b + L (WithLp.toLp 2 c))) := by
          have hLsub :
              (b + L (WithLp.toLp 2 c')) - (b + L (WithLp.toLp 2 c)) = Q.scale • L u0 := by
            rw [add_sub_add_left_eq_sub, ← map_sub, hdiff_v, map_smul]
          rw [← hLsub]; abel
        have hlip : ‖g (WithLp.toLp 2 c') - g (WithLp.toLp 2 c)‖ ≤ Q.scale := by
          have h2 : ‖g (WithLp.toLp 2 c') - g (WithLp.toLp 2 c)‖ ≤
              ‖WithLp.toLp 2 c' - WithLp.toLp 2 c‖ := by
            simpa using hg.norm_sub_le (WithLp.toLp 2 c') (WithLp.toLp 2 c)
          rw [hdiff_v, norm_smul, Real.norm_of_nonneg Q.scale_pos.le, hu0_norm, mul_one] at h2
          exact h2
        have hn1' : ‖Q.scale • L u0‖ = Q.scale * ‖L u0‖ := by
          rw [norm_smul, Real.norm_of_nonneg Q.scale_pos.le]
        rw [← hn1', h1]
        have he1 := hlinf c' hc'_mem
        have he2 := hlinf c hc_mem
        rw [norm_sub_rev] at he1
        calc ‖((b + L (WithLp.toLp 2 c')) - g (WithLp.toLp 2 c')) +
                (g (WithLp.toLp 2 c') - g (WithLp.toLp 2 c)) +
                (g (WithLp.toLp 2 c) - (b + L (WithLp.toLp 2 c)))‖
            ≤ ‖(b + L (WithLp.toLp 2 c')) - g (WithLp.toLp 2 c')‖ +
              ‖g (WithLp.toLp 2 c') - g (WithLp.toLp 2 c)‖ +
              ‖g (WithLp.toLp 2 c) - (b + L (WithLp.toLp 2 c))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ε * Q.scale + Q.scale + ε * Q.scale :=
              add_le_add (add_le_add he1 hlip) he2
          _ ≤ 3 * Q.scale := by nlinarith [Q.scale_pos]
      have hLu0' : ‖L u0‖ ≤ 3 :=
        le_of_mul_le_mul_left (by linarith : Q.scale * ‖L u0‖ ≤ Q.scale * 3) Q.scale_pos
      have hv_eq : v = ‖v‖ • u0 := by
        simp [u0, smul_smul, mul_inv_cancel₀ hvn.ne']
      conv_lhs => rw [hv_eq]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hvn.le]
      nlinarith
  have hM_op :
      ∀ v : EuclideanSpace ℝ (Fin n), ‖slopeAvgMap g Q.cube v‖ ≤ (3 + σ / 25) * ‖v‖ := by
    intro v
    have htri : ‖slopeAvgMap g Q.cube v‖ ≤
        ‖slopeAvgMap g Q.cube v - dorronsoroAffineLinear g Q.gen Q.idx v‖ +
          ‖dorronsoroAffineLinear g Q.gen Q.idx v‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (slopeAvgMap g Q.cube v - dorronsoroAffineLinear g Q.gen Q.idx v)
          (dorronsoroAffineLinear g Q.gen Q.idx v)
    have h1 := hcomp v
    have h2 := hL_op v
    nlinarith [norm_nonneg v]
  refine ⟨hlinf, hcomp, hM_op, fun u hu ↦ ?_⟩
  let b := dorronsoroAffineConst g Q.gen Q.idx
  let L := dorronsoroAffineLinear g Q.gen Q.idx
  let M := slopeAvgMap g Q.cube
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u - WithLp.toLp 2 Q.center
  have hw_le : ‖w‖ ≤ (n : ℝ) * Q.scale := by
    have h1 := dyadicCube_dist_center_le hu
    have hsq : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    change ‖w‖ ≤ (1 / 2 : ℝ) * Real.sqrt n * Q.scale at h1
    nlinarith [Q.scale_pos]
  have hsplit : g (WithLp.toLp 2 u) - (g (WithLp.toLp 2 Q.center) + M w) =
      (g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))) +
      ((b + L (WithLp.toLp 2 Q.center)) - g (WithLp.toLp 2 Q.center)) +
      (L w - M w) := by
    have hLw : L w = L (WithLp.toLp 2 u) - L (WithLp.toLp 2 Q.center) := map_sub L _ _
    rw [hLw]; abel
  have h1 := hlinf u (Q.cube_subset_dilate (by norm_num) hu)
  have h2 := hlinf Q.center (Q.cube_subset_dilate (by norm_num) Q.center_mem)
  rw [norm_sub_rev] at h2
  have h3_tight : ‖L w - M w‖ ≤ (σ / 25) * Q.scale := by
    rw [norm_sub_rev]
    have ha := norm_slopeAvgMap_sub_linear_le hg hε_pos.le hlinf11 w
    have hsq : Real.sqrt ((n : ℝ) * (n + 1)) ≤ 2 * (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hcoeff : 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * (n : ℝ) ≤ σ / 25 := by
      calc 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * (n : ℝ)
          ≤ 2 * (2 * (n : ℝ)) * ε * (n : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
                hε_pos.le) hn_pos.le
        _ = 4 * (n : ℝ) ^ 2 * ε := by ring
        _ ≤ σ / 25 := hε_slope
    calc ‖M w - L w‖ ≤ 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * ‖w‖ := ha
      _ ≤ 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * ((n : ℝ) * Q.scale) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = (2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * (n : ℝ)) * Q.scale := by ring
      _ ≤ (σ / 25) * Q.scale := mul_le_mul_of_nonneg_right hcoeff Q.scale_pos.le
  have hε_lt : ε ≤ σ / 100 := by
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : 4 * ε ≤ 4 * (n : ℝ) ^ 2 * ε := by nlinarith
    linarith
  rw [hsplit]
  calc ‖(g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))) +
          ((b + L (WithLp.toLp 2 Q.center)) - g (WithLp.toLp 2 Q.center)) + (L w - M w)‖
      ≤ ‖g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))‖ +
        ‖(b + L (WithLp.toLp 2 Q.center)) - g (WithLp.toLp 2 Q.center)‖ + ‖L w - M w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε * Q.scale + ε * Q.scale + (σ / 25) * Q.scale :=
        add_le_add (add_le_add h1 h2) h3_tight
    _ ≤ (3 / 50 : ℝ) * (σ * Q.scale) := by nlinarith [Q.scale_pos]
    _ ≤ 1 * (σ * Q.scale) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hσ_pos.le Q.scale_pos.le)
    _ = σ * Q.scale := one_mul _

/-- Subset of `A₀` obtained by deleting all flat degenerate subcubes of `Q₀`. -/
def prunedSubset (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (A₀ : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  A₀ \ ⋃ (R : DyadicCell n) (_ : R.subcube Q₀ ∧ isDegenerateFlatCell g σ η R), R.cube

lemma prunedSubset_subset (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q₀ : DyadicCell n) (A₀ : Set (Fin n → ℝ)) :
    prunedSubset g σ η Q₀ A₀ ⊆ A₀ :=
  Set.sdiff_subset

lemma isNonDegenerateCell_of_inter_prunedSubset
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {σ η : ℝ}
    {Q₀ R : DyadicCell n} {A₀ : Set (Fin n → ℝ)}
    (hsub : R.subcube Q₀) (hflat : isFlatCell g η R)
    (hne : (R.cube ∩ prunedSubset g σ η Q₀ A₀).Nonempty) :
    isNonDegenerateCell g σ R := by
  by_contra hnd
  obtain ⟨u, huR, huP⟩ := hne
  exact huP.2 (Set.mem_iUnion₂.mpr ⟨R, ⟨hsub, hflat, hnd⟩, huR⟩)

/-- Upper bound on the `H^n` measure of the image of all degenerate flat subcubes of `Q₀`. -/
theorem measure_iUnion_degenerateFlatCell_le (hn : 1 ≤ n)
    {C σ ε η : ℝ} (hC : 0 < C) (hσ_pos : 0 < σ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hη_le1 : η ≤ 1)
    (hη_le : η ≤ (ε / (16 * (n : ℝ))) ^ (n + 2))
    (hε_slope : 4 * (n : ℝ) ^ 2 * ε ≤ σ / 25)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {Q₀ : DyadicCell n} (hQ₀ : Q₀.dilate 11 ⊆ unitIcoCube n) :
    μH[n] (E ∩ g '' (WithLp.toLp 2 ''
      ⋃ (R : DyadicCell n) (_ : R.subcube Q₀ ∧ isDegenerateFlatCell g σ η R), R.cube)) ≤
      ENNReal.ofReal (degenerateConst n (max (3 + σ / 25) σ) * C * σ * Q₀.scale ^ n) := by
  let ℬ : Set (DyadicCell n) := {R | isMaximalSubcube Q₀ (isDegenerateFlatCell g σ η) R}
  have hℬ_sub : ∀ R ∈ ℬ, R.subcube Q₀ := fun _ hR ↦ hR.1
  have hℬ_disj : Set.Pairwise ℬ fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube :=
    pairwiseDisjoint_isMaximalSubcube Q₀ (isDegenerateFlatCell g σ η)
  let U : Set (Fin n → ℝ) :=
    ⋃ (R : DyadicCell n) (_ : R.subcube Q₀ ∧ isDegenerateFlatCell g σ η R), R.cube
  have hU_sub : U ⊆ ⋃ R : ℬ, R.1.cube := by
    intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨R, ⟨hRQ, hdeg⟩, huR⟩
    obtain ⟨M, hMmax, hRM⟩ := exists_isMaximalSubcube_of_subcube hRQ hdeg
    exact Set.mem_iUnion.mpr ⟨⟨M, hMmax⟩, hRM.2 huR⟩
  have hL_pos : 0 < 3 + σ / 25 := by linarith
  have hpiece : ∀ R : ℬ,
      μH[n] (E ∩ g '' (WithLp.toLp 2 '' R.1.cube)) ≤
        ENNReal.ofReal (degenerateConst n (max (3 + σ / 25) σ) * C * σ * R.1.scale ^ n) := by
    intro ⟨R, hR⟩
    have hdil : R.dilate 11 ⊆ unitIcoCube n :=
      (R.dilate_mono_of_subcube hR.1 (by norm_num)).trans hQ₀
    have hfa := flatCell_approx hn hg hσ_pos hε_pos hε_le hη_le1 hη_le hε_slope hdil hR.2.1.1
    have hdeg := exists_unit_vector_of_not_nonDegenerate hR.2.1.2
    exact degenerate_cube_measure_le hn hE hσ_pos hL_pos hfa.2.2.1 hfa.2.2.2 hdeg
  have hsum := summable_and_tsum_scale_pow_le_of_pairwiseDisjoint_subcube ℬ hℬ_sub hℬ_disj
  have hcov : E ∩ g '' (WithLp.toLp 2 '' U) ⊆
      ⋃ R : ℬ, E ∩ g '' (WithLp.toLp 2 '' R.1.cube) := by
    rintro y ⟨hyE, _, ⟨u, hu, rfl⟩, rfl⟩
    rcases Set.mem_iUnion.mp (hU_sub hu) with ⟨R, huR⟩
    exact Set.mem_iUnion.mpr ⟨R, hyE, _, ⟨u, huR, rfl⟩, rfl⟩
  have hfactor_nn : 0 ≤ degenerateConst n (max (3 + σ / 25) σ) * C * σ := by
    have hdc_pos : 0 < degenerateConst n (max (3 + σ / 25) σ) :=
      degenerateConst_pos hn (lt_max_iff.mpr (Or.inr hσ_pos))
    positivity
  have htsum_eq :
      ∑' R : ℬ,
        ENNReal.ofReal (degenerateConst n (max (3 + σ / 25) σ) * C * σ * R.1.scale ^ n) =
      ENNReal.ofReal
        (degenerateConst n (max (3 + σ / 25) σ) * C * σ * ∑' R : ℬ, R.1.scale ^ n) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun R ↦ mul_nonneg hfactor_nn (pow_nonneg R.1.scale_pos.le n))
      (hsum.1.mul_left _)]
  have hbound :
      degenerateConst n (max (3 + σ / 25) σ) * C * σ * (∑' R : ℬ, R.1.scale ^ n) ≤
        degenerateConst n (max (3 + σ / 25) σ) * C * σ * Q₀.scale ^ n :=
    mul_le_mul_of_nonneg_left hsum.2 hfactor_nn
  calc μH[n] (E ∩ g '' (WithLp.toLp 2 '' U))
      ≤ μH[n] (⋃ R : ℬ, E ∩ g '' (WithLp.toLp 2 '' R.1.cube)) := measure_mono hcov
    _ ≤ ∑' R : ℬ, μH[n] (E ∩ g '' (WithLp.toLp 2 '' R.1.cube)) := measure_iUnion_le _
    _ ≤ ∑' R : ℬ,
          ENNReal.ofReal (degenerateConst n (max (3 + σ / 25) σ) * C * σ * R.1.scale ^ n) :=
        tsum_le_tsum hpiece
    _ = ENNReal.ofReal
          (degenerateConst n (max (3 + σ / 25) σ) * C * σ * ∑' R : ℬ, R.1.scale ^ n) :=
        htsum_eq
    _ ≤ ENNReal.ofReal (degenerateConst n (max (3 + σ / 25) σ) * C * σ * Q₀.scale ^ n) :=
        ENNReal.ofReal_le_ofReal hbound

/-- Deleting all flat degenerate subcubes of `Q₀` removes at most `θ` of the `H^n` measure of
`E ∩ g(A₀)`, preserving at least `δ₁ - θ`. -/
theorem prunedSubset_measure_lower (hn : 1 ≤ n)
    {C δ₁ θ σ ε η : ℝ} (hC : 0 < C) (hσ_pos : 0 < σ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hη_le1 : η ≤ 1)
    (hη_le : η ≤ (ε / (16 * (n : ℝ))) ^ (n + 2))
    (hε_slope : 4 * (n : ℝ) ^ 2 * ε ≤ σ / 25)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g)
    {Q₀ : DyadicCell n} (hQ₀ : Q₀.dilate 11 ⊆ unitIcoCube n)
    (hbudget : degenerateConst n (max (3 + σ / 25) σ) * C * σ * Q₀.scale ^ n ≤ θ)
    {A₀ : Set (Fin n → ℝ)}
    (hmeas : ENNReal.ofReal δ₁ ≤ μH[n] (E ∩ g '' (WithLp.toLp 2 '' A₀))) :
    ENNReal.ofReal (δ₁ - θ) ≤
      μH[n] (E ∩ g '' (WithLp.toLp 2 '' prunedSubset g σ η Q₀ A₀)) := by
  by_cases hδθ : δ₁ ≤ θ
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hδθ)]
    exact bot_le
  · have hθ_nn : 0 ≤ θ := by
      have hdc_pos : 0 < degenerateConst n (max (3 + σ / 25) σ) :=
        degenerateConst_pos hn (lt_max_iff.mpr (Or.inr hσ_pos))
      have hsc : 0 ≤ Q₀.scale ^ n := pow_nonneg Q₀.scale_pos.le n
      exact le_trans (by positivity) hbudget
    have hdiff_nn : 0 ≤ δ₁ - θ := sub_nonneg.mpr (le_of_not_ge hδθ)
    let U : Set (Fin n → ℝ) :=
      ⋃ (R : DyadicCell n) (_ : R.subcube Q₀ ∧ isDegenerateFlatCell g σ η R), R.cube
    have hU_meas : μH[n] (E ∩ g '' (WithLp.toLp 2 '' U)) ≤ ENNReal.ofReal θ :=
      (measure_iUnion_degenerateFlatCell_le hn hC hσ_pos hε_pos hε_le hη_le1 hη_le hε_slope hE
        hg hQ₀).trans (ENNReal.ofReal_le_ofReal hbudget)
    have hsplit : E ∩ g '' (WithLp.toLp 2 '' A₀) ⊆
        (E ∩ g '' (WithLp.toLp 2 '' prunedSubset g σ η Q₀ A₀)) ∪
          (E ∩ g '' (WithLp.toLp 2 '' U)) := by
      rintro y ⟨hyE, _, ⟨u, huA, rfl⟩, rfl⟩
      by_cases huU : u ∈ U
      · exact Or.inr ⟨hyE, _, ⟨u, huU, rfl⟩, rfl⟩
      · exact Or.inl ⟨hyE, _, ⟨u, ⟨huA, huU⟩, rfl⟩, rfl⟩
    have hadd : ENNReal.ofReal (δ₁ - θ) + ENNReal.ofReal θ ≤
        μH[n] (E ∩ g '' (WithLp.toLp 2 '' prunedSubset g σ η Q₀ A₀)) + ENNReal.ofReal θ := by
      have hsum_eq : ENNReal.ofReal (δ₁ - θ) + ENNReal.ofReal θ = ENNReal.ofReal δ₁ := by
        rw [← ENNReal.ofReal_add hdiff_nn hθ_nn, sub_add_cancel]
      rw [hsum_eq]
      exact hmeas.trans ((measure_mono hsplit).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl hU_meas)))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd

end FlatCellPruning

end PaperLib.Analysis.QuantitativeRectifiability

end
