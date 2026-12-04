module

public import PaperLib.Combinatorics.ExpanderRouting.Basic

import PaperLib.Combinatorics.ExpanderRouting.ShortPathMatching
import PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.RandomWalkRouting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sparse-Demand Random-Walk Routing and Hop-Bounded Partial-Matching Routing

This module proves the Broder--Frieze--Upfal sparse-demand random-walk routing theorem and its
congestion-profile inequalities and corollaries, and proves Chuzhoy--Leighton--Rao hop-bounded
partial-matching routing unconditionally from standard Lean axioms on `SimpleGraph V`:

1. **Broder--Frieze--Upfal sparse-demand random-walk routing (under standard Lean axioms)**: proves
   `SimpleGraph.broder_frieze_upfal_sparse_routing` (routing `K ≥ 1` demand pairs of vertex
   participation at most `s` on `d`-regular `β`-edge-expanders on `n ≥ 3` vertices along simple
   paths of hop length `O_{d,β}(log n)` and congestion governed by
   `SimpleGraph.bfuEdgeCongestionBound`, via
   `PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.RandomWalkRouting`), proves the
   quasi-monotonicity bounds `SimpleGraph.bfuEdgeCongestionBound_le_two_mul_of_le` and
   `SimpleGraph.bfuRealCongestionBound_le_two_mul_of_le` along with the sublinear (`O(1)`) and
   near-linear (`O(log log n)`) congestion-profile bounds
   `SimpleGraph.bfuEdgeCongestionBound_sublinear_le_two` and
   `SimpleGraph.bfuEdgeCongestionBound_nearLinear_le`, and derives the unconditional consequences
   `SimpleGraph.broder_frieze_upfal_sparse_routing_real`,
   `SimpleGraph.broder_frieze_upfal_routing_of_le_alpha`,
   `SimpleGraph.broder_frieze_upfal_routing_of_le_alpha_real`,
   `SimpleGraph.broder_frieze_upfal_sublinear_matching_routing`, and
   `SimpleGraph.broder_frieze_upfal_nearLinear_matching_routing`.
2. **Chuzhoy--Leighton--Rao hop-bounded partial-matching routing (under standard Lean axioms)**:
   proves `SimpleGraph.chuzhoy_short_path_matching_routing` (routing `⌈log n⌉₊` simple paths per
   pair of any partial matching `M` on general-degree `β`-edge-expanders with `0 < β ≤ 1` on
   `n ≥ 2` vertices with hop length `O(Δ log n / β)` and total congestion `O((log n)^2 / β)` via
   `PaperLib.Combinatorics.ExpanderRouting.ShortPathMatching`), and derives
   `SimpleGraph.chuzhoy_short_path_matching_routing_min_one` extending the bound to arbitrary
   `0 < β` by clamping the expansion denominator to `min β 1`.

## Main declarations

- **BFU congestion-profile bounds (under standard Lean axioms)**:
  `SimpleGraph.bfuEdgeCongestionBound_le_two_mul_of_le`,
  `SimpleGraph.bfuRealCongestionBound_le_two_mul_of_le`,
  `SimpleGraph.bfuEdgeCongestionBound_sublinear_le_two`,
  `SimpleGraph.bfuEdgeCongestionBound_nearLinear_le`.
- **Broder--Frieze--Upfal sparse-demand routing and corollaries (under standard Lean axioms)**:
  `SimpleGraph.broder_frieze_upfal_sparse_routing`,
  `SimpleGraph.broder_frieze_upfal_sparse_routing_real`,
  `SimpleGraph.broder_frieze_upfal_routing_of_le_alpha`,
  `SimpleGraph.broder_frieze_upfal_routing_of_le_alpha_real`,
  `SimpleGraph.broder_frieze_upfal_sublinear_matching_routing`,
  `SimpleGraph.broder_frieze_upfal_nearLinear_matching_routing`.
- **Chuzhoy--Leighton--Rao hop-bounded matching routing (under standard Lean axioms)**:
  `SimpleGraph.chuzhoy_short_path_matching_routing`,
  `SimpleGraph.chuzhoy_short_path_matching_routing_min_one`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Bounds (under standard Lean axioms) on the Broder--Frieze--Upfal Congestion Profile -/

section BFUProfileBounds

/-- Quasi-monotonicity of `SimpleGraph.bfuEdgeCongestionBound` across the `α = 1 / 2` regime
boundary: for every `n ≥ 3`, `0 < α' ≤ α`, and `s : ℕ`,
`bfuEdgeCongestionBound n α' s ≤ 2 * bfuEdgeCongestionBound n α s`. -/
theorem bfuEdgeCongestionBound_le_two_mul_of_le {n : ℕ} (hn : 3 ≤ n) {α' α : ℝ}
    (hα' : 0 < α') (hle : α' ≤ α) (s : ℕ) :
    bfuEdgeCongestionBound n α' s ≤ 2 * bfuEdgeCongestionBound n α s := by
  have hα : 0 < α := hα'.trans_le hle
  have hpos : 0 < bfuEdgeCongestionBound n α s := bfuEdgeCongestionBound_pos hn hα s
  have hL : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_of_three_le hn)
  by_cases hlt' : α' < 1 / 2
  · by_cases hlt : α < 1 / 2
    · have hle_one : bfuEdgeCongestionBound n α' s ≤ bfuEdgeCongestionBound n α s := by
        rw [bfuEdgeCongestionBound_def n α' s, bfuEdgeCongestionBound_def n α s]
        simp only [hlt', hlt, ↓reduceIte]
        let L := Real.log (Real.log (n : ℝ))
        let m' := min α' (1 / L)
        let m := min α (1 / L)
        have hm'_pos : 0 < m' := lt_min hα' (one_div_pos.mpr hL)
        have hm_lt_one : m < 1 := (min_le_left _ _).trans_lt (hlt.trans (by norm_num))
        have hm'_le_m : m' ≤ m := min_le_min_right (1 / L) hle
        have hinv_le : 1 / m ≤ 1 / m' := one_div_le_one_div_of_le hm'_pos hm'_le_m
        have hm_pos : 0 < m := hm'_pos.trans_le hm'_le_m
        have hlog_pos : 0 < Real.log (1 / m) := Real.log_pos ((one_lt_div hm_pos).mpr hm_lt_one)
        have hlog_le : Real.log (1 / m) ≤ Real.log (1 / m') :=
          Real.log_le_log (one_div_pos.mpr hm_pos) hinv_le
        have hceil_le : ⌈L / Real.log (1 / m')⌉₊ ≤ ⌈L / Real.log (1 / m)⌉₊ :=
          Nat.ceil_mono (div_le_div_of_nonneg_left hL.le hlog_pos hlog_le)
        have hceil_real : (⌈L / Real.log (1 / m')⌉₊ : ℝ) ≤ (⌈L / Real.log (1 / m)⌉₊ : ℝ) := by
          exact_mod_cast hceil_le
        linarith
      linarith
    · rw [bfuEdgeCongestionBound_def n α' s, bfuEdgeCongestionBound_def n α s]
      simp only [hlt', hlt, ↓reduceIte]
      let L := Real.log (Real.log (n : ℝ))
      let m' := min α' (1 / L)
      have hm'_pos : 0 < m' := lt_min hα' (one_div_pos.mpr hL)
      have hm'_lt_half : m' < 1 / 2 := (min_le_left _ _).trans_lt hlt'
      have htwo_lt : (2 : ℝ) < 1 / m' := (lt_div_iff₀ hm'_pos).mpr (by linarith)
      have hhalf_le_log : (1 : ℝ) / 2 ≤ Real.log (1 / m') :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) htwo_lt.le)
      have hdiv_le : L / Real.log (1 / m') ≤ 2 * L := by
        calc
          L / Real.log (1 / m') ≤ L / ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_left hL.le (by norm_num) hhalf_le_log
          _ = 2 * L := by ring
      have hceil_lt : (⌈L / Real.log (1 / m')⌉₊ : ℝ) < L / Real.log (1 / m') + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hL.le (by linarith))
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
  · have hlt : ¬ α < 1 / 2 := fun h ↦ hlt' (hle.trans_lt h)
    have hle_one : bfuEdgeCongestionBound n α' s ≤ bfuEdgeCongestionBound n α s := by
      rw [bfuEdgeCongestionBound_def n α' s, bfuEdgeCongestionBound_def n α s]
      simp only [hlt', hlt, ↓reduceIte]
      linarith
    linarith

/-- Real-participation quasi-monotonicity of `SimpleGraph.bfuRealCongestionBound` across the
`α = 1 / 2` regime boundary: for every `n ≥ 3`, `0 < α' ≤ α`, and `0 ≤ s`,
`bfuRealCongestionBound n α' s ≤ 2 * bfuRealCongestionBound n α s`. -/
theorem bfuRealCongestionBound_le_two_mul_of_le {n : ℕ} (hn : 3 ≤ n) {α' α s : ℝ}
    (hα' : 0 < α') (hle : α' ≤ α) (hs : 0 ≤ s) :
    bfuRealCongestionBound n α' s ≤ 2 * bfuRealCongestionBound n α s := by
  rw [bfuRealCongestionBound_eq_add_zero n α' s, bfuRealCongestionBound_eq_add_zero n α s]
  linarith [bfuEdgeCongestionBound_le_two_mul_of_le hn hα' hle 0]

/-- In the sublinear demand regime `1 ≤ K ≤ √n / log n` on `n ≥ 3` vertices with unit vertex
participation `s = 1`, `bfuEdgeCongestionBound n (K * log n / n) 1` is at most `2`. -/
theorem bfuEdgeCongestionBound_sublinear_le_two {n : ℕ} (hn : 3 ≤ n) {K : ℕ} (hK : 1 ≤ K)
    (hK_le : (K : ℝ) ≤ Real.sqrt (n : ℝ) / Real.log (n : ℝ)) :
    bfuEdgeCongestionBound n ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) 1 ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt_one : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt_one
  let L := Real.log (Real.log (n : ℝ))
  have hL_pos : 0 < L := Real.log_pos hlog_gt_one
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := div_pos (mul_pos hK_pos hlog_pos) hn_pos
  have hKlog_le : (K : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hK_le
  have hcore : α < 1 / 2 ∧ L ≤ Real.log (1 / α) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    by_cases hn4 : n ≤ 4
    · have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 :=
        (Real.sqrt_le_sqrt (by exact_mod_cast hn4)).trans_eq hsqrt4
      have hK_lt_two : K < 2 := by
        have hK_real_lt : (K : ℝ) < 2 := by nlinarith
        exact_mod_cast hK_real_lt
      have hK_eq_one : K = 1 := by omega
      have hα_eq : α = Real.log (n : ℝ) / (n : ℝ) := by
        dsimp only [α]
        rw [hK_eq_one, Nat.cast_one, one_mul]
      have hexp_mul : Real.exp 1 * Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.exp_one_mul_le_exp (x := Real.log (n : ℝ))).trans_eq (Real.exp_log hn_pos)
      have hexp_gt_two : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hα_le_inv_exp : α ≤ 1 / Real.exp 1 := by
        rw [hα_eq, div_le_div_iff₀ hn_pos (Real.exp_pos 1)]
        linarith
      have hα_lt_half : α < 1 / 2 :=
        hα_le_inv_exp.trans_lt ((one_div_lt_one_div (Real.exp_pos 1) zero_lt_two).mpr hexp_gt_two)
      have hexp_le_inv_α : Real.exp 1 ≤ 1 / α := by
        simpa using one_div_le_one_div_of_le hα_pos hα_le_inv_exp
      have hone_le_log_inv : 1 ≤ Real.log (1 / α) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le_inv_α
      have hn_lt_exp2 : (n : ℝ) < Real.exp 2 := by
        have hn_le_four : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        have hfour_lt : (4 : ℝ) < Real.exp 2 := by
          have hadd := Real.exp_add 1 1
          norm_num at hadd
          nlinarith
        exact hn_le_four.trans_lt hfour_lt
      have hlog_lt_two : Real.log (n : ℝ) < 2 := (Real.log_lt_iff_lt_exp hn_pos).mpr hn_lt_exp2
      have hL_lt_one : L < 1 := by
        have hsub := Real.log_le_sub_one_of_pos hlog_pos
        dsimp only [L]
        linarith
      exact ⟨hα_lt_half, hL_lt_one.le.trans hone_le_log_inv⟩
    · have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hα_le_inv_sqrt : α ≤ 1 / Real.sqrt (n : ℝ) := by
        dsimp only [α]
        rw [div_le_div_iff₀ hn_pos hsqrt_pos, one_mul]
        exact (mul_le_mul_of_nonneg_right hKlog_le hsqrt_pos.le).trans_eq
          (Real.mul_self_sqrt hn_pos.le)
      have htwo_lt_sqrt : 2 < Real.sqrt (n : ℝ) :=
        hsqrt4.symm.trans_lt
          (Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 4 < n)))
      have hα_lt_half : α < 1 / 2 :=
        hα_le_inv_sqrt.trans_lt ((one_div_lt_one_div hsqrt_pos zero_lt_two).mpr htwo_lt_sqrt)
      have hsqrt_le_inv_α : Real.sqrt (n : ℝ) ≤ 1 / α := by
        simpa using one_div_le_one_div_of_le hα_pos hα_le_inv_sqrt
      have hhalf_log_le : Real.log (n : ℝ) / 2 ≤ Real.log (1 / α) := by
        rw [← Real.log_sqrt hn_pos.le]
        exact Real.log_le_log hsqrt_pos hsqrt_le_inv_α
      have hexp_L : Real.exp 1 * L ≤ Real.log (n : ℝ) :=
        (Real.exp_one_mul_le_exp (x := L)).trans_eq (Real.exp_log hlog_pos)
      have htwo_L : 2 * L ≤ Real.log (n : ℝ) := by nlinarith [Real.exp_one_gt_two]
      exact ⟨hα_lt_half, (by linarith : L ≤ Real.log (n : ℝ) / 2).trans hhalf_log_le⟩
  obtain ⟨hα_lt, hL_le_inv_α⟩ := hcore
  let m := min α (1 / L)
  have hm_pos : 0 < m := lt_min hα_pos (one_div_pos.mpr hL_pos)
  have hL_le_inv_m : L ≤ Real.log (1 / m) :=
    hL_le_inv_α.trans (Real.log_le_log (one_div_pos.mpr hα_pos)
      (one_div_le_one_div_of_le hm_pos (min_le_left _ _)))
  have hlog_inv_m_pos : 0 < Real.log (1 / m) := hL_pos.trans_le hL_le_inv_m
  have hceil_le : ⌈L / Real.log (1 / m)⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by exact_mod_cast (div_le_one hlog_inv_m_pos).mpr hL_le_inv_m)
  change bfuEdgeCongestionBound n α 1 ≤ 2
  rw [bfuEdgeCongestionBound_def]
  simp only [hα_lt, ↓reduceIte, Nat.cast_one]
  have hceil_real : (⌈L / Real.log (1 / m)⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hceil_le
  linarith

private lemma two_add_log_log_div_log_four_le {n : ℕ} (hn : 3 ≤ n) :
    2 + Real.log (Real.log (n : ℝ)) / Real.log 4 ≤ 28 * Real.log (Real.log (n : ℝ)) := by
  let L := Real.log (Real.log (n : ℝ))
  have hL_pos : 0 < L := Real.log_pos (one_lt_log_of_three_le hn)
  have hone_le_log4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [half_le_log_two]
  have hdiv_le_L : L / Real.log 4 ≤ L := div_le_self hL_pos.le hone_le_log4
  have h13_12_lt_log3 : (13 : ℝ) / 12 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog3_le_logn : Real.log 3 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1_13_le_L : (1 : ℝ) / 13 ≤ L := by
    have hstep1 : (1 : ℝ) / 13 ≤ Real.log (13 / 12) := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 12)]
    exact hstep1.trans (Real.log_le_log (by norm_num) (h13_12_lt_log3.le.trans hlog3_le_logn))
  linarith

/-- In the near-linear demand regime `1 ≤ K ≤ n / (4 * log n)` on `n ≥ 3` vertices with unit vertex
participation `s = 1`, `bfuEdgeCongestionBound n (K * log n / n) 1` is at most
`2 + log (log n) / log 4` and at most `28 * log (log n)`. -/
theorem bfuEdgeCongestionBound_nearLinear_le {n : ℕ} (hn : 3 ≤ n) {K : ℕ} (hK : 1 ≤ K)
    (hK_le : (K : ℝ) ≤ (n : ℝ) / (4 * Real.log (n : ℝ))) :
    bfuEdgeCongestionBound n ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) 1 ≤
        2 + Real.log (Real.log (n : ℝ)) / Real.log 4 ∧
      bfuEdgeCongestionBound n ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) 1 ≤
        28 * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt_one : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt_one
  let L := Real.log (Real.log (n : ℝ))
  have hL_pos : 0 < L := Real.log_pos hlog_gt_one
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := div_pos (mul_pos hK_pos hlog_pos) hn_pos
  have h4Klog_le : (K : ℝ) * (4 * Real.log (n : ℝ)) ≤ (n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hK_le
  have hα_le_quarter : α ≤ 1 / 4 := by
    dsimp only [α]
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hα_lt_half : α < 1 / 2 := hα_le_quarter.trans_lt (by norm_num)
  let m := min α (1 / L)
  have hm_pos : 0 < m := lt_min hα_pos (one_div_pos.mpr hL_pos)
  have hm_le_quarter : m ≤ 1 / 4 := (min_le_left _ _).trans hα_le_quarter
  have hfour_le_inv_m : (4 : ℝ) ≤ 1 / m := by
    simpa using one_div_le_one_div_of_le hm_pos hm_le_quarter
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ Real.log (1 / m) := Real.log_le_log (by norm_num) hfour_le_inv_m
  have hdiv_le : L / Real.log (1 / m) ≤ L / Real.log 4 :=
    div_le_div_of_nonneg_left hL_pos.le hlog4_pos hlog4_le
  have hceil_lt : (⌈L / Real.log (1 / m)⌉₊ : ℝ) < L / Real.log (1 / m) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hL_pos.le (hlog4_pos.trans_le hlog4_le).le)
  have hfirst : bfuEdgeCongestionBound n α 1 ≤ 2 + L / Real.log 4 := by
    rw [bfuEdgeCongestionBound_def]
    simp only [hα_lt_half, ↓reduceIte, Nat.cast_one]
    linarith
  exact ⟨hfirst, hfirst.trans (two_add_log_log_div_log_four_le hn)⟩

end BFUProfileBounds

/-! ### 2. Broder--Frieze--Upfal Sparse-Demand Expander Routing and Matching Corollaries -/

section BroderFriezeUpfal

/-- **Broder--Frieze--Upfal Sparse-Demand Expander Routing** (Broder, Frieze, and Upfal 1999):
for every degree `d : ℕ` and expansion parameter `0 < β`, there exists a constant `0 < C` such that
on every finite `d`-regular `β`-edge-expander `G` with `3 ≤ Fintype.card V`, every family of
`1 ≤ K` vertex pairs `(a i, b i)` (`i : Fin K`) with maximum vertex participation at most `s`
admits simple paths `P i : G.Path (a i) (b i)` of hop length at most `C * log |V|` and edge
congestion at most `C * bfuEdgeCongestionBound |V| (K * log |V| / |V|) s` on every edge of `G`. -/
theorem broder_frieze_upfal_sparse_routing.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (K : ℕ), 1 ≤ K → ∀ (s : ℕ) (a b : Fin K → V),
          (∀ v : V, vertexPairParticipation a b v ≤ s) →
          ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
            (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
                C * bfuEdgeCongestionBound (Fintype.card V)
                  ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s :=
  PaperLib.ExpanderRouting.broder_frieze_upfal_sparse_routing_proof.{u} d hβ

/-- **Broder--Frieze--Upfal Sparse-Demand Expander Routing (Real Participation `0 ≤ s`)**:
for every degree `d : ℕ` and expansion parameter `0 < β`, there exists a constant `0 < C` such that
on every finite `d`-regular `β`-edge-expander `G` with `3 ≤ Fintype.card V`, every family of
`1 ≤ K` vertex pairs `(a i, b i)` (`i : Fin K`) with real participation bound `0 ≤ s` satisfying
`∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s` admits simple paths `P i : G.Path (a i) (b i)`
of hop length at most `C * log |V|` and edge congestion at most
`C * bfuRealCongestionBound |V| (K * log |V| / |V|) s` on every edge of `G`. -/
theorem broder_frieze_upfal_sparse_routing_real.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (K : ℕ), 1 ≤ K → ∀ {s : ℝ}, 0 ≤ s → ∀ (a b : Fin K → V),
          (∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s) →
          ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
            (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
                C * bfuRealCongestionBound (Fintype.card V)
                  ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) s := by
  obtain ⟨C, hC, hBFU⟩ := broder_frieze_upfal_sparse_routing.{u} d hβ
  refine ⟨C, hC, fun {V} _ _ G _ hreg hexp hn K hK {s} hs0 a b hpart ↦ ?_⟩
  obtain ⟨P, hlen, hcong⟩ := hBFU G hreg hexp hn K hK ⌊s⌋₊ a b fun v ↦ Nat.le_floor (hpart v)
  have hmono := bfuRealCongestionBound_mono_right (Fintype.card V)
    ((K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) (Nat.floor_le hs0)
  refine ⟨P, hlen, fun e he ↦ (hcong e he).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by simpa using hmono) hC.le

/-- **Broder--Frieze--Upfal Sparse-Demand Routing under `K ≤ α n / log n`**: for every degree
`d : ℕ` and `0 < β`, there exists a constant `0 < C` such that on every finite `d`-regular
`β`-edge-expander `G` with `3 ≤ Fintype.card V`, every `K : ℕ` (including `K = 0`), every `0 < α`
satisfying `(K : ℝ) ≤ α * |V| / log |V|`, and every `(a, b)` of vertex participation at most `s`
admit simple paths of hop length at most `C * log |V|` and edge congestion at most
`C * bfuEdgeCongestionBound |V| α s`. -/
theorem broder_frieze_upfal_routing_of_le_alpha.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (K : ℕ) (α : ℝ) (s : ℕ) (a b : Fin K → V),
          0 < α →
          (K : ℝ) ≤ α * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) →
          (∀ v : V, vertexPairParticipation a b v ≤ s) →
          ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
            (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
                C * bfuEdgeCongestionBound (Fintype.card V) α s := by
  obtain ⟨C₀, hC₀, hBFU⟩ := broder_frieze_upfal_sparse_routing.{u} d hβ
  refine ⟨2 * C₀, mul_pos zero_lt_two hC₀,
    fun {V} _ _ G _ hreg hexp hn K α s a b hα hKα hpart ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ _ ↦ ?_⟩
    simp only [univ_eq_empty, sum_empty, Nat.cast_zero]
    exact mul_nonneg (mul_pos zero_lt_two hC₀).le (bfuEdgeCongestionBound_pos hn hα s).le
  · obtain ⟨P, hlen, hcong⟩ := hBFU G hreg hexp hn K hK_pos s a b hpart
    have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le hn)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    let α' := (K : ℝ) * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)
    have hα'_pos : 0 < α' := div_pos (mul_pos (Nat.cast_pos.mpr hK_pos) hlog_pos) hn_pos
    have hα'_le : α' ≤ α := by
      dsimp only [α']
      rw [div_le_iff₀ hn_pos]
      exact (le_div_iff₀ hlog_pos).mp hKα
    have hbfu_le := bfuEdgeCongestionBound_le_two_mul_of_le hn hα'_pos hα'_le s
    refine ⟨P, fun i ↦ (hlen i).trans (by nlinarith), fun e he ↦ ?_⟩
    exact (hcong e he).trans ((mul_le_mul_of_nonneg_left hbfu_le hC₀.le).trans_eq (by ring))

/-- **Broder--Frieze--Upfal Sparse-Demand Routing under `K ≤ α n / log n` (Real `0 ≤ s`)**:
for every degree `d : ℕ` and `0 < β`, there exists a constant `0 < C` such that on every finite
`d`-regular `β`-edge-expander `G` with `3 ≤ Fintype.card V`, every `K : ℕ` (including `K = 0`),
every `0 < α` satisfying `(K : ℝ) ≤ α * |V| / log |V|`, every real `0 ≤ s`, and every `(a, b)`
satisfying `∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s` admit simple paths of hop length at
most `C * log |V|` and edge congestion at most `C * bfuRealCongestionBound |V| α s`. -/
theorem broder_frieze_upfal_routing_of_le_alpha_real.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (K : ℕ) (α : ℝ) {s : ℝ}, 0 ≤ s → ∀ (a b : Fin K → V),
          0 < α →
          (K : ℝ) ≤ α * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) →
          (∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s) →
          ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
            (∀ i : Fin K, ((P i).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤
                C * bfuRealCongestionBound (Fintype.card V) α s := by
  obtain ⟨C, hC, hBFU⟩ := broder_frieze_upfal_routing_of_le_alpha.{u} d hβ
  refine ⟨C, hC, fun {V} _ _ G _ hreg hexp hn K α {s} hs0 a b hα hKα hpart ↦ ?_⟩
  obtain ⟨P, hlen, hcong⟩ :=
    hBFU G hreg hexp hn K α ⌊s⌋₊ a b hα hKα fun v ↦ Nat.le_floor (hpart v)
  have hmono := bfuRealCongestionBound_mono_right (Fintype.card V) α (Nat.floor_le hs0)
  refine ⟨P, hlen, fun e he ↦ (hcong e he).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by simpa using hmono) hC.le

private lemma vertexPairParticipation_matching_equiv_le_one {V : Type*} [DecidableEq V]
    {M : Finset (V × V)} (hM : IsPartialMatching M) {K : ℕ} (eM : M ≃ Fin K) (v : V) :
    vertexPairParticipation (fun i : Fin K ↦ (eM.symm i).1.1)
      (fun i : Fin K ↦ (eM.symm i).1.2) v ≤ 1 := by
  rw [vertexPairParticipation_def]
  have h1 : #(univ.filter fun i : Fin K ↦ (eM.symm i).1.1 = v) =
      #(M.filter fun p ↦ p.1 = v) := by
    refine Finset.card_bij (fun i _ ↦ (eM.symm i).1) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(eM.symm i).2, (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact eM.symm.injective (Subtype.ext hij)
    · intro p hp
      obtain ⟨hpM, hpv⟩ := mem_filter.mp hp
      refine ⟨eM ⟨p, hpM⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [hpv]
      · simp
  have h2 : #(univ.filter fun i : Fin K ↦ (eM.symm i).1.2 = v) =
      #(M.filter fun p ↦ p.2 = v) := by
    refine Finset.card_bij (fun i _ ↦ (eM.symm i).1) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(eM.symm i).2, (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact eM.symm.injective (Subtype.ext hij)
    · intro p hp
      obtain ⟨hpM, hpv⟩ := mem_filter.mp hp
      refine ⟨eM ⟨p, hpM⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [hpv]
      · simp
  rw [h1, h2]
  exact (isPartialMatching_iff M).mp hM v

private lemma reindex_matching_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (V × V)} {K : ℕ} (eM : M ≃ Fin K)
    (P₀ : ∀ i : Fin K, G.Path (eM.symm i).1.1 (eM.symm i).1.2) :
    ∃ P : ∀ p : M, G.Path p.1.1 p.1.2,
      (∀ p : M, (P p).1.length = (P₀ (eM p)).1.length) ∧
      ∀ e : Sym2 V,
        (∑ p : M, (P p).1.edges.count e) = ∑ i : Fin K, (P₀ i).1.edges.count e := by
  let P : ∀ p : M, G.Path p.1.1 p.1.2 := fun p ↦
    ⟨(P₀ (eM p)).1.copy (congrArg (Prod.fst ∘ Subtype.val) (eM.symm_apply_apply p))
        (congrArg (Prod.snd ∘ Subtype.val) (eM.symm_apply_apply p)),
      (Walk.isPath_copy _ _ _).mpr (P₀ (eM p)).2⟩
  refine ⟨P, fun p ↦ by simp [P], fun e ↦ ?_⟩
  have hcomp : ∀ p : M, (P p).1.edges.count e = (P₀ (eM p)).1.edges.count e :=
    fun p ↦ by simp [P]
  simp_rw [hcomp]
  exact Fintype.sum_equiv eM _ _ fun _ ↦ rfl

/-- **Broder--Frieze--Upfal Sublinear Partial-Matching Routing (`O_{d,β}(1)` congestion)**:
for every degree `d : ℕ` and `0 < β`, there exists `0 < C` such that on every finite `d`-regular
`β`-edge-expander `G` on `3 ≤ Fintype.card V` vertices, every partial matching `M` satisfying
`(#M : ℝ) ≤ √|V| / log |V|` admits simple paths `P : ∀ p : M, G.Path p.1.1 p.1.2` of hop length
at most `C * log |V|` and edge congestion at most `2 * C` on every edge of `G`. -/
theorem broder_frieze_upfal_sublinear_matching_routing.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (M : Finset (V × V)), IsPartialMatching M →
          (#M : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) →
          ∃ P : ∀ p : M, G.Path p.1.1 p.1.2,
            (∀ p : M, ((P p).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ p : M, (P p).1.edges.count e : ℕ) : ℝ) ≤ 2 * C := by
  obtain ⟨C, hC, hBFU⟩ := broder_frieze_upfal_sparse_routing.{u} d hβ
  refine ⟨C, hC, fun {V} _ _ G _ hreg hexp hn M hM hM_le ↦ ?_⟩
  by_cases hne : M.Nonempty
  · have hK : 1 ≤ #M := card_pos.mpr hne
    let eM : M ≃ Fin #M := Fintype.equivFin M |>.trans (Equiv.cast (by simp))
    obtain ⟨P₀, hlen₀, hcong₀⟩ := hBFU G hreg hexp hn #M hK 1
      (fun i ↦ (eM.symm i).1.1) (fun i ↦ (eM.symm i).1.2)
      (vertexPairParticipation_matching_equiv_le_one hM eM)
    obtain ⟨P, hlenP, hsumP⟩ := reindex_matching_paths eM P₀
    have hbfu_le := bfuEdgeCongestionBound_sublinear_le_two hn hK hM_le
    refine ⟨P, fun p ↦ (hlenP p ▸ hlen₀ (eM p)), fun e he ↦ ?_⟩
    rw [hsumP e]
    exact (hcong₀ e he).trans ((mul_le_mul_of_nonneg_left hbfu_le hC.le).trans_eq (mul_comm C 2))
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun p ↦ (notMem_empty p.1 p.2).elim, fun p ↦ (notMem_empty p.1 p.2).elim,
      fun _ _ ↦ ?_⟩
    simp only [univ_eq_empty, sum_empty, Nat.cast_zero]
    linarith

/-- **Broder--Frieze--Upfal Near-Linear Partial-Matching Routing (`O_{d,β}(log log n)`
congestion)**: for every degree `d : ℕ` and `0 < β`, there exists `0 < C` such that on every finite
`d`-regular `β`-edge-expander `G` on `3 ≤ Fintype.card V` vertices, every partial matching `M`
satisfying `(#M : ℝ) ≤ |V| / (4 * log |V|)` admits simple paths `P : ∀ p : M, G.Path p.1.1 p.1.2`
of hop length at most `C * log |V|` and edge congestion bounded simultaneously by
`C * (2 + log (log |V|) / log 4)` and `28 * C * log (log |V|)`. -/
theorem broder_frieze_upfal_nearLinear_matching_routing.{u} (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → G.IsEdgeExpander β → 3 ≤ Fintype.card V →
        ∀ (M : Finset (V × V)), IsPartialMatching M →
          (#M : ℝ) ≤ (Fintype.card V : ℝ) / (4 * Real.log (Fintype.card V : ℝ)) →
          ∃ P : ∀ p : M, G.Path p.1.1 p.1.2,
            (∀ p : M, ((P p).1.length : ℝ) ≤ C * Real.log (Fintype.card V : ℝ)) ∧
            (∀ e ∈ G.edgeFinset,
              ((∑ p : M, (P p).1.edges.count e : ℕ) : ℝ) ≤
                C * (2 + Real.log (Real.log (Fintype.card V : ℝ)) / Real.log 4)) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ p : M, (P p).1.edges.count e : ℕ) : ℝ) ≤
                28 * C * Real.log (Real.log (Fintype.card V : ℝ)) := by
  obtain ⟨C, hC, hBFU⟩ := broder_frieze_upfal_sparse_routing.{u} d hβ
  refine ⟨C, hC, fun {V} _ _ G _ hreg hexp hn M hM hM_le ↦ ?_⟩
  have hL_pos : 0 < Real.log (Real.log (Fintype.card V : ℝ)) :=
    Real.log_pos (one_lt_log_of_three_le hn)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases hne : M.Nonempty
  · have hK : 1 ≤ #M := card_pos.mpr hne
    let eM : M ≃ Fin #M := Fintype.equivFin M |>.trans (Equiv.cast (by simp))
    obtain ⟨P₀, hlen₀, hcong₀⟩ := hBFU G hreg hexp hn #M hK 1
      (fun i ↦ (eM.symm i).1.1) (fun i ↦ (eM.symm i).1.2)
      (vertexPairParticipation_matching_equiv_le_one hM eM)
    obtain ⟨P, hlenP, hsumP⟩ := reindex_matching_paths eM P₀
    obtain ⟨hbfu1, hbfu2⟩ := bfuEdgeCongestionBound_nearLinear_le hn hK hM_le
    refine ⟨P, fun p ↦ (hlenP p ▸ hlen₀ (eM p)), fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [hsumP e]
      exact (hcong₀ e he).trans (mul_le_mul_of_nonneg_left hbfu1 hC.le)
    · rw [hsumP e]
      exact (hcong₀ e he).trans ((mul_le_mul_of_nonneg_left hbfu2 hC.le).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun p ↦ (notMem_empty p.1 p.2).elim, fun p ↦ (notMem_empty p.1 p.2).elim,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · simp only [univ_eq_empty, sum_empty, Nat.cast_zero]
      positivity
    · simp only [univ_eq_empty, sum_empty, Nat.cast_zero]
      positivity

end BroderFriezeUpfal

/-! ### 3. Chuzhoy--Leighton--Rao Hop-Bounded Partial-Matching Routing -/

section ChuzhoyShortPathRouting

/-- **Chuzhoy--Leighton--Rao Hop-Bounded Partial-Matching Routing** (Chuzhoy 2016; Leighton and Rao
1999): there exist universal constants `0 < C_len` and `0 < C_cong` such that on every finite
simple graph `G` with `2 ≤ Fintype.card V` that is a `β`-edge-expander for `0 < β ≤ 1`, every
partial matching `M` on `V` admits `⌈log |V|⌉₊` simple paths per pair `p : M` of hop length at
most `C_len * G.maxDegree * log |V| / β` and total edge congestion at most
`C_cong * (log |V|) ^ 2 / β` on every edge of `G`. -/
theorem chuzhoy_short_path_matching_routing.{u} :
    ∃ C_len C_cong : ℝ, 0 < C_len ∧ 0 < C_cong ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {β : ℝ}, 0 < β → β ≤ 1 → G.IsEdgeExpander β → 2 ≤ Fintype.card V →
        ∀ (M : Finset (V × V)), IsPartialMatching M →
          ∃ P : (p : M) → Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊ → G.Path p.1.1 p.1.2,
            (∀ p k, ((P p k).1.length : ℝ) ≤
              C_len * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ p : M, ∑ k : Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊,
                (P p k).1.edges.count e : ℕ) : ℝ) ≤
                C_cong * (Real.log (Fintype.card V : ℝ)) ^ 2 / β :=
  ⟨49316, 37024, by norm_num, by norm_num,
    fun {V} _ _ _ _ {β} hβ hβ1 hexp hn _ hM ↦
      hexp.exists_short_partialMatching_ceilLog_paths hβ hβ1 hn hM⟩

/-- **Chuzhoy--Leighton--Rao Hop-Bounded Partial-Matching Routing for Arbitrary `0 < β`**:
clamping the expansion parameter `β` to `min β 1` extends `chuzhoy_short_path_matching_routing` to
every finite `β`-edge-expander (`0 < β`) on `2 ≤ Fintype.card V` vertices without assuming `β ≤ 1`,
yielding `⌈log |V|⌉₊` simple paths per pair `p : M` of hop length at most
`C_len * G.maxDegree * log |V| / min β 1` and total edge congestion at most
`C_cong * (log |V|) ^ 2 / min β 1`. -/
theorem chuzhoy_short_path_matching_routing_min_one.{u} :
    ∃ C_len C_cong : ℝ, 0 < C_len ∧ 0 < C_cong ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {β : ℝ}, 0 < β → G.IsEdgeExpander β → 2 ≤ Fintype.card V →
        ∀ (M : Finset (V × V)), IsPartialMatching M →
          ∃ P : (p : M) → Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊ → G.Path p.1.1 p.1.2,
            (∀ p k, ((P p k).1.length : ℝ) ≤
              C_len * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / min β 1) ∧
            ∀ e ∈ G.edgeFinset,
              ((∑ p : M, ∑ k : Fin ⌈Real.log (Fintype.card V : ℝ)⌉₊,
                (P p k).1.edges.count e : ℕ) : ℝ) ≤
                C_cong * (Real.log (Fintype.card V : ℝ)) ^ 2 / min β 1 := by
  obtain ⟨C_len, C_cong, hC_len, hC_cong, hChuzhoy⟩ := chuzhoy_short_path_matching_routing.{u}
  refine ⟨C_len, C_cong, hC_len, hC_cong,
    fun {V} _ _ G _ {β} hβ hexp hn M hM ↦
      hChuzhoy G (lt_min hβ zero_lt_one) (min_le_right β 1) (hexp.mono (min_le_left β 1)) hn M hM⟩

end ChuzhoyShortPathRouting

end SimpleGraph
