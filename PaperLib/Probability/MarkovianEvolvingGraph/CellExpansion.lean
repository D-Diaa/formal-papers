/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.MarkovianEvolvingGraph.FloodingExpansion
public import PaperLib.Probability.MarkovianEvolvingGraph.GridWalk

import Mathlib.Tactic.Positivity

/-!
# Cell-Partition Density Concentration and Two-Regime Geometric Node Expansion

This module develops the discrete `M × M` cell-partition method on `GridPoint K` and establishes
high-probability two-regime vertex expansion for random geometric snapshots under the stationary
product walker law `walkersStationary`:

1. **Discrete `M × M` cell partition and cell adjacency (`SimpleGraph.gridCell1D`,
   `SimpleGraph.gridCell`, `SimpleGraph.cellFinset`, `SimpleGraph.CellAdj`)**: partitions
   `Fin (K + 1) × Fin (K + 1)` into `M × M` congruent integer cells with uniform cardinality ratio
   `[(K + 1)^2 / (4 M^2), 4 (K + 1)^2 / M^2]` when `2 * M ≤ K + 1`, and proves that points in
   `l₁`-adjacent (or identical) cells lie at Euclidean distance at most `R` whenever
   `3 * ((K + 1) * ε) ≤ M * R`.
2. **Stationary cell occupancy concentration (`SimpleGraph.IsBalancedCellConfig`,
   `SimpleGraph.walkersStationary_real_isBalancedCellConfig_ge`)**: combines the universal
   `16`-factor stationary grid uniformity bound with multiplicative Chernoff bounds to prove that
   every cell simultaneously contains between `|V| / (128 M^2)` and `128 |V| / M^2` walkers with
   probability at least `1 - 1 / |V| ^ 3`.
3. **Deterministic and stationary two-regime geometric expansion
   (`SimpleGraph.isNodeExpander_small_of_isBalancedCellConfig`,
   `SimpleGraph.isNodeExpander_large_of_isBalancedCellConfig`,
   `SimpleGraph.geomExpansionRate`,
   `SimpleGraph.walkersStationary_real_forall_isNodeExpander_ge`,
   `SimpleGraph.walkersStationary_real_unitDensity_isNodeExpander_ge`)**: proves local clique-like
   `O(1 / m)` expansion for small subsets via same-cell neighbors and `O(1 / √m)` perimeter
   expansion for large subsets via black/white/gray row-column analysis on `M × M` cells, yielding
   stationary expansion for arbitrary density `δ > 0` and unit density `δ = 1`.

## Main declarations

* `SimpleGraph.gridCell1D`, `SimpleGraph.gridCell`, `SimpleGraph.cell1DFinset`,
  `SimpleGraph.cellFinset`, `SimpleGraph.card_cellFinset_bounds`, `SimpleGraph.CellAdj`,
  `SimpleGraph.dist_gridEmbed_le_of_cellAdj`, `SimpleGraph.geometricSnapshot_adj_of_cellAdj`.
* `SimpleGraph.cellVertices`, `SimpleGraph.IsBalancedCellConfig`,
  `SimpleGraph.gridMoveStationary_real_cellFinset_bounds`,
  `SimpleGraph.walkersStationary_real_isBalancedCellConfig_ge`.
* `SimpleGraph.isNodeExpander_small_of_isBalancedCellConfig`,
  `SimpleGraph.isNodeExpander_large_of_isBalancedCellConfig`,
  `SimpleGraph.geomCellCount`, `SimpleGraph.geomCellCount_def`, `SimpleGraph.geomExpansionRate`,
  `SimpleGraph.geomExpansionRate_pos`, `SimpleGraph.geomExpansionRate_anti`,
  `SimpleGraph.walkersStationary_real_forall_isNodeExpander_ge`,
  `SimpleGraph.walkersStationary_real_unitDensity_isNodeExpander_ge`,
  `SimpleGraph.cellExpansion_nontrivial_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Discrete `M × M` cell partition and cell-adjacency distance bounds -/

section CellGeometry

/-- One-dimensional discrete cell index `⌊i * M / (K + 1)⌋ ∈ Fin M` for `i ∈ Fin (K + 1)`. -/
def gridCell1D (K M : ℕ) (hM : 0 < M) (i : Fin (K + 1)) : Fin M :=
  ⟨(i.1 * M) / (K + 1), Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right i.2 hM)⟩

/-- Definitional unfolding of `(gridCell1D K M hM i).1`. -/
@[simp]
theorem coe_gridCell1D (K M : ℕ) (hM : 0 < M) (i : Fin (K + 1)) :
    (gridCell1D K M hM i : ℕ) = (i.1 * M) / (K + 1) :=
  rfl

/-- Two-dimensional cell assignment `GridPoint K → Fin M × Fin M`. -/
def gridCell (K M : ℕ) (hM : 0 < M) (x : GridPoint K) : Fin M × Fin M :=
  (gridCell1D K M hM x.1, gridCell1D K M hM x.2)

/-- Definitional unfolding of `gridCell`. -/
theorem gridCell_def (K M : ℕ) (hM : 0 < M) (x : GridPoint K) :
    gridCell K M hM x = (gridCell1D K M hM x.1, gridCell1D K M hM x.2) :=
  rfl

/-- One-dimensional cell fiber `{i : Fin (K + 1) | gridCell1D K M hM i = q}`. -/
def cell1DFinset (K M : ℕ) (hM : 0 < M) (q : Fin M) : Finset (Fin (K + 1)) :=
  Finset.univ.filter fun i ↦ gridCell1D K M hM i = q

/-- Two-dimensional cell fiber `{x : GridPoint K | gridCell K M hM x = Q}`. -/
def cellFinset (K M : ℕ) (hM : 0 < M) (Q : Fin M × Fin M) : Finset (GridPoint K) :=
  Finset.univ.filter fun x ↦ gridCell K M hM x = Q

/-- Membership in `cellFinset K M hM Q` iff `gridCell K M hM x = Q`. -/
@[simp]
theorem mem_cellFinset_iff {K M : ℕ} {hM : 0 < M} {Q : Fin M × Fin M} {x : GridPoint K} :
    x ∈ cellFinset K M hM Q ↔ gridCell K M hM x = Q := by
  simp only [cellFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma ceil_div_le_iff {A M t : ℕ} (hM : 0 < M) :
    (A + M - 1) / M ≤ t ↔ A ≤ t * M := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hM, Nat.succ_mul]
  rcases Nat.eq_zero_or_pos A with rfl | hA <;> omega

private lemma card_cell1DFinset_bounds {K M : ℕ} (hM : 0 < M) (h2M : 2 * M ≤ K + 1)
    (q : Fin M) :
    K + 1 ≤ 2 * M * (cell1DFinset K M hM q).card ∧
      M * (cell1DFinset K M hM q).card ≤ 2 * (K + 1) := by
  let N : ℕ := K + 1
  have hN_pos : 0 < N := Nat.succ_pos K
  set lo : ℕ := (q.1 * N + M - 1) / M
  set hi : ℕ := ((q.1 + 1) * N + M - 1) / M
  have himg : (cell1DFinset K M hM q).image Fin.val = Finset.Ico lo hi := by
    ext t
    simp only [cell1DFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, coe_gridCell1D, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hdiv, rfl⟩
      have h1 : q.1 * N ≤ i.1 * M := by
        rw [← hdiv]; exact Nat.div_mul_le_self (i.1 * M) N
      have h2 : i.1 * M < (q.1 + 1) * N := by
        rw [← hdiv]; exact (Nat.div_lt_iff_lt_mul hN_pos).mp (Nat.lt_succ_self _)
      exact ⟨(ceil_div_le_iff hM).mpr h1,
        not_le.mp fun hge ↦ not_le_of_gt h2 ((ceil_div_le_iff hM).mp hge)⟩
    · rintro ⟨hlo, hhi⟩
      have h1 : q.1 * N ≤ t * M := (ceil_div_le_iff hM).mp hlo
      have h2 : t * M < (q.1 + 1) * N :=
        not_le.mp fun hge ↦ not_le_of_gt hhi ((ceil_div_le_iff hM).mpr hge)
      have htN : t < N := by
        have hlt : t * M < N * M := by
          calc t * M < (q.1 + 1) * N := h2
            _ ≤ M * N := Nat.mul_le_mul_right N q.2
            _ = N * M := Nat.mul_comm M N
        exact (Nat.mul_lt_mul_right hM).mp hlt
      refine ⟨⟨t, htN⟩, ?_, rfl⟩
      exact Nat.le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hN_pos).mpr h2))
        ((Nat.le_div_iff_mul_le hN_pos).mpr h1)
  have hcard_eq : (cell1DFinset K M hM q).card = hi - lo := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  have hlo_ge : q.1 * N ≤ lo * M := (ceil_div_le_iff hM).mp le_rfl
  have hlo_le : lo * M ≤ q.1 * N + M - 1 := Nat.div_mul_le_self (q.1 * N + M - 1) M
  have hhi_ge : (q.1 + 1) * N ≤ hi * M := (ceil_div_le_iff hM).mp le_rfl
  have hhi_le : hi * M ≤ (q.1 + 1) * N + M - 1 := Nat.div_mul_le_self ((q.1 + 1) * N + M - 1) M
  have hlo_le_hi : lo ≤ hi := (ceil_div_le_iff hM).mpr (by
    calc q.1 * N ≤ (q.1 + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ _)
      _ ≤ hi * M := hhi_ge)
  have hsub_mul : M * (hi - lo) = hi * M - lo * M := by rw [mul_comm, Nat.sub_mul]
  rw [hcard_eq]
  have hq1_mul : (q.1 + 1) * N = q.1 * N + N := Nat.succ_mul q.1 N
  have hassoc : 2 * M * (hi - lo) = 2 * (M * (hi - lo)) := Nat.mul_assoc 2 M (hi - lo)
  omega

/-- Uniform cell cardinality bounds: whenever `0 < M` and `2 * M ≤ K + 1`, every cell
`cellFinset K M hM Q` has size in `[(K + 1)^2 / (4 M^2), 4 (K + 1)^2 / M^2]`. -/
theorem card_cellFinset_bounds {K M : ℕ} (hM : 0 < M) (h2M : 2 * M ≤ K + 1)
    (Q : Fin M × Fin M) :
    (K + 1) ^ 2 ≤ 4 * M ^ 2 * (cellFinset K M hM Q).card ∧
      M ^ 2 * (cellFinset K M hM Q).card ≤ 4 * (K + 1) ^ 2 := by
  have hprod : cellFinset K M hM Q = cell1DFinset K M hM Q.1 ×ˢ cell1DFinset K M hM Q.2 := by
    ext ⟨a, b⟩
    simp [cellFinset, cell1DFinset, gridCell, Prod.ext_iff]
  have hcard : (cellFinset K M hM Q).card =
      (cell1DFinset K M hM Q.1).card * (cell1DFinset K M hM Q.2).card := by
    rw [hprod, Finset.card_product]
  obtain ⟨h1_lo, h1_hi⟩ := card_cell1DFinset_bounds hM h2M Q.1
  obtain ⟨h2_lo, h2_hi⟩ := card_cell1DFinset_bounds hM h2M Q.2
  rw [hcard]
  constructor
  · calc (K + 1) ^ 2 = (K + 1) * (K + 1) := sq (K + 1)
      _ ≤ (2 * M * (cell1DFinset K M hM Q.1).card) *
            (2 * M * (cell1DFinset K M hM Q.2).card) := Nat.mul_le_mul h1_lo h2_lo
      _ = 4 * M ^ 2 * ((cell1DFinset K M hM Q.1).card * (cell1DFinset K M hM Q.2).card) := by ring
  · calc M ^ 2 * ((cell1DFinset K M hM Q.1).card * (cell1DFinset K M hM Q.2).card)
        = (M * (cell1DFinset K M hM Q.1).card) * (M * (cell1DFinset K M hM Q.2).card) := by ring
      _ ≤ (2 * (K + 1)) * (2 * (K + 1)) := Nat.mul_le_mul h1_hi h2_hi
      _ = 4 * (K + 1) ^ 2 := by ring

/-- Two cells `Q, Q' : Fin M × Fin M` are `l₁`-adjacent (or equal): they share one coordinate and
differ by at most `1` in the other coordinate. -/
def CellAdj {M : ℕ} (Q Q' : Fin M × Fin M) : Prop :=
  (Q.1 = Q'.1 ∧ Int.natAbs ((Q.2 : ℤ) - (Q'.2 : ℤ)) ≤ 1) ∨
    (Q.2 = Q'.2 ∧ Int.natAbs ((Q.1 : ℤ) - (Q'.1 : ℤ)) ≤ 1)

/-- Reflexivity of `CellAdj`. -/
theorem CellAdj.refl {M : ℕ} (Q : Fin M × Fin M) : CellAdj Q Q :=
  Or.inl ⟨rfl, by simp⟩

/-- Symmetry of `CellAdj`. -/
theorem CellAdj.symm {M : ℕ} {Q Q' : Fin M × Fin M} (h : CellAdj Q Q') : CellAdj Q' Q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, by omega⟩
  · exact Or.inr ⟨h1.symm, by omega⟩

private lemma coord_diff_le_of_cell_diff {K M : ℕ} (hM : 0 < M) {i j : Fin (K + 1)} {d : ℕ}
    (hd : Int.natAbs (((gridCell1D K M hM i : ℕ) : ℤ) - ((gridCell1D K M hM j : ℕ) : ℤ)) ≤ d) :
    |(i.1 : ℝ) - (j.1 : ℝ)| * (M : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
  let N : ℕ := K + 1
  have hN_pos : 0 < N := Nat.succ_pos K
  let qi : ℕ := (i.1 * M) / N
  let qj : ℕ := (j.1 * M) / N
  have hi_lo : qi * N ≤ i.1 * M := Nat.div_mul_le_self (i.1 * M) N
  have hi_hi : i.1 * M < (qi + 1) * N := (Nat.div_lt_iff_lt_mul hN_pos).mp (Nat.lt_succ_self _)
  have hj_lo : qj * N ≤ j.1 * M := Nat.div_mul_le_self (j.1 * M) N
  have hj_hi : j.1 * M < (qj + 1) * N := (Nat.div_lt_iff_lt_mul hN_pos).mp (Nat.lt_succ_self _)
  have hqd : Int.natAbs ((qi : ℤ) - (qj : ℤ)) ≤ d := hd
  rcases le_total i.1 j.1 with hij | hji
  · have hdiff_nat : (j.1 - i.1) * M ≤ (d + 1) * N := by
      have hqj_le : qj ≤ qi + d := by omega
      have h1 : j.1 * M < (qi + d + 1) * N :=
        lt_of_lt_of_le hj_hi (Nat.mul_le_mul_right N (by omega))
      have h2 : (j.1 - i.1) * M = j.1 * M - i.1 * M := Nat.sub_mul j.1 i.1 M
      have h3 : (qi + d + 1) * N = qi * N + (d + 1) * N := by ring
      omega
    have habs : |(i.1 : ℝ) - (j.1 : ℝ)| = ((j.1 - i.1 : ℕ) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij)), Nat.cast_sub hij]; ring
    rw [habs]
    exact_mod_cast hdiff_nat
  · have hdiff_nat : (i.1 - j.1) * M ≤ (d + 1) * N := by
      have hqi_le : qi ≤ qj + d := by omega
      have h1 : i.1 * M < (qj + d + 1) * N :=
        lt_of_lt_of_le hi_hi (Nat.mul_le_mul_right N (by omega))
      have h2 : (i.1 - j.1) * M = i.1 * M - j.1 * M := Nat.sub_mul i.1 j.1 M
      have h3 : (qj + d + 1) * N = qj * N + (d + 1) * N := by ring
      omega
    have habs : |(i.1 : ℝ) - (j.1 : ℝ)| = ((i.1 - j.1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji)), Nat.cast_sub hji]
    rw [habs]
    exact_mod_cast hdiff_nat

private lemma sq_scaled_coord_le {K M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 ≤ ε)
    {i j : Fin (K + 1)} {d : ℕ}
    (hd : Int.natAbs (((gridCell1D K M hM i : ℕ) : ℤ) - ((gridCell1D K M hM j : ℕ) : ℤ)) ≤ d) :
    (((i.1 : ℝ) * ε - (j.1 : ℝ) * ε) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ) ≤
      (((d + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) * ε)) ^ (2 : ℕ) := by
  have hc := mul_le_mul_of_nonneg_right (coord_diff_le_of_cell_diff hM hd) hε
  have hrew1 : (((i.1 : ℝ) * ε - (j.1 : ℝ) * ε) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ) =
      (|(i.1 : ℝ) - (j.1 : ℝ)| * (M : ℝ) * ε) ^ (2 : ℕ) := by
    calc (((i.1 : ℝ) * ε - (j.1 : ℝ) * ε) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ)
        = ((i.1 : ℝ) - (j.1 : ℝ)) ^ (2 : ℕ) * ((M : ℝ) * ε) ^ (2 : ℕ) := by ring
      _ = |(i.1 : ℝ) - (j.1 : ℝ)| ^ (2 : ℕ) * ((M : ℝ) * ε) ^ (2 : ℕ) := by rw [sq_abs]
      _ = (|(i.1 : ℝ) - (j.1 : ℝ)| * (M : ℝ) * ε) ^ (2 : ℕ) := by ring
  have hrew2 : ((d + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * ε =
      ((d + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) * ε) := by ring
  rw [hrew1, ← hrew2]
  exact pow_le_pow_left₀ (by positivity) hc 2

/-- Any two grid points in `l₁`-adjacent (or identical) cells have Euclidean distance at most `R`
whenever `0 ≤ ε` and `3 * ((K + 1) * ε) ≤ M * R`. -/
theorem dist_gridEmbed_le_of_cellAdj {K M : ℕ} (hM : 0 < M) {ε R : ℝ} (hε : 0 ≤ ε)
    (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R) {x y : GridPoint K}
    (hadj : CellAdj (gridCell K M hM x) (gridCell K M hM y)) :
    Dist.dist (gridEmbed ε x) (gridEmbed ε y) ≤ R := by
  have hMR_nn : 0 ≤ (M : ℝ) * R := le_trans (by positivity) hMR
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hR_nn : 0 ≤ R := nonneg_of_mul_nonneg_right hMR_nn hM_pos
  set L : ℝ := ((K + 1 : ℕ) : ℝ) * ε
  have h3L : 9 * L ^ (2 : ℕ) ≤ (R * (M : ℝ)) ^ (2 : ℕ) := by
    calc 9 * L ^ (2 : ℕ) = (3 * L) ^ (2 : ℕ) := by ring
      _ ≤ ((M : ℝ) * R) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hMR 2
      _ = (R * (M : ℝ)) ^ (2 : ℕ) := by ring
  have hsq_M : (Dist.dist (gridEmbed ε x) (gridEmbed ε y)) ^ (2 : ℕ) * (M : ℝ) ^ (2 : ℕ) ≤
      (R * (M : ℝ)) ^ (2 : ℕ) := by
    rw [sq_dist_gridEmbed, add_mul]
    have hL2_nn : 0 ≤ L ^ (2 : ℕ) := by positivity
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hd1 : Int.natAbs (((gridCell1D K M hM x.1 : ℕ) : ℤ) -
          ((gridCell1D K M hM y.1 : ℕ) : ℤ)) ≤ 0 := by
        change Int.natAbs ((((gridCell K M hM x).1 : ℕ) : ℤ) -
          (((gridCell K M hM y).1 : ℕ) : ℤ)) ≤ 0
        rw [h1]; simp
      have hs1 := sq_scaled_coord_le hM hε (i := x.1) (j := y.1) (d := 0) hd1
      have hs2 := sq_scaled_coord_le hM hε (i := x.2) (j := y.2) (d := 1) h2
      have hc1 : (((0 + 1 : ℕ) : ℝ) * L) ^ (2 : ℕ) = L ^ (2 : ℕ) := by push_cast; ring
      have hc2 : (((1 + 1 : ℕ) : ℝ) * L) ^ (2 : ℕ) = 4 * L ^ (2 : ℕ) := by push_cast; ring
      rw [hc1] at hs1; rw [hc2] at hs2
      linarith
    · have hd2 : Int.natAbs (((gridCell1D K M hM x.2 : ℕ) : ℤ) -
          ((gridCell1D K M hM y.2 : ℕ) : ℤ)) ≤ 0 := by
        change Int.natAbs ((((gridCell K M hM x).2 : ℕ) : ℤ) -
          (((gridCell K M hM y).2 : ℕ) : ℤ)) ≤ 0
        rw [h2]; simp
      have hs2 := sq_scaled_coord_le hM hε (i := x.2) (j := y.2) (d := 0) hd2
      have hs1 := sq_scaled_coord_le hM hε (i := x.1) (j := y.1) (d := 1) h1
      have hc2 : (((0 + 1 : ℕ) : ℝ) * L) ^ (2 : ℕ) = L ^ (2 : ℕ) := by push_cast; ring
      have hc1 : (((1 + 1 : ℕ) : ℝ) * L) ^ (2 : ℕ) = 4 * L ^ (2 : ℕ) := by push_cast; ring
      rw [hc2] at hs2; rw [hc1] at hs1
      linarith
  have hprod_le : Dist.dist (gridEmbed ε x) (gridEmbed ε y) * (M : ℝ) ≤ R * (M : ℝ) := by
    have hsq_prod : (Dist.dist (gridEmbed ε x) (gridEmbed ε y) * (M : ℝ)) ^ (2 : ℕ) ≤
        (R * (M : ℝ)) ^ (2 : ℕ) := by
      calc (Dist.dist (gridEmbed ε x) (gridEmbed ε y) * (M : ℝ)) ^ (2 : ℕ)
          = (Dist.dist (gridEmbed ε x) (gridEmbed ε y)) ^ (2 : ℕ) * (M : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ (R * (M : ℝ)) ^ (2 : ℕ) := hsq_M
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hR_nn hM_pos.le) hsq_prod
  exact le_of_mul_le_mul_right hprod_le hM_pos

/-- Distinct vertices occupying `l₁`-adjacent (or identical) cells are adjacent in
`geometricSnapshot ε R P` whenever `0 ≤ ε` and `3 * ((K + 1) * ε) ≤ M * R`. -/
theorem geometricSnapshot_adj_of_cellAdj {V : Type*} {K M : ℕ} (hM : 0 < M) {ε R : ℝ}
    (hε : 0 ≤ ε) (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R)
    {P : V → GridPoint K} {u v : V} (hne : u ≠ v)
    (hadj : CellAdj (gridCell K M hM (P u)) (gridCell K M hM (P v))) :
    (geometricSnapshot ε R P).Adj u v := by
  rw [geometricSnapshot_adj]
  exact ⟨hne, dist_gridEmbed_le_of_cellAdj hM hε hMR hadj⟩

end CellGeometry

/-! ### 2. Stationary cell occupancy concentration -/

section StationaryCellDensity

/-- Finset of vertices whose walker position in `P` belongs to cell `Q : Fin M × Fin M`. -/
def cellVertices {V : Type*} [Fintype V] {K M : ℕ} (hM : 0 < M)
    (P : V → GridPoint K) (Q : Fin M × Fin M) : Finset V :=
  Finset.univ.filter fun v ↦ gridCell K M hM (P v) = Q

/-- Membership in `cellVertices hM P Q` iff `gridCell K M hM (P v) = Q`. -/
@[simp]
theorem mem_cellVertices_iff {V : Type*} [Fintype V] {K M : ℕ} {hM : 0 < M}
    {P : V → GridPoint K} {Q : Fin M × Fin M} {v : V} :
    v ∈ cellVertices hM P Q ↔ gridCell K M hM (P v) = Q := by
  simp only [cellVertices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Balanced cell-occupancy event: every cell `Q : Fin M × Fin M` contains between
`|V| / (128 M^2)` and `128 |V| / M^2` vertices. -/
def IsBalancedCellConfig {V : Type*} [Fintype V] {K M : ℕ} (hM : 0 < M)
    (P : V → GridPoint K) : Prop :=
  ∀ Q : Fin M × Fin M,
    (Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) ≤ ((cellVertices hM P Q).card : ℝ) ∧
      ((cellVertices hM P Q).card : ℝ) ≤ 128 * (Fintype.card V : ℝ) / (M : ℝ) ^ (2 : ℕ)

/-- Single-walker stationary cell-hit probability bounds: whenever `0 < M`, `2 * M ≤ K + 1`, and
`0 ≤ r`, `(gridMoveStationary K ε r).real (cellFinset K M hM Q)` lies in `[1 / (64 M^2), 64 / M^2]`.
-/
theorem gridMoveStationary_real_cellFinset_bounds {K M : ℕ} (hM : 0 < M) (h2M : 2 * M ≤ K + 1)
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (Q : Fin M × Fin M) :
    1 / (64 * (M : ℝ) ^ (2 : ℕ)) ≤
      (gridMoveStationary K ε r).real (cellFinset K M hM Q : Set (GridPoint K)) ∧
      (gridMoveStationary K ε r).real (cellFinset K M hM Q : Set (GridPoint K)) ≤
        64 / (M : ℝ) ^ (2 : ℕ) := by
  rw [← sum_measureReal_singleton]
  obtain ⟨hc_lo, hc_hi⟩ := card_cellFinset_bounds hM h2M Q
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by positivity
  have hc_loR : ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      4 * (M : ℝ) ^ (2 : ℕ) * ((cellFinset K M hM Q).card : ℝ) := by exact_mod_cast hc_lo
  have hc_hiR : (M : ℝ) ^ (2 : ℕ) * ((cellFinset K M hM Q).card : ℝ) ≤
      4 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by exact_mod_cast hc_hi
  constructor
  · have hpt : ∀ x ∈ cellFinset K M hM Q,
        1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ (gridMoveStationary K ε r).real {x} :=
      fun x _ ↦ (gridMoveStationary_real_singleton_bounds ε hr x).1
    calc 1 / (64 * (M : ℝ) ^ (2 : ℕ))
        ≤ ((cellFinset K M hM Q).card : ℝ) * (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
          rw [div_le_iff₀ (by positivity)]
          have hrew : ((cellFinset K M hM Q).card : ℝ) *
              (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) * (64 * (M : ℝ) ^ (2 : ℕ)) =
              (4 * (M : ℝ) ^ (2 : ℕ) * ((cellFinset K M hM Q).card : ℝ)) /
                (((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by ring
          rw [hrew, one_le_div hK_pos]
          exact hc_loR
      _ = ∑ _x ∈ cellFinset K M hM Q, (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ cellFinset K M hM Q, (gridMoveStationary K ε r).real {x} :=
          Finset.sum_le_sum hpt
  · have hpt : ∀ x ∈ cellFinset K M hM Q,
        (gridMoveStationary K ε r).real {x} ≤ 16 / ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
      fun x _ ↦ (gridMoveStationary_real_singleton_bounds ε hr x).2
    calc ∑ x ∈ cellFinset K M hM Q, (gridMoveStationary K ε r).real {x}
        ≤ ∑ _x ∈ cellFinset K M hM Q, (16 / ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
          Finset.sum_le_sum hpt
      _ = ((cellFinset K M hM Q).card : ℝ) * (16 / ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 / (M : ℝ) ^ (2 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]
          have hrew : ((cellFinset K M hM Q).card : ℝ) *
              (16 / ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ) =
              16 * ((M : ℝ) ^ (2 : ℕ) * ((cellFinset K M hM Q).card : ℝ)) /
                (((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by ring
          rw [hrew, div_le_iff₀ hK_pos]
          linarith

private lemma one_eighth_lt_bennettRate_neg_half :
    (1 / 8 : ℝ) < ProbabilityTheory.bennettRate (-((1 / 2 : ℝ))) := by
  rw [ProbabilityTheory.bennettRate_def]
  have hexp : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hlog2 : Real.log 2 < 3 / 4 := (Real.log_lt_iff_lt_exp two_pos).mpr hexp
  have hlog_half : Real.log (1 + -((1 / 2 : ℝ))) = -Real.log 2 := by
    rw [show (1 + -((1 / 2 : ℝ))) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlog_half]
  linarith

private lemma single_cell_bad_prob_le {V : Type*} [Fintype V] {K M : ℕ} (hM : 0 < M)
    (h2M : 2 * M ≤ K + 1) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (hn2 : 2 ≤ Fintype.card V)
    (hM_log : 4096 * (M : ℝ) ^ (2 : ℕ) * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ))
    (Q : Fin M × Fin M) :
    (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ¬ ((Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) ≤
                ((cellVertices hM P Q).card : ℝ) ∧
              ((cellVertices hM P Q).card : ℝ) ≤
                128 * (Fintype.card V : ℝ) / (M : ℝ) ^ (2 : ℕ))} ≤
      2 / (Fintype.card V : ℝ) ^ (5 : ℕ) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let ind1 : GridPoint K → ℝ := fun x ↦ if gridCell K M hM x = Q then 1 else 0
  let X : V → (V → GridPoint K) → ℝ := fun v P ↦ ind1 (P v)
  have hind : iIndepFun X (walkersStationary V K ε r) := by
    rw [walkersStationary_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_meas : ∀ v ∈ (Finset.univ : Finset V),
      AEMeasurable (X v) (walkersStationary V K ε r) := by
    intro v _
    have hm1 : Measurable ind1 := Measurable.of_discrete
    have hm2 : Measurable (fun P : V → GridPoint K ↦ P v) := measurable_pi_apply v
    exact (hm1.comp hm2).aemeasurable
  have hX01 : ∀ v ∈ (Finset.univ : Finset V),
      ∀ᵐ P ∂(walkersStationary V K ε r), X v P ∈ Set.Icc (0 : ℝ) 1 :=
    fun v _ ↦ Filter.Eventually.of_forall fun P ↦ by
      dsimp only [X, ind1]; split_ifs <;> constructor <;> norm_num
  have hsum_X : ∀ P : V → GridPoint K,
      ∑ v ∈ (Finset.univ : Finset V), X v P = ((cellVertices hM P Q).card : ℝ) := fun P ↦ by
    simp [X, ind1, cellVertices, Finset.sum_boole]
  have hint_single : ∀ v : V,
      ∫ P, X v P ∂(walkersStationary V K ε r) =
        (gridMoveStationary K ε r).real (cellFinset K M hM Q : Set (GridPoint K)) := fun v ↦ by
    have hmp : MeasurePreserving (Function.eval v) (walkersStationary V K ε r)
        (gridMoveStationary K ε r) := by
      rw [walkersStationary_def]
      exact MeasureTheory.measurePreserving_eval _ v
    have hind_eq : X v = ((Function.eval v) ⁻¹'
        (cellFinset K M hM Q : Set (GridPoint K))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext P; simp [X, ind1, Set.indicator]
    rw [hind_eq, integral_indicator_const _
      ((measurable_pi_apply v) MeasurableSet.of_discrete), smul_eq_mul, mul_one,
      ← map_measureReal_apply (measurable_pi_apply v) MeasurableSet.of_discrete, hmp.map_eq]
  set pQ : ℝ := (gridMoveStationary K ε r).real (cellFinset K M hM Q : Set (GridPoint K))
  obtain ⟨hpQ_lo, hpQ_hi⟩ := gridMoveStationary_real_cellFinset_bounds hM h2M ε hr Q
  set mExp : ℝ := ∑ v ∈ (Finset.univ : Finset V), ∫ P, X v P ∂(walkersStationary V K ε r)
  have hmExp_eq : mExp = (n : ℝ) * pQ := by
    simp only [mExp, hint_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, pQ]
  have hmExp_lo : (n : ℝ) / (64 * (M : ℝ) ^ (2 : ℕ)) ≤ mExp := by
    rw [hmExp_eq, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hpQ_lo hn_pos.le
  have hmExp_hi : mExp ≤ 64 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ) := by
    rw [hmExp_eq]
    calc (n : ℝ) * pQ ≤ (n : ℝ) * (64 / (M : ℝ) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hpQ_hi hn_pos.le
      _ = 64 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ) := by ring
  have hmExp_log : 64 * Real.log (n : ℝ) ≤ mExp :=
    ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hmExp_lo
  let E_lo : Set (V → GridPoint K) :=
    {P | ∑ v ∈ (Finset.univ : Finset V), X v P ≤ (1 - (1 / 2 : ℝ)) * mExp}
  let E_hi : Set (V → GridPoint K) :=
    {P | (1 + (1 : ℝ)) * mExp ≤ ∑ v ∈ (Finset.univ : Finset V), X v P}
  have hsub : {P : V → GridPoint K |
      ¬ ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) ≤ ((cellVertices hM P Q).card : ℝ) ∧
          ((cellVertices hM P Q).card : ℝ) ≤ 128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ))} ⊆
      E_lo ∪ E_hi := by
    intro P hP
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hP
    have hlo2 : (n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) =
        (1 / 2 : ℝ) * ((n : ℝ) / (64 * (M : ℝ) ^ (2 : ℕ))) := by ring
    have hhi2 : 128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ) =
        2 * (64 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) := by ring
    rcases hP with hlt | hgt
    · left; change ∑ v ∈ Finset.univ, X v P ≤ _; rw [hsum_X]; norm_num; linarith
    · right; change _ ≤ ∑ v ∈ Finset.univ, X v P; rw [hsum_X]; norm_num; linarith
  have hexp_n5 : Real.exp (-5 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ (5 : ℕ) := by
    have : -5 * Real.log (n : ℝ) = -(Real.log (n : ℝ) * (5 : ℝ)) := by ring
    rw [this, Real.exp_neg, ← Real.rpow_def_of_pos hn_pos]; norm_num [one_div]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hprob_lo : (walkersStationary V K ε r).real E_lo ≤ 1 / (n : ℝ) ^ (5 : ℕ) := by
    have hch := hind.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX_meas hX01
      (δ := 1 / 2) (by norm_num) (by norm_num)
    refine hch.trans ?_
    rw [← hexp_n5]
    exact Real.exp_le_exp.mpr (by nlinarith [one_eighth_lt_bennettRate_neg_half])
  have hprob_hi : (walkersStationary V K ε r).real E_hi ≤ 1 / (n : ℝ) ^ (5 : ℕ) := by
    have hch := hind.measureReal_sum_ge_one_add_mul_le_exp hX_meas hX01 (δ := 1) zero_le_one
    refine hch.trans ?_
    rw [← hexp_n5]
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  calc (walkersStationary V K ε r).real _
      ≤ (walkersStationary V K ε r).real (E_lo ∪ E_hi) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (walkersStationary V K ε r).real E_lo + (walkersStationary V K ε r).real E_hi :=
        measureReal_union_le E_lo E_hi
    _ ≤ 1 / (n : ℝ) ^ (5 : ℕ) + 1 / (n : ℝ) ^ (5 : ℕ) := add_le_add hprob_lo hprob_hi
    _ = 2 / (n : ℝ) ^ (5 : ℕ) := by ring

/-- **Stationary Cell Occupancy Concentration**: whenever `2 ≤ |V|`, `0 < M`, `2 * M ≤ K + 1`,
`0 ≤ r`, and `4096 * M^2 * log |V| ≤ |V|`, under `walkersStationary V K ε r` every cell
simultaneously contains between `|V| / (128 M^2)` and `128 |V| / M^2` walkers with probability
at least `1 - 1 / |V| ^ 3`. -/
theorem walkersStationary_real_isBalancedCellConfig_ge {V : Type*} [Fintype V] {K M : ℕ}
    (hM : 0 < M) (h2M : 2 * M ≤ K + 1) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hn2 : 2 ≤ Fintype.card V)
    (hM_log : 4096 * (M : ℝ) ^ (2 : ℕ) * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ)) :
    1 - 1 / (Fintype.card V : ℝ) ^ (3 : ℕ) ≤
      (walkersStationary V K ε r).real {P : V → GridPoint K | IsBalancedCellConfig hM P} := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Good : Set (V → GridPoint K) := {P | IsBalancedCellConfig hM P}
  have hGood_meas : MeasurableSet Good := MeasurableSet.of_discrete
  have hcompl_eq : Goodᶜ =
      ⋃ Q ∈ (Finset.univ : Finset (Fin M × Fin M)),
        {P : V → GridPoint K |
          ¬ ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) ≤ ((cellVertices hM P Q).card : ℝ) ∧
              ((cellVertices hM P Q).card : ℝ) ≤ 128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ))} := by
    ext P
    simp [Good, IsBalancedCellConfig, not_forall, n]
  have hlog2_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := 1 / 2) (by norm_num) (n := 4) (by omega)
      rw [abs_le] at h
      have hsum := h.2
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr (lt_of_lt_of_le hexp hnR)
  have hM2_le : 2 * (M : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by
    have : (1 / 2 : ℝ) * (4096 * (M : ℝ) ^ (2 : ℕ)) ≤
        Real.log (n : ℝ) * (4096 * (M : ℝ) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hlog2_ge.le (by positivity)
    linarith
  have hcompl_le : (walkersStationary V K ε r).real Goodᶜ ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by
    rw [hcompl_eq]
    calc (walkersStationary V K ε r).real _
        ≤ ∑ Q ∈ (Finset.univ : Finset (Fin M × Fin M)),
            (walkersStationary V K ε r).real _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _Q ∈ (Finset.univ : Finset (Fin M × Fin M)),
            (2 / (n : ℝ) ^ (5 : ℕ)) :=
          Finset.sum_le_sum fun Q _ ↦ single_cell_bad_prob_le hM h2M ε hr hn2 hM_log Q
      _ = ((M : ℝ) ^ (2 : ℕ)) * (2 / (n : ℝ) ^ (5 : ℕ)) := by simp [sq]
      _ ≤ ((n : ℝ) / 2) * (2 / (n : ℝ) ^ (5 : ℕ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (n : ℝ) ^ (4 : ℕ) := by field_simp
      _ ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          calc (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℕ) * 1 := by ring
            _ ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
            _ = (n : ℝ) ^ (4 : ℕ) := by ring
  have hprob_compl := measureReal_compl (μ := walkersStationary V K ε r) hGood_meas
  rw [probReal_univ] at hprob_compl
  linarith

end StationaryCellDensity

/-! ### 3. Deterministic node expansion on balanced cell configurations -/

section DeterministicCellExpansion

/-- **Small-Set Geometric Node Expansion**: on a balanced `M × M` cell configuration with
`0 ≤ ε` and `3 * ((K + 1) * ε) ≤ M * R`, for every `1 ≤ m` with `m ≤ |V| / (256 M^2)`,
`geometricSnapshot ε R P` is an `(m, |V| / (256 M^2 m))`-node expander. -/
theorem isNodeExpander_small_of_isBalancedCellConfig {V : Type*} [Fintype V] {K M : ℕ}
    (hM : 0 < M) {ε R : ℝ} (hε : 0 ≤ ε) (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R)
    {P : V → GridPoint K} (hbal : IsBalancedCellConfig hM P) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_hi : (m : ℝ) ≤ (Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ))) :
    (geometricSnapshot ε R P).IsNodeExpander (m : ℝ)
      ((Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ) * (m : ℝ))) := by
  classical
  intro I hI
  by_cases hne_I : I.Nonempty
  · obtain ⟨u, huI⟩ := hne_I
    let Q := gridCell K M hM (P u)
    have hsub : cellVertices hM P Q \ I ⊆ (geometricSnapshot ε R P).externalNeighborFinset I := by
      intro v hv
      obtain ⟨hvQ, hvI⟩ := Finset.mem_sdiff.mp hv
      rw [mem_cellVertices_iff] at hvQ
      rw [mem_externalNeighborFinset_iff]
      have hne : u ≠ v := fun huv ↦ hvI (huv ▸ huI)
      exact ⟨hvI, u, huI, geometricSnapshot_adj_of_cellAdj hM hε hMR hne (by
        change CellAdj Q (gridCell K M hM (P v)); rw [hvQ]; exact CellAdj.refl Q)⟩
    have hcard_ge : (cellVertices hM P Q).card - I.card ≤
        ((geometricSnapshot ε R P).externalNeighborFinset I).card :=
      le_trans (Finset.le_card_sdiff I (cellVertices hM P Q)) (Finset.card_le_card hsub)
    have hQ_lo := (hbal Q).1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hI_le_Q : I.card ≤ (cellVertices hM P Q).card := by
      have hR : (I.card : ℝ) ≤ ((cellVertices hM P Q).card : ℝ) := by
        have : (Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ)) ≤
            (Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
        linarith
      exact_mod_cast hR
    have hcast : (((cellVertices hM P Q).card - I.card : ℕ) : ℝ) ≤
        (((geometricSnapshot ε R P).externalNeighborFinset I).card : ℝ) :=
      by exact_mod_cast hcard_ge
    rw [Nat.cast_sub hI_le_Q] at hcast
    have hprod_le :
        ((Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ) * (m : ℝ))) * (I.card : ℝ) ≤
          (Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ)) := by
      calc ((Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ) * (m : ℝ))) * (I.card : ℝ)
          ≤ ((Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ) * (m : ℝ))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = (Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ)) := by field_simp
    have hhalf : (Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)) =
        2 * ((Fintype.card V : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ))) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_I]
    simp

private lemma exists_adj_mem_notMem_fin_forward {M : ℕ} (S : Finset (Fin M)) :
    ∀ d : ℕ, ∀ a b : Fin M, b.1 - a.1 = d → a.1 ≤ b.1 → a ∈ S → b ∉ S →
      ∃ q₁ ∈ S, ∃ q₂ ∉ S, Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) = 1
  | 0, a, b, hd, hab, ha, hb => by
      have hab_eq : a = b := Fin.ext (by omega)
      exact False.elim (hb (hab_eq ▸ ha))
  | d + 1, a, b, hd, hab, ha, hb => by
      have ha_lt : a.1 + 1 < M := by have := b.2; omega
      let mid : Fin M := ⟨a.1 + 1, ha_lt⟩
      by_cases hmid : mid ∈ S
      · exact exists_adj_mem_notMem_fin_forward S d mid b (by change b.1 - (a.1 + 1) = d; omega)
          (by change a.1 + 1 ≤ b.1; omega) hmid hb
      · exact ⟨a, ha, mid, hmid,
          by change Int.natAbs ((a.1 : ℤ) - ((a.1 + 1 : ℕ) : ℤ)) = 1; omega⟩

private lemma exists_adj_mem_notMem_fin {M : ℕ} (S : Finset (Fin M)) {a b : Fin M}
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ q₁ ∈ S, ∃ q₂ ∉ S, Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) = 1 := by
  rcases le_total a.1 b.1 with hab | hba
  · exact exists_adj_mem_notMem_fin_forward S (b.1 - a.1) a b rfl hab ha hb
  · obtain ⟨q₁, hq₁, q₂, hq₂, hadj⟩ :=
      exists_adj_mem_notMem_fin_forward (Finset.univ \ S) (a.1 - b.1) b a rfl hba
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
        (fun h ↦ (Finset.mem_sdiff.mp h).2 ha)
    have hq₁_not : q₁ ∉ S := (Finset.mem_sdiff.mp hq₁).2
    have hq₂_in : q₂ ∈ S := by
      by_contra hnot
      exact hq₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q₂, hnot⟩)
    exact ⟨q₂, hq₂_in, q₁, hq₁_not, by omega⟩

private lemma boundary_cells_lower_of_gray_slices {V : Type*} [Fintype V] {K M : ℕ} (hM : 0 < M)
    {ε R : ℝ} (hε : 0 ≤ ε) (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R)
    {P : V → GridPoint K} (hbal : IsBalancedCellConfig hM P) (I : Finset V)
    (B : Finset (Fin M × Fin M))
    (hB : ∀ Q ∈ B, ∃ u ∈ I, gridCell K M hM (P u) = Q)
    (hI_in_B : ∀ u ∈ I, gridCell K M hM (P u) ∈ B)
    (mkCell : Fin M → Fin M → Fin M × Fin M)
    (hmk_inj : ∀ s₁ s₂ t₁ t₂, mkCell s₁ t₁ = mkCell s₂ t₂ → s₁ = s₂)
    (hmk_adj : ∀ (s q₁ q₂ : Fin M), Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) ≤ 1 →
      CellAdj (mkCell s q₁) (mkCell s q₂))
    (Gslices : Finset (Fin M))
    (hGslices : ∀ s ∈ Gslices,
      (∃ t : Fin M, mkCell s t ∈ B) ∧ (∃ t' : Fin M, mkCell s t' ∉ B)) :
    (Gslices.card : ℝ) * ((Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) ≤
      (((geometricSnapshot ε R P).externalNeighborFinset I).card : ℝ) := by
  classical
  have hslice_cell : ∀ s ∈ Gslices, ∃ t' : Fin M, mkCell s t' ∉ B ∧
      cellVertices hM P (mkCell s t') ⊆ (geometricSnapshot ε R P).externalNeighborFinset I := by
    intro s hs
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hGslices s hs
    let Ss : Finset (Fin M) := Finset.univ.filter fun t ↦ mkCell s t ∈ B
    obtain ⟨q₁, hq₁, q₂, hq₂, hdist⟩ := exists_adj_mem_notMem_fin Ss
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht₁⟩)
      (fun h ↦ ht₂ (Finset.mem_filter.mp h).2)
    have hq₁B : mkCell s q₁ ∈ B := (Finset.mem_filter.mp hq₁).2
    have hq₂B : mkCell s q₂ ∉ B := fun h ↦ hq₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, h⟩)
    obtain ⟨u, huI, huQ⟩ := hB (mkCell s q₁) hq₁B
    refine ⟨q₂, hq₂B, fun v hv ↦ ?_⟩
    rw [mem_cellVertices_iff] at hv
    have hvI : v ∉ I := fun hv_in ↦ hq₂B (hv ▸ hI_in_B v hv_in)
    have hne : u ≠ v := fun huv ↦ hvI (huv ▸ huI)
    rw [mem_externalNeighborFinset_iff]
    refine ⟨hvI, u, huI, geometricSnapshot_adj_of_cellAdj hM hε hMR hne ?_⟩
    rw [huQ, hv]
    exact hmk_adj s q₁ q₂ hdist.le
  let pickCell : ∀ s : Fin M, s ∈ Gslices → Fin M := fun s hs ↦ (hslice_cell s hs).choose
  let U : Finset V :=
    Gslices.attach.biUnion fun s ↦ cellVertices hM P (mkCell s.1 (pickCell s.1 s.2))
  have hU_sub : U ⊆ (geometricSnapshot ε R P).externalNeighborFinset I := by
    intro v hv
    obtain ⟨s, _, hv_cell⟩ := Finset.mem_biUnion.mp hv
    exact (hslice_cell s.1 s.2).choose_spec.2 hv_cell
  have hdisj : (Gslices.attach : Set {s // s ∈ Gslices}).PairwiseDisjoint
      (fun s ↦ cellVertices hM P (mkCell s.1 (pickCell s.1 s.2))) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_cellVertices_iff] at hv₁ hv₂
    exact hne (Subtype.ext (hmk_inj _ _ _ _ (hv₁.symm.trans hv₂)))
  have hU_card : U.card =
      ∑ s ∈ Gslices.attach, (cellVertices hM P (mkCell s.1 (pickCell s.1 s.2))).card :=
    Finset.card_biUnion hdisj
  have hsum_ge : (Gslices.card : ℝ) * ((Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) ≤
      (U.card : ℝ) := by
    rw [hU_card, Nat.cast_sum]
    calc (Gslices.card : ℝ) * ((Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ)))
        = ∑ _s ∈ Gslices.attach, ((Fintype.card V : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Gslices.attach, ((cellVertices hM P (mkCell s.1 (pickCell s.1 s.2))).card : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ (hbal _).1
  exact hsum_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hU_sub))

private lemma externalNeighborFinset_ge_of_white_cells {V : Type*} [Fintype V] {K M : ℕ}
    (hM : 0 < M) {ε R : ℝ} (hε : 0 ≤ ε) (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R)
    {P : V → GridPoint K} (hbal : IsBalancedCellConfig hM P) (I : Finset V)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ Fintype.card V) (hI_card : I.card = s)
    (B : Finset (Fin M × Fin M))
    (hB_mem : ∀ Q ∈ B, ∃ u ∈ I, gridCell K M hM (P u) = Q)
    (hI_in_B : ∀ u ∈ I, gridCell K M hM (P u) ∈ B)
    (hW_cells_ge : (M : ℝ) ^ (2 : ℕ) / 512 ≤ ((Finset.univ \ B).card : ℝ)) :
    Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ)) ≤
      (((geometricSnapshot ε R P).externalNeighborFinset I).card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hsn)
  let W : Finset (Fin M × Fin M) := Finset.univ \ B
  by_cases hblack_row : ∃ r₀ : Fin M, ∀ c : Fin M, (r₀, c) ∈ B
  · obtain ⟨r₀, hr₀⟩ := hblack_row
    let Gcols : Finset (Fin M) := Finset.univ.filter fun c ↦ ∃ r' : Fin M, (r', c) ∉ B
    have hW_sub_cols : W ⊆ Finset.univ ×ˢ Gcols := fun ⟨r, c⟩ hQ ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, r, (Finset.mem_sdiff.mp hQ).2⟩⟩
    have hGcols_ge : (M : ℝ) / 512 ≤ (Gcols.card : ℝ) := by
      have h1 : (W.card : ℝ) ≤ (M : ℝ) * (Gcols.card : ℝ) := by
        exact_mod_cast (le_trans (Finset.card_le_card hW_sub_cols) (by simp))
      have h2 : (M : ℝ) ^ (2 : ℕ) / 512 ≤ (M : ℝ) * (Gcols.card : ℝ) := hW_cells_ge.trans h1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 512)] at h2 ⊢
      nlinarith
    have hbd := boundary_cells_lower_of_gray_slices hM hε hMR hbal I B hB_mem hI_in_B
      (fun c r ↦ (r, c)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun _ _ _ hd ↦ Or.inr ⟨rfl, hd⟩) Gcols
      (fun c hc ↦ ⟨⟨r₀, hr₀ c⟩, (Finset.mem_filter.mp hc).2⟩)
    calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ))
        ≤ (n : ℝ) / (65536 * (M : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ)
              ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      _ = ((M : ℝ) / 512) * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) := by field_simp; ring
      _ ≤ (Gcols.card : ℝ) * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_right hGcols_ge (by positivity)
      _ ≤ _ := hbd
  · by_cases hblack_col : ∃ c₀ : Fin M, ∀ r : Fin M, (r, c₀) ∈ B
    · obtain ⟨c₀, hc₀⟩ := hblack_col
      let Grows : Finset (Fin M) := Finset.univ.filter fun r ↦ ∃ c' : Fin M, (r, c') ∉ B
      have hW_sub_rows : W ⊆ Grows ×ˢ Finset.univ := fun ⟨r, c⟩ hQ ↦
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, c, (Finset.mem_sdiff.mp hQ).2⟩,
            Finset.mem_univ c⟩
      have hGrows_ge : (M : ℝ) / 512 ≤ (Grows.card : ℝ) := by
        have h1 : (W.card : ℝ) ≤ (Grows.card : ℝ) * (M : ℝ) := by
          exact_mod_cast (le_trans (Finset.card_le_card hW_sub_rows) (by simp))
        have h2 : (M : ℝ) ^ (2 : ℕ) / 512 ≤ (Grows.card : ℝ) * (M : ℝ) := hW_cells_ge.trans h1
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 512)] at h2 ⊢
        nlinarith
      have hbd := boundary_cells_lower_of_gray_slices hM hε hMR hbal I B hB_mem hI_in_B
        (fun r c ↦ (r, c)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun _ _ _ hd ↦ Or.inl ⟨rfl, hd⟩) Grows
        (fun r hr ↦ ⟨⟨c₀, hc₀ r⟩, (Finset.mem_filter.mp hr).2⟩)
      calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ))
          ≤ (n : ℝ) / (65536 * (M : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ)
                ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
              _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        _ = ((M : ℝ) / 512) * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) := by field_simp; ring
        _ ≤ (Grows.card : ℝ) * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right hGrows_ge (by positivity)
        _ ≤ _ := hbd
    · push Not at hblack_row hblack_col
      let Grows : Finset (Fin M) := Finset.univ.filter fun r ↦
        (∃ c : Fin M, (r, c) ∈ B) ∧ (∃ c' : Fin M, (r, c') ∉ B)
      let Gcols : Finset (Fin M) := Finset.univ.filter fun c ↦
        (∃ r : Fin M, (r, c) ∈ B) ∧ (∃ r' : Fin M, (r', c) ∉ B)
      have hB_sub_prod : B ⊆ Grows ×ˢ Gcols := fun ⟨r, c⟩ hQ ↦
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨c, hQ⟩, hblack_row r⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨r, hQ⟩, hblack_col c⟩⟩
      have hI_sub_B : I ⊆ B.biUnion (fun Q ↦ cellVertices hM P Q) := fun u hu ↦
        Finset.mem_biUnion.mpr ⟨gridCell K M hM (P u), hI_in_B u hu, mem_cellVertices_iff.mpr rfl⟩
      have hB_ge : (s : ℝ) * (M : ℝ) ^ (2 : ℕ) / (128 * (n : ℝ)) ≤ (B.card : ℝ) := by
        have hs_le_sum : (s : ℝ) ≤ (B.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) := by
          calc (s : ℝ) = (I.card : ℝ) := hI_card.symm ▸ rfl
            _ ≤ ((B.biUnion fun Q ↦ cellVertices hM P Q).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hI_sub_B)
            _ ≤ ((∑ Q ∈ B, (cellVertices hM P Q).card : ℕ) : ℝ) :=
                Nat.cast_le.mpr Finset.card_biUnion_le
            _ = ∑ Q ∈ B, ((cellVertices hM P Q).card : ℝ) := Nat.cast_sum B _
            _ ≤ ∑ _Q ∈ B, (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) :=
                Finset.sum_le_sum fun Q _ ↦ (hbal Q).2
            _ = (B.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        rw [div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hs_le_sum (show 0 ≤ (M : ℝ) ^ (2 : ℕ) by positivity)
        have hrew : (B.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ) =
            (B.card : ℝ) * (128 * (n : ℝ)) := by field_simp
        linarith
      set Y : ℝ := max (Grows.card : ℝ) (Gcols.card : ℝ)
      have hY_nn : 0 ≤ Y := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
      have hY_sq : (B.card : ℝ) ≤ Y ^ (2 : ℕ) := by
        have hprod_le : (B.card : ℝ) ≤ (Grows.card : ℝ) * (Gcols.card : ℝ) := by
          exact_mod_cast (le_trans (Finset.card_le_card hB_sub_prod) (by simp))
        calc (B.card : ℝ) ≤ (Grows.card : ℝ) * (Gcols.card : ℝ) := hprod_le
          _ ≤ Y * Y := mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hY_nn
          _ = Y ^ (2 : ℕ) := (sq Y).symm
      have hY_ge : Real.sqrt (s : ℝ) * (M : ℝ) / (16 * Real.sqrt (n : ℝ)) ≤ Y := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hY_nn ?_
        calc (Real.sqrt (s : ℝ) * (M : ℝ) / (16 * Real.sqrt (n : ℝ))) ^ (2 : ℕ)
            = (Real.sqrt (s : ℝ) ^ (2 : ℕ)) * (M : ℝ) ^ (2 : ℕ) /
                (256 * (Real.sqrt (n : ℝ) ^ (2 : ℕ))) := by ring
          _ = (s : ℝ) * (M : ℝ) ^ (2 : ℕ) / (256 * (n : ℝ)) := by
              rw [Real.sq_sqrt hs_pos.le, Real.sq_sqrt hn_pos.le]
          _ ≤ (s : ℝ) * (M : ℝ) ^ (2 : ℕ) / (128 * (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ ≤ Y ^ (2 : ℕ) := hB_ge.trans hY_sq
      have hbd_r := boundary_cells_lower_of_gray_slices hM hε hMR hbal I B hB_mem hI_in_B
        (fun r c ↦ (r, c)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun _ _ _ hd ↦ Or.inl ⟨rfl, hd⟩) Grows (fun r hr ↦ (Finset.mem_filter.mp hr).2)
      have hbd_c := boundary_cells_lower_of_gray_slices hM hε hMR hbal I B hB_mem hI_in_B
        (fun c r ↦ (r, c)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun _ _ _ hd ↦ Or.inr ⟨rfl, hd⟩) Gcols (fun c hc ↦ (Finset.mem_filter.mp hc).2)
      have hY_bd : Y * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) ≤
          (((geometricSnapshot ε R P).externalNeighborFinset I).card : ℝ) := by
        rcases max_cases (Grows.card : ℝ) (Gcols.card : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          { dsimp only [Y]; rw [heq]; assumption }
      have hsqrt_n_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (2048 * (M : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (Real.sqrt (s : ℝ) * (M : ℝ) / (16 * Real.sqrt (n : ℝ))) *
              ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) := by
            have hsqn : Real.sqrt (n : ℝ) ^ (2 : ℕ) = (n : ℝ) := Real.sq_sqrt hn_pos.le
            field_simp [hsqrt_n_ne, hM_pos.ne']
            nlinarith
        _ ≤ Y * ((n : ℝ) / (128 * (M : ℝ) ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right hY_ge (by positivity)
        _ ≤ _ := hY_bd

/-- **Large-Set Geometric Node Expansion**: on a balanced `M × M` cell configuration with
`0 ≤ ε` and `3 * ((K + 1) * ε) ≤ M * R`, for every `m ∈ [1, |V| / 2]`, `geometricSnapshot ε R P`
is an `(m, √|V| / (65536 * M * √m))`-node expander. -/
theorem isNodeExpander_large_of_isBalancedCellConfig {V : Type*} [Fintype V] {K M : ℕ}
    (hM : 0 < M) {ε R : ℝ} (hε : 0 ≤ ε) (hMR : 3 * (((K + 1 : ℕ) : ℝ) * ε) ≤ (M : ℝ) * R)
    {P : V → GridPoint K} (hbal : IsBalancedCellConfig hM P) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (Fintype.card V / 2)) :
    (geometricSnapshot ε R P).IsNodeExpander (m : ℝ)
      (Real.sqrt (Fintype.card V : ℝ) / (65536 * (M : ℝ) * Real.sqrt (m : ℝ))) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨hm1, hmn2⟩ := Finset.mem_Icc.mp hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  intro I hI
  by_cases hne_I : I.Nonempty
  · set s : ℕ := I.card
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hne_I
    have hsm : s ≤ m := by exact_mod_cast hI
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hgoal_lhs :
        (Real.sqrt (n : ℝ) / (65536 * (M : ℝ) * Real.sqrt (m : ℝ))) * (s : ℝ) ≤
          Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ)) := by
      have hsqrt_sm : Real.sqrt (s : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hI
      have hs_eq : (s : ℝ) = Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
        (Real.mul_self_sqrt hs_pos.le).symm
      have hratio_le : (s : ℝ) / Real.sqrt (m : ℝ) ≤ Real.sqrt (s : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
        conv_lhs => rw [hs_eq]
        exact mul_le_mul_of_nonneg_left hsqrt_sm (Real.sqrt_nonneg _)
      calc (Real.sqrt (n : ℝ) / (65536 * (M : ℝ) * Real.sqrt (m : ℝ))) * (s : ℝ)
          = (Real.sqrt (n : ℝ) / (65536 * (M : ℝ))) * ((s : ℝ) / Real.sqrt (m : ℝ)) := by ring
        _ ≤ (Real.sqrt (n : ℝ) / (65536 * (M : ℝ))) * Real.sqrt (s : ℝ) :=
            mul_le_mul_of_nonneg_left hratio_le (by positivity)
        _ = Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ)) := by ring
    refine hgoal_lhs.trans ?_
    let B : Finset (Fin M × Fin M) := I.image fun u ↦ gridCell K M hM (P u)
    have hB_mem : ∀ Q ∈ B, ∃ u ∈ I, gridCell K M hM (P u) = Q := fun Q hQ ↦ Finset.mem_image.mp hQ
    have hI_in_B : ∀ u ∈ I, gridCell K M hM (P u) ∈ B := fun u hu ↦ Finset.mem_image_of_mem _ hu
    let J : Finset V := (Finset.univ \ I).filter fun v ↦ gridCell K M hM (P v) ∈ B
    have hJ_sub : J ⊆ (geometricSnapshot ε R P).externalNeighborFinset I := by
      intro v hv
      obtain ⟨hv_sdiff, hvB⟩ := Finset.mem_filter.mp hv
      have hvI : v ∉ I := (Finset.mem_sdiff.mp hv_sdiff).2
      obtain ⟨u, huI, huQ⟩ := hB_mem _ hvB
      have hne : u ≠ v := fun huv ↦ hvI (huv ▸ huI)
      rw [mem_externalNeighborFinset_iff]
      exact ⟨hvI, u, huI, geometricSnapshot_adj_of_cellAdj hM hε hMR hne (huQ ▸ CellAdj.refl _)⟩
    by_cases hJ_big :
        Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ)) ≤ (J.card : ℝ)
    · exact hJ_big.trans (Nat.cast_le.mpr (Finset.card_le_card hJ_sub))
    · push Not at hJ_big
      have hsqrt_le : Real.sqrt (s : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      have hJ_lt_quarter : (J.card : ℝ) < (n : ℝ) / 4 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
        have hprod_le : Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ)
              ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hfrac_le : Real.sqrt (n : ℝ) * Real.sqrt (s : ℝ) / (65536 * (M : ℝ)) ≤
            (n : ℝ) / 65536 :=
          (div_le_div_of_nonneg_right hprod_le (by positivity)).trans
            (div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by linarith))
        linarith
      let W : Finset (Fin M × Fin M) := Finset.univ \ B
      have hW_verts : ((Finset.univ \ I) \ J) ⊆ W.biUnion (fun Q ↦ cellVertices hM P Q) := by
        intro v hv
        obtain ⟨hv_sdiff, hvJ⟩ := Finset.mem_sdiff.mp hv
        have hvB : gridCell K M hM (P v) ∉ B := fun h ↦ hvJ (Finset.mem_filter.mpr ⟨hv_sdiff, h⟩)
        exact Finset.mem_biUnion.mpr
          ⟨gridCell K M hM (P v), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩,
            mem_cellVertices_iff.mpr rfl⟩
      have hW_card_verts : (n : ℝ) / 4 ≤ ((W.biUnion fun Q ↦ cellVertices hM P Q).card : ℝ) := by
        have hIJ : J ⊆ Finset.univ \ I := Finset.filter_subset _ _
        have hsdiff_card : ((Finset.univ \ I) \ J).card = n - s - J.card := by
          rw [Finset.card_sdiff_of_subset hIJ, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ]
        have hs_half : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
        have hsub_ge : (n : ℝ) / 4 ≤ ((n - s - J.card : ℕ) : ℝ) := by
          have hJ_le : J.card ≤ n - s := by
            have := Finset.card_le_card hIJ
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at this
            exact this
          rw [Nat.cast_sub hJ_le, Nat.cast_sub (by omega : s ≤ n)]
          linarith
        exact hsub_ge.trans (Nat.cast_le.mpr (hsdiff_card ▸ Finset.card_le_card hW_verts))
      have hW_cells_ge : (M : ℝ) ^ (2 : ℕ) / 512 ≤ (W.card : ℝ) := by
        have hbi : ((W.biUnion fun Q ↦ cellVertices hM P Q).card : ℝ) ≤
            (W.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) := by
          calc ((W.biUnion fun Q ↦ cellVertices hM P Q).card : ℝ)
              ≤ ((∑ Q ∈ W, (cellVertices hM P Q).card : ℕ) : ℝ) :=
                Nat.cast_le.mpr Finset.card_biUnion_le
            _ = ∑ Q ∈ W, ((cellVertices hM P Q).card : ℝ) := Nat.cast_sum W _
            _ ≤ ∑ _Q ∈ W, (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) :=
                Finset.sum_le_sum fun Q _ ↦ (hbal Q).2
            _ = (W.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hcomb := hW_card_verts.trans hbi
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 512)]
        have hrew : (W.card : ℝ) * (128 * (n : ℝ) / (M : ℝ) ^ (2 : ℕ)) =
            (n : ℝ) * ((128 * (W.card : ℝ)) / (M : ℝ) ^ (2 : ℕ)) := by ring
        rw [hrew] at hcomb
        have hdiv : (1 / 4 : ℝ) ≤ (128 * (W.card : ℝ)) / (M : ℝ) ^ (2 : ℕ) := by nlinarith
        rw [le_div_iff₀ (by positivity)] at hdiv
        linarith
      exact externalNeighborFinset_ge_of_white_cells hM hε hMR hbal I hs1 (by omega) rfl B
        hB_mem hI_in_B hW_cells_ge
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_I]
    simp

end DeterministicCellExpansion

/-! ### 4. Two-regime geometric expansion rate and stationary Geometric-MEG expansion -/

section StationaryGeometricExpansion

/-- Canonical discrete cell count `max 1 ⌈3 * ((K + 1) * ε) / R⌉₊` for partitioning `GridPoint K`
at transmission radius `R`. -/
noncomputable def geomCellCount (K : ℕ) (ε R : ℝ) : ℕ :=
  max 1 (Nat.ceil (3 * (((K + 1 : ℕ) : ℝ) * ε) / R))

/-- Definitional unfolding of `SimpleGraph.geomCellCount`. -/
theorem geomCellCount_def (K : ℕ) (ε R : ℝ) :
    geomCellCount K ε R = max 1 (Nat.ceil (3 * (((K + 1 : ℕ) : ℝ) * ε) / R)) := rfl

/-- `geomCellCount K ε R` is always at least `1`. -/
theorem geomCellCount_pos (K : ℕ) (ε R : ℝ) : 0 < geomCellCount K ε R :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Two-regime node-expansion rate of a stationary random geometric graph of node density `δ > 0`
and transmission radius `R > 0`:
- `δ * R^2 / (16384 * m)` when `m ≤ δ * R^2 / 16384`,
- `√δ * R / (524288 * √m)` when `δ * R^2 / 16384 < m`. -/
noncomputable def geomExpansionRate (δ R : ℝ) (m : ℕ) : ℝ :=
  if (m : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384 then
    δ * R ^ (2 : ℕ) / (16384 * (m : ℝ))
  else
    Real.sqrt δ * R / (524288 * Real.sqrt (m : ℝ))

/-- Small-subset regime formula for `geomExpansionRate`. -/
theorem geomExpansionRate_of_le {δ R : ℝ} {m : ℕ}
    (h : (m : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384) :
    geomExpansionRate δ R m = δ * R ^ (2 : ℕ) / (16384 * (m : ℝ)) := by
  simp [geomExpansionRate, h]

/-- Large-subset regime formula for `geomExpansionRate`. -/
theorem geomExpansionRate_of_gt {δ R : ℝ} {m : ℕ}
    (h : δ * R ^ (2 : ℕ) / 16384 < (m : ℝ)) :
    geomExpansionRate δ R m = Real.sqrt δ * R / (524288 * Real.sqrt (m : ℝ)) := by
  simp [geomExpansionRate, not_le.mpr h]

/-- `geomExpansionRate δ R m` is strictly positive whenever `0 < δ`, `0 < R`, and `1 ≤ m`. -/
theorem geomExpansionRate_pos {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) :
    0 < geomExpansionRate δ R m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_δ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  unfold geomExpansionRate
  split_ifs <;> positivity

/-- `geomExpansionRate δ R` is antitone on positive integers `1 ≤ i ≤ j` whenever `0 < δ` and
`0 < R`. -/
theorem geomExpansionRate_anti {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    geomExpansionRate δ R j ≤ geomExpansionRate δ R i := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (le_trans hi hij)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  by_cases hj_lo : (j : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384
  · have hi_lo : (i : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384 := le_trans hijR hj_lo
    rw [geomExpansionRate_of_le hj_lo, geomExpansionRate_of_le hi_lo]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · push Not at hj_lo
    rw [geomExpansionRate_of_gt hj_lo]
    by_cases hi_lo : (i : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384
    · rw [geomExpansionRate_of_le hi_lo]
      have hge1 : (1 : ℝ) ≤ δ * R ^ (2 : ℕ) / (16384 * (i : ℝ)) := by
        rw [one_le_div (by positivity)]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16384)] at hi_lo
        linarith
      have hsqrt_gt : Real.sqrt δ * R / 128 < Real.sqrt (j : ℝ) := by
        have hsq : (Real.sqrt δ * R / 128) ^ (2 : ℕ) < (Real.sqrt (j : ℝ)) ^ (2 : ℕ) := by
          rw [Real.sq_sqrt hjR.le]
          calc (Real.sqrt δ * R / 128) ^ (2 : ℕ)
              = (Real.sqrt δ ^ (2 : ℕ)) * R ^ (2 : ℕ) / 16384 := by ring
            _ = δ * R ^ (2 : ℕ) / 16384 := by rw [Real.sq_sqrt hδ.le]
            _ < (j : ℝ) := hj_lo
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
      have hle1 : Real.sqrt δ * R / (524288 * Real.sqrt (j : ℝ)) ≤ 1 := by
        have hsqrt_j_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hjR
        rw [div_le_one (mul_pos (by norm_num) hsqrt_j_pos)]
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 128)] at hsqrt_gt
        linarith
      exact le_trans hle1 hge1
    · push Not at hi_lo
      rw [geomExpansionRate_of_gt hi_lo]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hiR))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hijR) (by norm_num))

/-- **Stationary Two-Regime Geometric Node Expansion (Arbitrary Density `δ > 0`)**:
on `GridPoint K` with `K = ⌊√(|V| / δ) / ε⌋₊`, whenever `2 ≤ |V|`, `0 < δ`, `0 < ε`, `0 ≤ r`,
`12 * ε ≤ R`, `R ≤ √(|V| / δ)`, and `262144 * log |V| ≤ δ * R^2`, the stationary geometric
snapshot `geometricSnapshot ε R P` under `walkersStationary V K ε r` is simultaneously an
`(m, geomExpansionRate δ R m)`-node expander for every `m ∈ [1, |V| / 2]` with probability at
least `1 - 1 / |V| ^ 3` (and hence at least `1 - 1 / |V| ^ 2`). -/
theorem walkersStationary_real_forall_isNodeExpander_ge {V : Type*} [Fintype V]
    {δ ε r R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt ((Fintype.card V : ℝ) / δ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ δ * R ^ (2 : ℕ)) :
    let K : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / ε)
    1 - 1 / (Fintype.card V : ℝ) ^ (3 : ℕ) ≤
      (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
            (geometricSnapshot ε R P).IsNodeExpander (m : ℝ) (geomExpansionRate δ R m)} ∧
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
            (geometricSnapshot ε R P).IsNodeExpander (m : ℝ) (geomExpansionRate δ R m)} := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by linarith
  set L₀ : ℝ := Real.sqrt ((n : ℝ) / δ)
  have hL₀_pos : 0 < L₀ := Real.sqrt_pos.mpr (div_pos hn_pos hδ)
  have hL₀_sq : L₀ ^ (2 : ℕ) = (n : ℝ) / δ := Real.sq_sqrt (div_nonneg hn_pos.le hδ.le)
  set K : ℕ := Nat.floor (L₀ / ε)
  set L : ℝ := ((K + 1 : ℕ) : ℝ) * ε
  have hL₀_lt_L : L₀ < L :=
    (div_lt_iff₀ hε).mp (by simpa [K] using Nat.lt_floor_add_one (L₀ / ε))
  have hL_le : L ≤ (13 / 12 : ℝ) * L₀ := by
    have hfl : (K : ℝ) * ε ≤ L₀ := (le_div_iff₀ hε).mp (Nat.floor_le (by positivity))
    have hL_eq : L = (K : ℝ) * ε + ε := by dsimp only [L]; push_cast; ring
    linarith
  set M : ℕ := geomCellCount K ε R
  have hM : 0 < M := geomCellCount_pos K ε R
  have hgt1 : 1 ≤ 3 * L / R := (one_le_div hR_pos).mpr (by linarith)
  have hM_eq : M = Nat.ceil (3 * L / R) := max_eq_right (Nat.ceil_pos.mpr (by linarith))
  have hceil_lt : (M : ℝ) < 3 * L / R + 1 := by
    rw [hM_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hMR : 3 * L ≤ (M : ℝ) * R :=
    (div_le_iff₀ hR_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hM_hi : (M : ℝ) ≤ 6 * L₀ / R := by
    have h1_le : 1 ≤ L₀ / R := (one_le_div hR_pos).mpr hRL
    have h3L_le : 3 * L / R ≤ (39 / 12 : ℝ) * (L₀ / R) := by
      rw [div_le_iff₀ hR_pos]
      have : (39 / 12 : ℝ) * (L₀ / R) * R = (39 / 12 : ℝ) * L₀ := by field_simp
      linarith
    have h6_eq : 6 * L₀ / R = 6 * (L₀ / R) := by ring
    linarith
  have h2M : 2 * M ≤ K + 1 := by
    have hL_div_R : L / R ≤ ((K + 1 : ℕ) : ℝ) / 12 := by
      dsimp only [L]
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 12)]
      have : (((K + 1 : ℕ) : ℝ) * ε) * 12 = ((K + 1 : ℕ) : ℝ) * (12 * ε) := by ring
      linarith [mul_le_mul_of_nonneg_left hεR (Nat.cast_nonneg (K + 1))]
    have hK1_ge : (12 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) :=
      le_of_mul_le_mul_right (by simpa [L] using (show 12 * ε ≤ L by linarith)) hε
    have hlt_R : ((2 * M : ℕ) : ℝ) < ((K + 1 + 1 : ℕ) : ℝ) := by
      have h3div : 3 * L / R = 3 * (L / R) := by ring
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add _ 1, Nat.cast_one]
      linarith
    have hlt_nat : 2 * M < (K + 1) + 1 := by exact_mod_cast hlt_R
    omega
  have hM2_le : (M : ℝ) ^ (2 : ℕ) ≤ 36 * (n : ℝ) / (δ * R ^ (2 : ℕ)) := by
    calc (M : ℝ) ^ (2 : ℕ) ≤ (6 * L₀ / R) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_hi 2
      _ = 36 * (L₀ ^ (2 : ℕ)) / R ^ (2 : ℕ) := by ring
      _ = 36 * ((n : ℝ) / δ) / R ^ (2 : ℕ) := by rw [hL₀_sq]
      _ = 36 * (n : ℝ) / (δ * R ^ (2 : ℕ)) := by ring
  have hM_log : 4096 * (M : ℝ) ^ (2 : ℕ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc 4096 * (M : ℝ) ^ (2 : ℕ) * Real.log (n : ℝ)
        ≤ 4096 * (36 * (n : ℝ) / (δ * R ^ (2 : ℕ))) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) hln_nn
      _ = (n : ℝ) * (147456 * Real.log (n : ℝ) / (δ * R ^ (2 : ℕ))) := by ring
      _ ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hbal_prob := walkersStationary_real_isBalancedCellConfig_ge
    (V := V) hM h2M ε hr hn2 hM_log
  have hsub_bal : {P : V → GridPoint K | IsBalancedCellConfig hM P} ⊆
      {P : V → GridPoint K |
        ∀ m ∈ Finset.Icc 1 (n / 2),
          (geometricSnapshot ε R P).IsNodeExpander (m : ℝ) (geomExpansionRate δ R m)} := by
    intro P hP m hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    by_cases hreg : (m : ℝ) ≤ δ * R ^ (2 : ℕ) / 16384
    · rw [geomExpansionRate_of_le hreg]
      have h256M : 256 * (M : ℝ) ^ (2 : ℕ) ≤ 16384 * (n : ℝ) / (δ * R ^ (2 : ℕ)) := by
        calc 256 * (M : ℝ) ^ (2 : ℕ) ≤ 256 * (36 * (n : ℝ) / (δ * R ^ (2 : ℕ))) :=
              mul_le_mul_of_nonneg_left hM2_le (by norm_num)
          _ = 9216 * (n : ℝ) / (δ * R ^ (2 : ℕ)) := by ring
          _ ≤ 16384 * (n : ℝ) / (δ * R ^ (2 : ℕ)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hthresh : δ * R ^ (2 : ℕ) / 16384 ≤ (n : ℝ) / (256 * (M : ℝ) ^ (2 : ℕ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16384) (by positivity)]
        rw [le_div_iff₀ (by positivity)] at h256M
        linarith
      refine (isNodeExpander_small_of_isBalancedCellConfig hM hε.le hMR hP hm1
        (hreg.trans hthresh)).mono_rate ?_
      have h1 := mul_le_mul_of_nonneg_right hthresh (inv_nonneg.mpr hm_pos.le)
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
    · push Not at hreg
      rw [geomExpansionRate_of_gt hreg]
      refine (isNodeExpander_large_of_isBalancedCellConfig hM hε.le hMR hP hm).mono_rate ?_
      have hM_le8 : 65536 * (M : ℝ) ≤ 524288 * Real.sqrt (n : ℝ) / (Real.sqrt δ * R) := by
        have hL₀_eq : L₀ = Real.sqrt (n : ℝ) / Real.sqrt δ := Real.sqrt_div hn_pos.le δ
        calc 65536 * (M : ℝ) ≤ 65536 * (6 * L₀ / R) :=
              mul_le_mul_of_nonneg_left hM_hi (by norm_num)
          _ = 393216 * Real.sqrt (n : ℝ) / (Real.sqrt δ * R) := by rw [hL₀_eq]; ring
          _ ≤ 524288 * Real.sqrt (n : ℝ) / (Real.sqrt δ * R) :=
              div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (n : ℝ)]) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hM_le8
      have h1 := mul_le_mul_of_nonneg_right hM_le8 (Real.sqrt_nonneg (m : ℝ))
      linarith
  have hprob_n3 : 1 - 1 / (n : ℝ) ^ (3 : ℕ) ≤
      (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ∀ m ∈ Finset.Icc 1 (n / 2),
            (geometricSnapshot ε R P).IsNodeExpander (m : ℝ) (geomExpansionRate δ R m)} :=
    hbal_prob.trans (measureReal_mono hsub_bal (measure_ne_top _ _))
  refine ⟨hprob_n3, ?_⟩
  have hpow : 1 / (n : ℝ) ^ (3 : ℕ) ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℕ) * 1 := by ring
      _ ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (n : ℝ) ^ (3 : ℕ) := by ring
  linarith

/-- **Unit-Density Stationary Geometric Node Expansion (`δ = 1` on `[0, √|V|]^2`)**:
when `2 ≤ |V|`, `0 < ε`, `0 ≤ r`, `12 * ε ≤ R ≤ √|V|`, and `262144 * log |V| ≤ R^2`, on
`K = ⌊√|V| / ε⌋₊` the stationary geometric snapshot is simultaneously an
`(m, geomExpansionRate 1 R m)`-node expander for all `m ∈ [1, |V| / 2]` with probability at
least `1 - 1 / |V| ^ 2`. -/
theorem walkersStationary_real_unitDensity_isNodeExpander_ge {V : Type*} [Fintype V]
    {ε r R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt (Fintype.card V : ℝ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ R ^ (2 : ℕ)) :
    let K : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / ε)
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
            (geometricSnapshot ε R P).IsNodeExpander (m : ℝ) (geomExpansionRate 1 R m)} := by
  have h := (walkersStationary_real_forall_isNodeExpander_ge (V := V) (δ := 1)
    hn2 zero_lt_one hε hr hεR (by simpa using hRL) (by simpa using hR_log)).2
  rw [div_one] at h
  exact h

/-- Concrete `[Nontrivial]` witness: on any nontrivial finite vertex type `V`, `geomExpansionRate`
is strictly positive and antitone on `[1, |V|]`. -/
theorem cellExpansion_nontrivial_witness {V : Type*} [Fintype V] [Nontrivial V] :
    0 < geomExpansionRate 1 1 1 ∧
      geomExpansionRate 1 1 (Fintype.card V) ≤ geomExpansionRate 1 1 1 :=
  ⟨geomExpansionRate_pos zero_lt_one zero_lt_one le_rfl,
    geomExpansionRate_anti zero_lt_one zero_lt_one le_rfl
      (le_of_lt Fintype.one_lt_card)⟩

end StationaryGeometricExpansion

end SimpleGraph
