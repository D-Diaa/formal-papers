/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Asymptotic Corner-Wall Lower Bound for Distance-1 Firefighting on Grids

Foundational grid-firefighting setup and unconditional corner-wall lower bound for
distance-restricted firefighting (`DRMVS`) on finite square grid graphs `rectGridGraph n n`:

1. **Grid center and open conjecture (`SimpleGraph.gridCenter`,
   `SimpleGraph.drmvsGridCornerLimitConjecture`)**: 0-indexed center vertex of the `n × n` grid
   and the open conjecture asserting that the optimal saved fraction for a single distance-1
   firefighter against a center fire converges to `1 / 8`.
2. **Fire spread distance bound (`SimpleGraph.burntSeq_rectGridGraph_dist_le`)**: under any
   schedule on `rectGridGraph m n` with singleton initial fire `{c}`, every vertex burning by turn
   `t` lies within Manhattan distance `t` of `c`.
3. **Corner-wall lower bound (`SimpleGraph.cornerWallSchedule`,
   `SimpleGraph.corner_strategy_le_maxVerticesSavedDist`,
   `SimpleGraph.eventually_one_eighth_sub_le_drmvs_rectGrid`)**: explicit distance-1 L-shaped wall
   strategy proving `((n - 1) / 2 + 1) * (((n - 1) / 2 - 1) / 2 + 1) ≤ DRMVS` for all `n ≥ 3` and
   yielding the asymptotic `1 / 8 - ε` lower bound.
4. **Concrete small-grid witnesses (`SimpleGraph.maxVerticesSavedDist_rectGridGraph_three`,
   `SimpleGraph.eight_le_maxVerticesSavedDist_rectGridGraph_seven`)**: exact value `2` on the
   `3 × 3` grid and lower bound `8` on the `7 × 7` grid.

## Main declarations

- **Center & open conjecture**: `SimpleGraph.gridCenter`, `SimpleGraph.gridCenter_def`,
  `SimpleGraph.gridCenter_fst`, `SimpleGraph.gridCenter_snd`,
  `SimpleGraph.drmvsGridCornerLimitConjecture`, `SimpleGraph.drmvsGridCornerLimitConjecture_def`,
  `SimpleGraph.drmvsGridCornerLimitConjecture_iff`.
- **Fire spread distance bound**: `SimpleGraph.burntSeq_rectGridGraph_dist_le`.
- **Corner-wall strategy & asymptotic bound**: `SimpleGraph.cornerWallSchedule`,
  `SimpleGraph.cornerWallSchedule_def`, `SimpleGraph.isFirefighterStrategy_cornerWallSchedule`,
  `SimpleGraph.corner_strategy_le_maxVerticesSavedDist`,
  `SimpleGraph.eventually_one_eighth_sub_le_drmvs_rectGrid`.
- **Concrete witnesses**: `SimpleGraph.maxVerticesSavedDist_rectGridGraph_three`,
  `SimpleGraph.eight_le_maxVerticesSavedDist_rectGridGraph_seven`.
-/

public section

namespace SimpleGraph

/-! ### 1. Grid Center and Open 1/8 Limit Conjecture -/

section CenterAndConjecture

/-- Center vertex of the `n × n` rectangular grid (0-indexed `(⌊(n - 1) / 2⌋, ⌊(n - 1) / 2⌋)`,
corresponding to 1-indexed `(⌈n / 2⌉, ⌈n / 2⌉)`). -/
def gridCenter (n : ℕ) (hn : 0 < n) : Fin n × Fin n :=
  (⟨(n - 1) / 2, by omega⟩, ⟨(n - 1) / 2, by omega⟩)

/-- Definitional unfolding of `SimpleGraph.gridCenter`. -/
theorem gridCenter_def (n : ℕ) (hn : 0 < n) :
    gridCenter n hn = (⟨(n - 1) / 2, by omega⟩, ⟨(n - 1) / 2, by omega⟩) := by rfl

@[simp, grind =]
theorem gridCenter_fst (n : ℕ) (hn : 0 < n) :
    (gridCenter n hn).1 = ⟨(n - 1) / 2, by omega⟩ := by rfl

@[simp, grind =]
theorem gridCenter_snd (n : ℕ) (hn : 0 < n) :
    (gridCenter n hn).2 = ⟨(n - 1) / 2, by omega⟩ := by rfl

/-- Open asymptotic conjecture for distance-1 firefighting on square grids: with one distance-1
firefighter and an initial fire at the center vertex of the `(n + 1) × (n + 1)` grid graph, the
maximum fraction of saved vertices converges to `1 / 8` as `n → ∞`. -/
def drmvsGridCornerLimitConjecture : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
        {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
    Filter.atTop (nhds (1 / 8 : ℝ))

/-- Definitional unfolding of `SimpleGraph.drmvsGridCornerLimitConjecture`. -/
theorem drmvsGridCornerLimitConjecture_def :
    drmvsGridCornerLimitConjecture =
      Filter.Tendsto
        (fun n : ℕ ↦
          (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
            {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (1 / 8 : ℝ)) := by rfl

@[simp, grind =]
theorem drmvsGridCornerLimitConjecture_iff :
    drmvsGridCornerLimitConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
            {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (1 / 8 : ℝ)) := by exact Iff.rfl

end CenterAndConjecture

/-! ### 2. Fire Spread Distance Bound on Rectangular Grids -/

section FireSpreadBound

/-- Under any firefighter schedule on `rectGridGraph m n` with singleton initial fire `{c}`, every
vertex burning by turn `t` lies at Manhattan distance at most `t` from `c`. -/
theorem burntSeq_rectGridGraph_dist_le {m n b : ℕ} (c : Fin m × Fin n)
    (pos : ℕ → Fin b → Fin m × Fin n) {t : ℕ} {v : Fin m × Fin n}
    (hv : v ∈ burntSeq (Combinatorics.Grid.rectGridGraph m n) {c} pos t) :
    Combinatorics.Grid.rectGridDist c v ≤ t := by
  induction t generalizing v with
  | zero =>
    simp only [burntSeq_zero, Set.mem_singleton_iff] at hv
    subst hv
    simp
  | succ t ih =>
    rw [burntSeq_succ] at hv
    rcases hv with hv | ⟨⟨u, hu, hadj⟩, _⟩
    · exact (ih hv).trans (Nat.le_succ t)
    · have hcu := ih hu
      have huv : Combinatorics.Grid.rectGridDist u v = 1 :=
        Combinatorics.Grid.rectGridGraph_adj.mp hadj
      exact (Combinatorics.Grid.rectGridDist_triangle c u v).trans (by omega)

end FireSpreadBound

/-! ### 3. Explicit Corner-Wall Strategy and Lower Bound -/

section CornerWall

/-- Explicit distance-1 single-firefighter schedule on the `n × n` grid (`3 ≤ n`) defending an
L-shaped corner wall: with `m = (n - 1) / 2` and `k = (m - 1) / 2`, the firefighter defends
`(m, t)` for `t ≤ k`, moves upward along column `k` through `(m - (t - k), k)` for
`k < t ≤ k + m`, and remains stationary at `(0, k)` for `t > k + m`. -/
def cornerWallSchedule (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (_ : Fin 1) : Fin n × Fin n :=
  let m := (n - 1) / 2
  let k := (m - 1) / 2
  if _ : t ≤ k then
    (⟨m, by omega⟩, ⟨t, by omega⟩)
  else if _ : t ≤ k + m then
    (⟨m - (t - k), by omega⟩, ⟨k, by omega⟩)
  else
    (⟨0, by omega⟩, ⟨k, by omega⟩)

/-- Definitional unfolding of `SimpleGraph.cornerWallSchedule`. -/
theorem cornerWallSchedule_def (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (i : Fin 1) :
    cornerWallSchedule n hn t i =
      let m := (n - 1) / 2
      let k := (m - 1) / 2
      if _ : t ≤ k then (⟨m, by omega⟩, ⟨t, by omega⟩)
      else if _ : t ≤ k + m then (⟨m - (t - k), by omega⟩, ⟨k, by omega⟩)
      else (⟨0, by omega⟩, ⟨k, by omega⟩) := by rfl

private lemma cornerWallSchedule_of_le {n : ℕ} (hn : 3 ≤ n) {t : ℕ}
    (ht : t ≤ ((n - 1) / 2 - 1) / 2) (i : Fin 1) :
    cornerWallSchedule n hn t i = (⟨(n - 1) / 2, by omega⟩, ⟨t, by omega⟩) := by
  rw [cornerWallSchedule_def]
  dsimp only
  split_ifs
  rfl

private lemma cornerWallSchedule_of_lt_le {n : ℕ} (hn : 3 ≤ n) {t : ℕ}
    (ht1 : ((n - 1) / 2 - 1) / 2 < t)
    (ht2 : t ≤ ((n - 1) / 2 - 1) / 2 + (n - 1) / 2) (i : Fin 1) :
    cornerWallSchedule n hn t i =
      (⟨(n - 1) / 2 - (t - ((n - 1) / 2 - 1) / 2), by omega⟩,
        ⟨((n - 1) / 2 - 1) / 2, by omega⟩) := by
  rw [cornerWallSchedule_def]
  dsimp only
  split_ifs
  · omega
  · rfl

private lemma cornerWallSchedule_of_ge {n : ℕ} (hn : 3 ≤ n) {t : ℕ}
    (ht : ((n - 1) / 2 - 1) / 2 + (n - 1) / 2 ≤ t) (i : Fin 1) :
    cornerWallSchedule n hn t i = (⟨0, by omega⟩, ⟨((n - 1) / 2 - 1) / 2, by omega⟩) := by
  rw [cornerWallSchedule_def]
  dsimp only
  split_ifs with h1 h2
  · omega
  · have hzero : (n - 1) / 2 - (t - ((n - 1) / 2 - 1) / 2) = 0 := by omega
    ext <;> simp [hzero]
  · rfl

private lemma cornerWallSchedule_dist_gt_of_le {n : ℕ} (hn : 3 ≤ n) {t : ℕ}
    (ht : t ≤ ((n - 1) / 2 - 1) / 2 + (n - 1) / 2) (i : Fin 1) :
    t < Combinatorics.Grid.rectGridDist (gridCenter n (by omega))
      (cornerWallSchedule n hn t i) := by
  rw [Combinatorics.Grid.rectGridDist_def, gridCenter_fst, gridCenter_snd]
  by_cases h1 : t ≤ ((n - 1) / 2 - 1) / 2
  · rw [cornerWallSchedule_of_le hn h1 i]
    dsimp only
    omega
  · rw [cornerWallSchedule_of_lt_le hn (Nat.lt_of_not_le h1) ht i]
    dsimp only
    omega

private lemma cornerWallSchedule_not_mem_burntSeq {n : ℕ} (hn : 3 ≤ n) (t : ℕ) (i : Fin 1) :
    cornerWallSchedule n hn t i ∉
      burntSeq (Combinatorics.Grid.rectGridGraph n n) {gridCenter n (by omega)}
        (cornerWallSchedule n hn) t := by
  by_cases ht : t ≤ ((n - 1) / 2 - 1) / 2 + (n - 1) / 2
  · intro hmem
    have hle := burntSeq_rectGridGraph_dist_le (gridCenter n (by omega))
      (cornerWallSchedule n hn) hmem
    have hgt := cornerWallSchedule_dist_gt_of_le hn ht i
    omega
  · have hge : ((n - 1) / 2 - 1) / 2 + (n - 1) / 2 ≤ t := by omega
    clear ht
    induction t, hge using Nat.le_induction with
    | base =>
      intro hmem
      have hle := burntSeq_rectGridGraph_dist_le (gridCenter n (by omega))
        (cornerWallSchedule n hn) hmem
      have hgt := cornerWallSchedule_dist_gt_of_le hn le_rfl i
      omega
    | succ s hs ih =>
      rw [cornerWallSchedule_of_ge hn (by omega) i]
      rw [cornerWallSchedule_of_ge hn hs i] at ih
      rw [burntSeq_succ]
      rintro (hprev | ⟨_, hndef⟩)
      · exact ih hprev
      · refine hndef ((mem_defendSeq_iff (cornerWallSchedule n hn)).mpr ?_)
        exact ⟨((n - 1) / 2 - 1) / 2 + (n - 1) / 2, hs, i,
          cornerWallSchedule_of_ge hn le_rfl i⟩

private lemma cornerWallSchedule_step_dist_le {n : ℕ} (hn : 3 ≤ n) (t : ℕ) (i : Fin 1) :
    Combinatorics.Grid.rectGridDist (cornerWallSchedule n hn t i)
      (cornerWallSchedule n hn (t + 1) i) ≤ 1 := by
  by_cases h1 : t + 1 ≤ ((n - 1) / 2 - 1) / 2
  · rw [cornerWallSchedule_of_le hn (by omega) i, cornerWallSchedule_of_le hn h1 i,
      Combinatorics.Grid.rectGridDist_def]
    dsimp only
    omega
  · by_cases h2 : t ≤ ((n - 1) / 2 - 1) / 2
    · rw [cornerWallSchedule_of_le hn h2 i,
        cornerWallSchedule_of_lt_le hn (by omega) (by omega) i,
        Combinatorics.Grid.rectGridDist_def]
      dsimp only
      omega
    · by_cases h3 : t + 1 ≤ ((n - 1) / 2 - 1) / 2 + (n - 1) / 2
      · rw [cornerWallSchedule_of_lt_le hn (by omega) (by omega) i,
          cornerWallSchedule_of_lt_le hn (by omega) h3 i,
          Combinatorics.Grid.rectGridDist_def]
        dsimp only
        omega
      · rw [cornerWallSchedule_of_ge hn (by omega) i,
          cornerWallSchedule_of_ge hn (by omega) i,
          Combinatorics.Grid.rectGridDist_def]
        dsimp only
        omega

/-- The corner-wall schedule `SimpleGraph.cornerWallSchedule` is a valid single-firefighter
distance-1 strategy on `rectGridGraph n n` with initial fire `{gridCenter n _}` for all `n ≥ 3`. -/
theorem isFirefighterStrategy_cornerWallSchedule (n : ℕ) (hn : 3 ≤ n) :
    IsFirefighterStrategy (Combinatorics.Grid.rectGridGraph n n)
      {gridCenter n (by omega)} 1 (.dist 1) (cornerWallSchedule n hn) := by
  refine ⟨fun i ↦ ?_, fun t i ↦ ?_⟩
  · simpa [burntSeq_zero] using cornerWallSchedule_not_mem_burntSeq hn 0 i
  · refine ⟨cornerWallSchedule_not_mem_burntSeq hn (t + 1) i, ?_⟩
    rw [canStepMove_dist_iff]
    refine ⟨Combinatorics.Grid.preconnected_rectGridGraph n n _ _, ?_⟩
    rw [Combinatorics.Grid.rectGridGraph_edist]
    exact Nat.cast_le.mpr (cornerWallSchedule_step_dist_le hn t i)

private lemma wall_subset_defendSeq {n : ℕ} (hn : 3 ≤ n) {v : Fin n × Fin n}
    (hv : ((v.1 : ℕ) = (n - 1) / 2 ∧ (v.2 : ℕ) ≤ ((n - 1) / 2 - 1) / 2) ∨
      ((v.1 : ℕ) ≤ (n - 1) / 2 ∧ (v.2 : ℕ) = ((n - 1) / 2 - 1) / 2)) :
    v ∈ defendSeq (cornerWallSchedule n hn) (((n - 1) / 2 - 1) / 2 + (n - 1) / 2) := by
  rw [mem_defendSeq_iff]
  rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
  · refine ⟨v.2, by omega, 0, ?_⟩
    rw [cornerWallSchedule_of_le hn hv2 0]
    exact Prod.ext (Fin.ext hv1.symm) (Fin.ext rfl)
  · by_cases hv1_eq : (v.1 : ℕ) = (n - 1) / 2
    · refine ⟨((n - 1) / 2 - 1) / 2, by omega, 0, ?_⟩
      rw [cornerWallSchedule_of_le hn le_rfl 0]
      exact Prod.ext (Fin.ext hv1_eq.symm) (Fin.ext hv2.symm)
    · refine ⟨((n - 1) / 2 - 1) / 2 + ((n - 1) / 2 - v.1), by omega, 0, ?_⟩
      rw [cornerWallSchedule_of_lt_le hn (by omega) (by omega) 0]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext hv2.symm)

private lemma corner_not_mem_burntSeq {n : ℕ} (hn : 3 ≤ n) {t : ℕ} {v : Fin n × Fin n}
    (hv : v ∈ burntSeq (Combinatorics.Grid.rectGridGraph n n) {gridCenter n (by omega)}
      (cornerWallSchedule n hn) t) :
    ¬ ((v.1 : ℕ) ≤ (n - 1) / 2 ∧ (v.2 : ℕ) ≤ ((n - 1) / 2 - 1) / 2) := by
  induction t generalizing v with
  | zero =>
    simp only [burntSeq_zero, Set.mem_singleton_iff] at hv
    subst hv
    simp only [gridCenter_fst, gridCenter_snd, Fin.val_mk]
    omega
  | succ t ih =>
    have hv_orig := hv
    rw [burntSeq_succ] at hv
    rcases hv with hv' | ⟨⟨u, hu, hadj⟩, _⟩
    · exact ih hv'
    · rintro ⟨hv1, hv2⟩
      have hu_not := ih hu
      have hdist : Combinatorics.Grid.rectGridDist u v = 1 :=
        Combinatorics.Grid.rectGridGraph_adj.mp hadj
      rw [Combinatorics.Grid.rectGridDist_def] at hdist
      have hwall :
          ((v.1 : ℕ) = (n - 1) / 2 ∧ (v.2 : ℕ) ≤ ((n - 1) / 2 - 1) / 2) ∨
          ((v.1 : ℕ) ≤ (n - 1) / 2 ∧ (v.2 : ℕ) = ((n - 1) / 2 - 1) / 2) := by
        omega
      have hv_def := wall_subset_defendSeq hn hwall
      exact (isFirefighterStrategy_cornerWallSchedule n hn).disjoint_burntSeq_defendSeq
        (t + 1) _ |>.notMem_of_mem_left hv_orig hv_def

/-- Explicit corner-wall lower bound on `rectGridGraph n n` for all `n ≥ 3`:
with `m = (n - 1) / 2` and `k = (m - 1) / 2`, a single distance-1 firefighter saves at least
`(m + 1) * (k + 1)` vertices against a center fire. -/
theorem corner_strategy_le_maxVerticesSavedDist (n : ℕ) (hn : 3 ≤ n) :
    ((n - 1) / 2 + 1) * (((n - 1) / 2 - 1) / 2 + 1) ≤
      maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph n n)
        {gridCenter n (by omega)} 1 1 := by
  let m := (n - 1) / 2
  let k := (m - 1) / 2
  let f : Fin (m + 1) × Fin (k + 1) → Fin n × Fin n :=
    fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hf_sub : f '' Set.univ ⊆
      finalSavedSet (Combinatorics.Grid.rectGridGraph n n) {gridCenter n (by omega)}
        (cornerWallSchedule n hn) := by
    rintro v ⟨⟨a, b⟩, -, rfl⟩ hburn
    rw [finalBurntSet_def, Set.mem_iUnion] at hburn
    rcases hburn with ⟨t, ht⟩
    exact corner_not_mem_burntSeq hn ht ⟨by simp [f]; omega, by simp [f]; omega⟩
  have hcard : (f '' Set.univ).ncard = (m + 1) * (k + 1) := by
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcount : (m + 1) * (k + 1) ≤
      finalSavedCount (Combinatorics.Grid.rectGridGraph n n) {gridCenter n (by omega)}
        (cornerWallSchedule n hn) := by
    rw [← hcard, finalSavedCount_def]
    exact Set.ncard_le_ncard hf_sub (Set.toFinite _)
  exact (le_maxVerticesSavedMode_iff (Or.inl (Nat.mul_pos (Nat.succ_pos _)
    (Nat.succ_pos _)))).mpr
    ⟨cornerWallSchedule n hn, isFirefighterStrategy_cornerWallSchedule n hn, hcount⟩

end CornerWall

/-! ### 4. Asymptotic `1/8` Lower Bound and Small-Grid Witnesses -/

section AsymptoticsAndWitnesses

/-- Unconditional asymptotic `1 / 8` lower bound for distance-1 firefighting on square grids
with a center fire: for every `ε > 0`, eventually `1 / 8 - ε ≤ DRMVS(G_{n+1, n+1}, {c}; 1, 1) /
(n + 1)^2`. -/
theorem eventually_one_eighth_sub_le_drmvs_rectGrid (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (1 / 8 : ℝ) - ε ≤
      (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
        {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h0.comp (Filter.tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / ((n : ℝ) + 1) < 4 * ε :=
    htend.eventually (gt_mem_nhds (by positivity))
  refine (hev.and (Filter.eventually_ge_atTop 2)).mono fun n ⟨hn_eps, hn2⟩ ↦ ?_
  have hcorn := corner_strategy_le_maxVerticesSavedDist (n + 1) (by omega)
  have h1 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have h2 : n - 1 ≤ 4 * ((n / 2 - 1) / 2 + 1) := by omega
  have h1r : (n : ℝ) + 1 ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : (n : ℝ) - 1 ≤ 4 * (((n / 2 - 1) / 2 + 1 : ℕ) : ℝ) := by
    have h2r' : ((n - 1 : ℕ) : ℝ) ≤ 4 * (((n / 2 - 1) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2r'
  have hprod_nat : ((n / 2 + 1 : ℕ) : ℝ) * (((n / 2 - 1) / 2 + 1 : ℕ) : ℝ) ≤
      (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
        {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) := by
    exact_mod_cast hcorn
  have hprod : ((n : ℝ) + 1) * ((n : ℝ) - 1) ≤
      8 * (maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1))
        {gridCenter (n + 1) (Nat.succ_pos n)} 1 1 : ℝ) := by
    have hnn1 : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hnn2 : 0 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have heps_mul : (1 : ℝ) < 4 * ε * ((n : ℝ) + 1) :=
    (div_lt_iff₀ (by positivity)).mp hn_eps
  rw [le_div_iff₀ (by positivity)]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  nlinarith

private lemma rectGrid3_burnt_card_ge_seven (p₀ p₁ : Fin 3 × Fin 3)
    (hp₀ : p₀ ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    7 ≤ (Finset.univ.filter fun v : Fin 3 × Fin 3 ↦
      v = (⟨1, by omega⟩, ⟨1, by omega⟩) ∨
      (v ≠ p₀ ∧ Combinatorics.Grid.rectGridDist (⟨1, by omega⟩, ⟨1, by omega⟩) v = 1) ∨
      (v ≠ p₀ ∧ v ≠ p₁ ∧
        ∃ u : Fin 3 × Fin 3,
          Combinatorics.Grid.rectGridDist (⟨1, by omega⟩, ⟨1, by omega⟩) u = 1 ∧
          u ≠ p₀ ∧ Combinatorics.Grid.rectGridDist u v = 1)).card := by
  revert p₀ p₁ hp₀
  decide

/-- Concrete exact small-grid witness: on the `3 × 3` grid with initial fire at the center
`(1, 1)` and `b = 1` distance-1 firefighter, `DRMVS = 2`. -/
theorem maxVerticesSavedDist_rectGridGraph_three :
    maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph 3 3)
      {gridCenter 3 (by omega)} 1 1 = 2 := by
  let c : Fin 3 × Fin 3 := gridCenter 3 (by omega)
  change maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph 3 3) {c} 1 1 = 2
  apply le_antisymm
  · refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
    have hc : c = (⟨1, by omega⟩, ⟨1, by omega⟩) := by rfl
    have hp0 : pos 0 0 ≠ (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      intro heq
      exact hpos.1 0 (by simpa [c, hc] using heq)
    let S : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun v : Fin 3 × Fin 3 ↦
      v = (⟨1, by omega⟩, ⟨1, by omega⟩) ∨
      (v ≠ pos 0 0 ∧
        Combinatorics.Grid.rectGridDist (⟨1, by omega⟩, ⟨1, by omega⟩) v = 1) ∨
      (v ≠ pos 0 0 ∧ v ≠ pos 1 0 ∧
        ∃ u : Fin 3 × Fin 3,
          Combinatorics.Grid.rectGridDist (⟨1, by omega⟩, ⟨1, by omega⟩) u = 1 ∧
          u ≠ pos 0 0 ∧ Combinatorics.Grid.rectGridDist u v = 1)
    have hS_sub : (S : Set (Fin 3 × Fin 3)) ⊆
        finalBurntSet (Combinatorics.Grid.rectGridGraph 3 3) {c} pos := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hv
      have hdef0 : ∀ x, x ≠ pos 0 0 → x ∉ defendSeq pos 0 := by
        rintro x hx ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        exact hx hi.symm
      have hdef1 : ∀ x, x ≠ pos 0 0 → x ≠ pos 1 0 → x ∉ defendSeq pos 1 := by
        intro x hx0 hx1 hmem
        rw [mem_defendSeq_iff] at hmem
        rcases hmem with ⟨s, hs, i, hi⟩
        rw [Fin.eq_zero i] at hi
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact hx0 hi.symm
        · exact hx1 hi.symm
      rcases hv with rfl | ⟨hv0, hdv⟩ | ⟨hv0, hv1, u, hdu, hu0, huv⟩
      · exact burntSeq_subset_finalBurntSet _ _ _ 0 (by simp [c, hc])
      · refine burntSeq_subset_finalBurntSet _ _ _ 1 (Or.inr ⟨⟨c, rfl, ?_⟩, hdef0 v hv0⟩)
        rw [Combinatorics.Grid.rectGridGraph_adj, hc]
        exact hdv
      · have hu1 : u ∈ burntSeq (Combinatorics.Grid.rectGridGraph 3 3) {c} pos 1 := by
          refine Or.inr ⟨⟨c, rfl, ?_⟩, hdef0 u hu0⟩
          rw [Combinatorics.Grid.rectGridGraph_adj, hc]
          exact hdu
        refine burntSeq_subset_finalBurntSet _ _ _ 2 (Or.inr ⟨⟨u, hu1, ?_⟩, hdef1 v hv0 hv1⟩)
        exact Combinatorics.Grid.rectGridGraph_adj.mpr huv
    have hcard7 : 7 ≤ (finalBurntSet (Combinatorics.Grid.rectGridGraph 3 3) {c} pos).ncard := by
      have hle := Set.ncard_le_ncard hS_sub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hle
      exact (rectGrid3_burnt_card_ge_seven (pos 0 0) (pos 1 0) hp0).trans hle
    rw [finalSavedCount_eq_card_sub, Fintype.card_prod, Fintype.card_fin]
    omega
  · simpa [c] using corner_strategy_le_maxVerticesSavedDist 3 (by omega)

/-- Concrete `7 × 7` non-vacuity and nontriviality witness: with fire at the center `(3, 3)` and
`b = 1` distance-1 firefighter, at least `8` vertices are saved. -/
theorem eight_le_maxVerticesSavedDist_rectGridGraph_seven :
    8 ≤ maxVerticesSavedDist (Combinatorics.Grid.rectGridGraph 7 7)
      {gridCenter 7 (by omega)} 1 1 := by
  simpa using corner_strategy_le_maxVerticesSavedDist 7 (by omega)

end AsymptoticsAndWitnesses

end SimpleGraph
