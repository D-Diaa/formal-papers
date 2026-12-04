/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Odd-Girth Minimum-Degree Bounds and Iterative Edge-Deletion Bipartization

This module develops the general Andrásfai–Erdős–Sós (1974) minimum-degree inequality for
nonbipartite simple graphs of odd girth at least `5`, together with iterative minimum-degree
edge-deletion bipartization and concrete sharpness witnesses:

1. **Shortest odd cycle neighbor bound**: in any nonbipartite simple graph `G` with
   `5 ≤ G.eoddGirth` (equivalently, triangle-free), there exists a shortest odd simple cycle
   `c : ℕ → V` of length `G.oddGirth ≥ 5` such that every vertex `u : V` has at most `2`
   neighbors among the vertices of `c`.
2. **Andrásfai–Erdős–Sós odd-girth minimum-degree bound**: every nonempty finite nonbipartite
   simple graph `G` with `5 ≤ G.eoddGirth` satisfies `G.oddGirth * G.minDegree ≤ 2 * |V|`,
   yielding a vertex of degree at most `2 * |V| / L` (and real form `2 * |V| / ℓ` for `3 < ℓ`).
3. **Iterative edge-deletion bipartization**: every finite simple graph `G` with
   `(L : ℕ∞) ≤ G.eoddGirth` (`5 ≤ L`) contains a bipartite spanning subgraph `H ≤ G` obtained by
   deleting at most `2 * |V|^2 / L` edges (proved by strong induction on the number of
   non-isolated vertices, deleting all edges incident to a minimum-positive-degree vertex at each
   step), with real-valued corollary `2 * |V|^2 / ℓ` for `3 < ℓ`.
4. **Sharpness and boundary witnesses**: `K_4` (`⊤ : SimpleGraph (Fin 4)`) has odd girth `3` and
   violates `G.oddGirth * G.minDegree ≤ 2 * |V|` (`9 > 8`), showing `5 ≤ G.eoddGirth` is sharp;
   `C_5` (`cycleGraph 5`) attains equality `5 * 2 = 2 * 5`.

## Main declarations

* `SimpleGraph.exists_min_odd_cycle_le_two_neighbors`: shortest odd cycle of length `G.oddGirth`
  with at most `2` neighbors per vertex.
* `SimpleGraph.oddGirth_mul_minDegree_le_two_mul_card`: general Andrásfai–Erdős–Sós bound
  `G.oddGirth * G.minDegree ≤ 2 * Fintype.card V`.
* `SimpleGraph.exists_degree_le_two_mul_card_div_of_le_eoddGirth`,
  `SimpleGraph.exists_degree_le_two_mul_card_div_real`: integer and real minimum-degree upper
  bounds from odd girth.
* `SimpleGraph.exists_isBipartite_le_card_sdiff_edgeFinset_le`,
  `SimpleGraph.exists_isBipartite_le_card_sdiff_edgeFinset_div`: iterative minimum-degree
  edge-deletion bipartization in integer and real forms.
* `SimpleGraph.not_isBipartite_top_fin_four`, `SimpleGraph.eoddGirth_top_fin_four`,
  `SimpleGraph.oddGirth_top_fin_four`, `SimpleGraph.oddGirth_mul_minDegree_top_fin_four`,
  `SimpleGraph.two_mul_card_lt_oddGirth_mul_minDegree_top_fin_four`,
  `SimpleGraph.top_fin_four_oddGirth_degree_counterexample`: `K_4` boundary witness at odd girth
  `3`.
* `SimpleGraph.oddGirth_mul_minDegree_cycleGraph_five`,
  `SimpleGraph.cycleGraph_five_oddGirth_degree_sharpness`: `C_5` equality witness.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Shortest Odd Cycle Neighbor Bound -/

section MinOddCycle

private def walkOfPeriodicSeq {V : Type*} {G : SimpleGraph V} (c : ℕ → V)
    (hc : ∀ n, G.Adj (c n) (c (n + 1))) (a : ℕ) : (m : ℕ) → G.Walk (c a) (c (a + m))
  | 0 => Walk.nil
  | m + 1 =>
    (Walk.cons (hc a) (walkOfPeriodicSeq c hc (a + 1) m)).copy rfl (by
      rw [Nat.add_assoc, Nat.add_comm 1 m])

private lemma walkOfPeriodicSeq_length {V : Type*} {G : SimpleGraph V} (c : ℕ → V)
    (hc : ∀ n, G.Adj (c n) (c (n + 1))) (a m : ℕ) :
    (walkOfPeriodicSeq c hc a m).length = m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp [walkOfPeriodicSeq, ih]

private lemma oddGirth_le_of_periodic_seq {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (hL : Odd L) (c : ℕ → V) (hc_per : ∀ n, c (n + L) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1))) :
    G.oddGirth ≤ L := by
  let w0 := walkOfPeriodicSeq c hc_adj 0 L
  have hend : c (0 + L) = c 0 := by simpa using hc_per 0
  let w : G.Walk (c 0) (c 0) := w0.copy rfl hend
  have hwlen : w.length = L := by
    simpa [w, w0] using walkOfPeriodicSeq_length c hc_adj 0 L
  exact hwlen ▸ w.oddGirth_le_length_of_odd (hwlen ▸ hL)

private lemma five_le_oddGirth {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) (hg5 : 5 ≤ G.eoddGirth) : 5 ≤ G.oddGirth := by
  have hcast : (5 : ℕ∞) ≤ (G.oddGirth : ℕ∞) := by
    simpa [natCast_oddGirth_eq_eoddGirth hnb] using hg5
  exact ENat.natCast_le_natCast.mp hcast

private lemma chord_periodic_seq {V : Type*} {G : SimpleGraph V} {c : ℕ → V}
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1))) (u : V) (a L : ℕ) (hL : 1 ≤ L)
    (hu1 : G.Adj u (c a)) (hu2 : G.Adj u (c (a + L))) :
    ∃ c' : ℕ → V, (∀ n, c' (n + (L + 2)) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1))) := by
  let f : ℕ → V := fun r ↦ if r = 0 then u else c (a + r - 1)
  refine ⟨fun n ↦ f (n % (L + 2)), fun n ↦ by simp [Nat.add_mod_right], fun n ↦ ?_⟩
  dsimp only
  have hlt : n % (L + 2) < L + 2 := Nat.mod_lt n (by omega)
  by_cases hr0 : n % (L + 2) = 0
  · have hmod1 : (n + 1) % (L + 2) = 1 := by
      rw [← Nat.mod_add_mod, hr0]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hr0, hmod1]
    simpa [f] using hu1
  · by_cases hrL : n % (L + 2) = L + 1
    · have hmod0 : (n + 1) % (L + 2) = 0 := by
        rw [← Nat.mod_add_mod, hrL, Nat.mod_self]
      rw [hrL, hmod0]
      have hstep : a + (L + 1) - 1 = a + L := by omega
      simpa [f, hr0, hstep] using hu2.symm
    · have hmod : (n + 1) % (L + 2) = n % (L + 2) + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp only [f, hr0, show n % (L + 2) + 1 ≠ 0 by omega, ↓reduceIte]
      rw [show a + (n % (L + 2) + 1) - 1 = (a + n % (L + 2) - 1) + 1 by omega]
      exact hc_adj _

private lemma chord_gap_bounds {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : ℕ → V}
    (hk_odd : Odd k) (hc_per : ∀ n, c (n + k) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1)))
    (hk_min : ∀ L : ℕ, Odd L →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L)
    (u : V) {i j : ℕ} (hij : i < j) (hjk : j < k)
    (hui : G.Adj u (c i)) (huj : G.Adj u (c j)) :
    ((j - i) % 2 = 1 → k ≤ j - i + 2) ∧ ((j - i) % 2 = 0 → j - i ≤ 2) := by
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hoddL : Odd (j - i + 2) := Nat.odd_iff.mpr (by omega)
    exact hk_min (j - i + 2) hoddL
      (chord_periodic_seq hc_adj u i (j - i) (by omega) hui
        (by rwa [show i + (j - i) = j by omega]))
  · obtain ⟨m, hm⟩ := hk_odd
    have hoddL : Odd (k - (j - i) + 2) := Nat.odd_iff.mpr (by omega)
    have hmin := hk_min (k - (j - i) + 2) hoddL
      (chord_periodic_seq hc_adj u j (k - (j - i)) (by omega) huj
        (by rw [show j + (k - (j - i)) = i + k by omega, hc_per i]; exact hui))
    omega

private lemma no_three_neighbors_on_min_odd_cycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : ℕ → V} (hk5 : 5 ≤ k) (hk_odd : Odd k) (hc_per : ∀ n, c (n + k) = c n)
    (hc_adj : ∀ n, G.Adj (c n) (c (n + 1)))
    (hk_min : ∀ L : ℕ, Odd L →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L)
    (u : V) {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hzk : z < k)
    (hux : G.Adj u (c x)) (huy : G.Adj u (c y)) (huz : G.Adj u (c z)) : False := by
  have h1 := chord_gap_bounds hk_odd hc_per hc_adj hk_min u hxy (by omega) hux huy
  have h2 := chord_gap_bounds hk_odd hc_per hc_adj hk_min u hyz hzk huy huz
  have h3 := chord_gap_bounds hk_odd hc_per hc_adj hk_min u (by omega) hzk hux huz
  omega

/-- On an arbitrary simple graph `G` that is nonbipartite and satisfies `5 ≤ G.eoddGirth`, there
exists a shortest odd cycle `c : ℕ → V` of length `G.oddGirth ≥ 5` represented periodically on `ℕ`,
injective on `Fin G.oddGirth`, and such that every vertex `u : V` has at most `2` neighbors among
the cycle vertices `c 0, ..., c (G.oddGirth - 1)`. -/
theorem exists_min_odd_cycle_le_two_neighbors {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnb : ¬ G.IsBipartite) (hg5 : 5 ≤ G.eoddGirth) :
    ∃ c : ℕ → V,
      5 ≤ G.oddGirth ∧
      Odd G.oddGirth ∧
      (∀ n : ℕ, c (n + G.oddGirth) = c n) ∧
      (∀ n : ℕ, G.Adj (c n) (c (n + 1))) ∧
      Function.Injective (fun i : Fin G.oddGirth ↦ c i.1) ∧
      ∀ u : V, (Finset.univ.filter fun i : Fin G.oddGirth ↦ G.Adj u (c i.1)).card ≤ 2 := by
  obtain ⟨a, w, hw, hw_odd, hlen⟩ := exists_oddGirth_eq_length hnb
  have hk5 : 5 ≤ G.oddGirth := five_le_oddGirth hnb hg5
  have hk_odd : Odd G.oddGirth := odd_oddGirth hnb
  let k := G.oddGirth
  let c : ℕ → V := fun n ↦ w.getVert (n % k)
  have hc_per : ∀ n, c (n + k) = c n := fun n ↦ by
    dsimp [c]
    rw [Nat.add_mod_right]
  have hc_adj : ∀ n, G.Adj (c n) (c (n + 1)) := fun n ↦ by
    dsimp [c]
    have hlt : n % k < w.length := by rw [← hlen]; exact Nat.mod_lt n (by omega)
    have hadj_step := w.adj_getVert_succ hlt
    by_cases hsucc : n % k + 1 < k
    · have hmod : (n + 1) % k = n % k + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsucc]
      rw [hmod]
      exact hadj_step
    · have heq_len : n % k + 1 = k := by
        have := Nat.mod_lt n (show 0 < k by omega)
        omega
      have hmod : (n + 1) % k = 0 := by
        rw [← Nat.mod_add_mod, heq_len, Nat.mod_self]
      rw [hmod, Walk.getVert_zero]
      rwa [show n % k + 1 = w.length by omega, Walk.getVert_length] at hadj_step
  have hc_inj : Function.Injective (fun i : Fin k ↦ c i.1) := by
    intro i j hij
    apply Fin.ext
    have hi : i.1 ≤ w.length - 1 := by omega
    have hj : j.1 ≤ w.length - 1 := by omega
    have hij' : w.getVert i.1 = w.getVert j.1 := by
      simpa [c, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] using hij
    exact hw.getVert_injOn' hi hj hij'
  have hk_min : ∀ L : ℕ, Odd L →
      (∃ c' : ℕ → V, (∀ n, c' (n + L) = c' n) ∧ (∀ n, G.Adj (c' n) (c' (n + 1)))) → k ≤ L := by
    rintro L hL ⟨c', hc'per, hc'adj⟩
    exact oddGirth_le_of_periodic_seq hL c' hc'per hc'adj
  refine ⟨c, hk5, hk_odd, hc_per, hc_adj, hc_inj, fun u ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  rw [Finset.two_lt_card] at hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have hne_xy : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have hne_xz : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
  have hne_yz : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_xy with h1 | h1
  · rcases Nat.lt_or_gt_of_ne hne_yz with h2 | h2
    · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
        h1 h2 z.2 hx hy hz
    · rcases Nat.lt_or_gt_of_ne hne_xz with h3 | h3
      · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
          h3 h2 y.2 hx hz hy
      · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
          h3 h1 y.2 hz hx hy
  · rcases Nat.lt_or_gt_of_ne hne_yz with h2 | h2
    · rcases Nat.lt_or_gt_of_ne hne_xz with h3 | h3
      · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
          h1 h3 z.2 hy hx hz
      · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
          h2 h3 x.2 hy hz hx
    · exact no_three_neighbors_on_min_odd_cycle hk5 hk_odd hc_per hc_adj hk_min u
        h2 h1 x.2 hz hy hx

end MinOddCycle

/-! ### 2. Andrásfai–Erdős–Sós Odd-Girth Minimum-Degree Bound -/

section OddGirthDegreeBounds

/-- **General Andrásfai–Erdős–Sós odd-girth minimum-degree bound.** For any nonempty finite
nonbipartite simple graph `G` with `5 ≤ G.eoddGirth`, the odd girth and minimum degree satisfy
`G.oddGirth * G.minDegree ≤ 2 * Fintype.card V`. -/
theorem oddGirth_mul_minDegree_le_two_mul_card
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) (hg5 : 5 ≤ G.eoddGirth) :
    G.oddGirth * G.minDegree ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨c, -, -, -, -, -, hle2⟩ := exists_min_odd_cycle_le_two_neighbors G hnb hg5
  have hsum_eq : ∑ i : Fin G.oddGirth, G.degree (c i.1) =
      ∑ u : V, (Finset.univ.filter fun i : Fin G.oddGirth ↦ G.Adj u (c i.1)).card := by
    have hdeg_i : ∀ i : Fin G.oddGirth, G.degree (c i.1) =
        ∑ u : V, if G.Adj u (c i.1) then 1 else 0 := fun i ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    simp_rw [hdeg_i, Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hlow : G.oddGirth * G.degree v₀ ≤ ∑ i : Fin G.oddGirth, G.degree (c i.1) := by
    calc G.oddGirth * G.degree v₀ = ∑ _i : Fin G.oddGirth, G.degree v₀ := by simp
      _ ≤ ∑ i : Fin G.oddGirth, G.degree (c i.1) :=
        Finset.sum_le_sum fun i _ ↦ hv₀ ▸ G.minDegree_le_degree (c i.1)
  have hhigh : ∑ u : V, (Finset.univ.filter fun i : Fin G.oddGirth ↦ G.Adj u (c i.1)).card ≤
      2 * Fintype.card V := by
    calc ∑ u : V, (Finset.univ.filter fun i : Fin G.oddGirth ↦ G.Adj u (c i.1)).card
        ≤ ∑ _u : V, 2 := Finset.sum_le_sum fun u _ ↦ hle2 u
      _ = 2 * Fintype.card V := by simp [mul_comm]
  rw [hv₀]
  omega

/-- Every nonempty finite nonbipartite simple graph `G` with `(L : ℕ∞) ≤ G.eoddGirth` (`5 ≤ L`)
has a vertex `v` satisfying `G.degree v * L ≤ 2 * Fintype.card V`. -/
theorem exists_degree_le_two_mul_card_div_of_le_eoddGirth
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) {L : ℕ} (hL5 : 5 ≤ L) (hL : (L : ℕ∞) ≤ G.eoddGirth) :
    ∃ v : V, G.degree v * L ≤ 2 * Fintype.card V := by
  have hg5 : 5 ≤ G.eoddGirth := le_trans (by exact_mod_cast hL5) hL
  have hL_le : L ≤ G.oddGirth := by
    have hcast : (L : ℕ∞) ≤ (G.oddGirth : ℕ∞) := by
      simpa [natCast_oddGirth_eq_eoddGirth hnb] using hL
    exact ENat.natCast_le_natCast.mp hcast
  have hbound := oddGirth_mul_minDegree_le_two_mul_card G hnb hg5
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  refine ⟨v, ?_⟩
  calc G.degree v * L = L * G.minDegree := by rw [← hv, mul_comm]
    _ ≤ G.oddGirth * G.minDegree := Nat.mul_le_mul_right _ hL_le
    _ ≤ 2 * Fintype.card V := hbound

private lemma five_le_oddGirth_of_real_bound {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) {ℓ : ℝ} (hℓ3 : 3 < ℓ) (hℓ : ℓ ≤ (G.oddGirth : ℝ)) :
    5 ≤ G.oddGirth := by
  have h3_lt_real : (3 : ℝ) < (G.oddGirth : ℝ) := lt_of_lt_of_le hℓ3 hℓ
  have h3_lt_nat : 3 < G.oddGirth := by exact_mod_cast h3_lt_real
  obtain ⟨m, hm⟩ := odd_oddGirth hnb
  omega

/-- Real-valued form of the Andrásfai–Erdős–Sós minimum-degree bound: if `G` is nonempty, finite,
nonbipartite, `3 < ℓ`, and `¬ G.IsBipartite → ℓ ≤ (G.oddGirth : ℝ)`, then some vertex `v`
satisfies `(G.degree v : ℝ) ≤ 2 * (Fintype.card V : ℝ) / ℓ`. -/
theorem exists_degree_le_two_mul_card_div_real
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) {ℓ : ℝ} (hℓ3 : 3 < ℓ)
    (hℓ : ¬ G.IsBipartite → ℓ ≤ (G.oddGirth : ℝ)) :
    ∃ v : V, (G.degree v : ℝ) ≤ 2 * (Fintype.card V : ℝ) / ℓ := by
  have hℓ_le_real : ℓ ≤ (G.oddGirth : ℝ) := hℓ hnb
  have hg5_nat : 5 ≤ G.oddGirth := five_le_oddGirth_of_real_bound hnb hℓ3 hℓ_le_real
  obtain ⟨v, hv⟩ := exists_degree_le_two_mul_card_div_of_le_eoddGirth G hnb hg5_nat
    (by rw [natCast_oddGirth_eq_eoddGirth hnb])
  refine ⟨v, ?_⟩
  have hℓpos : 0 < ℓ := by linarith
  rw [le_div_iff₀ hℓpos]
  have hv_real : (G.degree v : ℝ) * (G.oddGirth : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hv
  calc (G.degree v : ℝ) * ℓ ≤ (G.degree v : ℝ) * (G.oddGirth : ℝ) :=
        mul_le_mul_of_nonneg_left hℓ_le_real (Nat.cast_nonneg _)
    _ ≤ 2 * (Fintype.card V : ℝ) := hv_real

end OddGirthDegreeBounds

/-! ### 3. Iterative Edge-Deletion Bipartization -/

section IterativeBipartization

private lemma not_isBipartite_induce_pos_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnb : ¬ G.IsBipartite) :
    ¬ (G.induce {v : V | 0 < G.degree v}).IsBipartite := by
  rintro ⟨c⟩
  apply hnb
  refine ⟨⟨fun v ↦ if hv : 0 < G.degree v then c ⟨v, hv⟩ else 0, fun {u v} huv ↦ ?_⟩⟩
  have hu : 0 < G.degree u := huv.degree_pos_left
  have hv : 0 < G.degree v := huv.degree_pos_right
  simpa [hu, hv] using c.valid (show (G.induce {x : V | 0 < G.degree x}).Adj ⟨u, hu⟩ ⟨v, hv⟩
    from huv)

private lemma exists_isBipartite_le_card_sdiff_edgeFinset_le_aux
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} (hL5 : 5 ≤ L) :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (Finset.univ.filter fun v : V ↦ 0 < G.degree v).card = m →
      (L : ℕ∞) ≤ G.eoddGirth →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
        ∀ [DecidableRel H.Adj], (G.edgeFinset \ H.edgeFinset).card * L ≤ 2 * m ^ 2 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ hm hL
    by_cases hbip : G.IsBipartite
    · refine ⟨G, le_rfl, hbip, fun {_} ↦ ?_⟩
      rw [Finset.card_eq_zero.mpr (Finset.ext fun _ ↦ by simp), zero_mul]
      exact Nat.zero_le _
    · have hS_ne : (Finset.univ.filter fun v : V ↦ 0 < G.degree v).Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h_empty
        have hbot : G = ⊥ := by
          ext u v
          simp only [bot_adj, iff_false]
          intro huv
          exact h_empty (Finset.mem_univ u) huv.degree_pos_left
        exact hbip (hbot ▸ IsBipartite.bot V)
      have hm_pos : 1 ≤ m := by
        rw [← hm, Finset.one_le_card]
        exact hS_ne
      let S : Set V := {v : V | 0 < G.degree v}
      obtain ⟨v0, hv0⟩ := hS_ne
      have hv0_mem : v0 ∈ S := (Finset.mem_filter.mp hv0).2
      have : Nonempty S := ⟨⟨v0, hv0_mem⟩⟩
      let GS := G.induce S
      have hGS_nb : ¬ GS.IsBipartite := not_isBipartite_induce_pos_degree G hbip
      have hGS_L : (L : ℕ∞) ≤ GS.eoddGirth := by
        have hcont : GS ⊑ G := ⟨Copy.induce G S⟩
        exact hL.trans hcont.eoddGirth_le
      obtain ⟨x, hx⟩ := exists_degree_le_two_mul_card_div_of_le_eoddGirth GS hGS_nb hL5 hGS_L
      have hcardS : Fintype.card S = m := by
        rw [← hm, Fintype.card_subtype]
        rfl
      have hdeg_eq : GS.degree x = G.degree x.1 := by
        apply G.degree_induce_of_support_subset
        intro w hw
        exact (G.degree_pos_iff_mem_support w).mpr hw
      have hdeg_x_bound : G.degree x.1 * L ≤ 2 * m := by
        simpa [hcardS, hdeg_eq] using hx
      let G' := G.deleteIncidenceSet x.1
      have hG'G : G' ≤ G := G.deleteIncidenceSet_le x.1
      have hG'_L : (L : ℕ∞) ≤ G'.eoddGirth := hL.trans (eoddGirth_anti hG'G)
      let S' : Finset V := Finset.univ.filter fun v : V ↦ 0 < G'.degree v
      let m' := S'.card
      have hm'_le : m' ≤ m - 1 := by
        have hsub : S' ⊆ (Finset.univ.filter fun v : V ↦ 0 < G.degree v).erase x.1 := by
          intro w hw
          have hw' : 0 < G'.degree w := (Finset.mem_filter.mp hw).2
          have hne : w ≠ x.1 := by
            intro hwx
            obtain ⟨z, hz⟩ := (G'.degree_pos_iff_exists_adj w).mp hw'
            rw [hwx, deleteIncidenceSet_adj] at hz
            exact hz.2.1 rfl
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact lt_of_lt_of_le hw' (degree_le_of_le hG'G)
        have hx_in : x.1 ∈ Finset.univ.filter fun v : V ↦ 0 < G.degree v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
        calc m' = S'.card := rfl
          _ ≤ ((Finset.univ.filter fun v : V ↦ 0 < G.degree v).erase x.1).card :=
            Finset.card_le_card hsub
          _ = m - 1 := by rw [Finset.card_erase_of_mem hx_in, hm]
      have hm'_lt : m' < m := by omega
      obtain ⟨H, hHG', hHbip, hHcard⟩ := ih m' hm'_lt G' rfl hG'_L
      refine ⟨H, hHG'.trans hG'G, hHbip, fun {_} ↦ ?_⟩
      have hsub_sdiff : G.edgeFinset \ H.edgeFinset ⊆
          (G.edgeFinset \ G'.edgeFinset) ∪ (G'.edgeFinset \ H.edgeFinset) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        by_cases he' : e ∈ G'.edgeFinset
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he', he.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, he'⟩)
      have hG'_sdiff : G.edgeFinset \ G'.edgeFinset = G.incidenceFinset x.1 := by
        rw [G.edgeFinset_deleteIncidenceSet_eq_sdiff x.1,
          Finset.sdiff_sdiff_eq_self (G.incidenceFinset_subset x.1)]
      have hcard_sdiff : (G.edgeFinset \ H.edgeFinset).card ≤
          G.degree x.1 + (G'.edgeFinset \ H.edgeFinset).card := by
        calc (G.edgeFinset \ H.edgeFinset).card
            ≤ ((G.edgeFinset \ G'.edgeFinset) ∪ (G'.edgeFinset \ H.edgeFinset)).card :=
              Finset.card_le_card hsub_sdiff
          _ ≤ (G.edgeFinset \ G'.edgeFinset).card + (G'.edgeFinset \ H.edgeFinset).card :=
              Finset.card_union_le _ _
          _ = G.degree x.1 + (G'.edgeFinset \ H.edgeFinset).card := by
              rw [hG'_sdiff, G.card_incidenceFinset_eq_degree x.1]
      have hIH := hHcard
      have hm'_sq : m' ^ 2 ≤ (m - 1) ^ 2 := Nat.pow_le_pow_left hm'_le 2
      have halg : 2 * m + 2 * (m - 1) ^ 2 ≤ 2 * m ^ 2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
        simp only [Nat.add_sub_cancel]
        nlinarith
      calc (G.edgeFinset \ H.edgeFinset).card * L
          ≤ (G.degree x.1 + (G'.edgeFinset \ H.edgeFinset).card) * L :=
            Nat.mul_le_mul_right L hcard_sdiff
        _ = G.degree x.1 * L + (G'.edgeFinset \ H.edgeFinset).card * L := Nat.add_mul _ _ _
        _ ≤ 2 * m + 2 * m' ^ 2 := Nat.add_le_add hdeg_x_bound hIH
        _ ≤ 2 * m + 2 * (m - 1) ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm'_sq) _
        _ ≤ 2 * m ^ 2 := halg

/-- **Iterative edge-deletion bipartization (integer form).** Every finite simple graph `G` with
`(L : ℕ∞) ≤ G.eoddGirth` (`5 ≤ L`) contains a bipartite spanning subgraph `H ≤ G` obtained by
deleting at most `2 * |V|^2 / L` edges (stated multiplicatively as
`(G.edgeFinset \ H.edgeFinset).card * L ≤ 2 * (Fintype.card V) ^ 2`). -/
theorem exists_isBipartite_le_card_sdiff_edgeFinset_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℕ} (hL5 : 5 ≤ L) (hL : (L : ℕ∞) ≤ G.eoddGirth) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj] [DecidableEq V],
        (G.edgeFinset \ H.edgeFinset).card * L ≤ 2 * (Fintype.card V) ^ 2 := by
  classical
  let m := (Finset.univ.filter fun v : V ↦ 0 < G.degree v).card
  obtain ⟨H, hHG, hHbip, hHcard⟩ :=
    exists_isBipartite_le_card_sdiff_edgeFinset_le_aux hL5 m G rfl hL
  refine ⟨H, hHG, hHbip, fun {hHdec} {hVdec} ↦ ?_⟩
  have hm_le : m ≤ Fintype.card V := by
    calc m ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = Fintype.card V := Finset.card_univ
  have hsq : m ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hm_le 2
  have hcard_eq : (G.edgeFinset \ H.edgeFinset).card =
      ((@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)) \
        (@SimpleGraph.edgeFinset V H (Fintype.ofFinite _))).card := by
    congr 1
    ext e
    simp
  have hbound : ((@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)) \
      (@SimpleGraph.edgeFinset V H (Fintype.ofFinite _))).card * L ≤ 2 * m ^ 2 := by
    convert hHcard
  calc (G.edgeFinset \ H.edgeFinset).card * L
      ≤ 2 * m ^ 2 := by rw [hcard_eq]; exact hbound
    _ ≤ 2 * (Fintype.card V) ^ 2 := Nat.mul_le_mul_left 2 hsq

/-- **Iterative edge-deletion bipartization (real form).** Every finite simple graph `G`
satisfying `3 < ℓ` and `¬ G.IsBipartite → ℓ ≤ (G.oddGirth : ℝ)` contains a bipartite spanning
subgraph `H ≤ G` with `((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 / ℓ`.
-/
theorem exists_isBipartite_le_card_sdiff_edgeFinset_div
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℝ} (hℓ3 : 3 < ℓ) (hℓ : ¬ G.IsBipartite → ℓ ≤ (G.oddGirth : ℝ)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj] [DecidableEq V],
        ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 / ℓ := by
  by_cases hbip : G.IsBipartite
  · refine ⟨G, le_rfl, hbip, fun {_} {_} ↦ ?_⟩
    rw [Finset.card_eq_zero.mpr (Finset.ext fun _ ↦ by simp), Nat.cast_zero]
    have hℓpos : 0 < ℓ := by linarith
    positivity
  · have hℓ_le_real : ℓ ≤ (G.oddGirth : ℝ) := hℓ hbip
    have hg5_nat : 5 ≤ G.oddGirth := five_le_oddGirth_of_real_bound hbip hℓ3 hℓ_le_real
    obtain ⟨H, hHG, hHbip, hHcard⟩ :=
      exists_isBipartite_le_card_sdiff_edgeFinset_le G hg5_nat
        (by rw [natCast_oddGirth_eq_eoddGirth hbip])
    refine ⟨H, hHG, hHbip, fun {_} {_} ↦ ?_⟩
    have hℓpos : 0 < ℓ := by linarith
    rw [le_div_iff₀ hℓpos]
    have hHcard_real :
        ((G.edgeFinset \ H.edgeFinset).card : ℝ) * (G.oddGirth : ℝ) ≤
          2 * (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast (hHcard : (G.edgeFinset \ H.edgeFinset).card * G.oddGirth ≤
        2 * (Fintype.card V) ^ 2)
    calc ((G.edgeFinset \ H.edgeFinset).card : ℝ) * ℓ
        ≤ ((G.edgeFinset \ H.edgeFinset).card : ℝ) * (G.oddGirth : ℝ) :=
          mul_le_mul_of_nonneg_left hℓ_le_real (Nat.cast_nonneg _)
      _ ≤ 2 * (Fintype.card V : ℝ) ^ 2 := hHcard_real

end IterativeBipartization

/-! ### 4. Sharpness and Boundary Witnesses -/

section Witnesses

/-- The complete graph `K_4` on `Fin 4` is not bipartite. -/
theorem not_isBipartite_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

/-- The complete graph `K_4` has extended odd girth `3`. -/
theorem eoddGirth_top_fin_four : (⊤ : SimpleGraph (Fin 4)).eoddGirth = 3 :=
  eoddGirth_top (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide)

/-- The complete graph `K_4` has odd girth `3`. -/
theorem oddGirth_top_fin_four : (⊤ : SimpleGraph (Fin 4)).oddGirth = 3 :=
  oddGirth_top (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide)

/-- On `K_4`, `G.oddGirth * G.minDegree = 9`. -/
theorem oddGirth_mul_minDegree_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).oddGirth * (⊤ : SimpleGraph (Fin 4)).minDegree = 9 := by
  rw [oddGirth_top_fin_four, minDegree_top]
  decide

/-- On `K_4`, `2 * |V| = 8 < 9 = G.oddGirth * G.minDegree`, showing that the hypothesis
`5 ≤ G.eoddGirth` in `oddGirth_mul_minDegree_le_two_mul_card` is sharp and fails at odd girth
`3`. -/
theorem two_mul_card_lt_oddGirth_mul_minDegree_top_fin_four :
    2 * Fintype.card (Fin 4) <
      (⊤ : SimpleGraph (Fin 4)).oddGirth * (⊤ : SimpleGraph (Fin 4)).minDegree := by
  rw [oddGirth_mul_minDegree_top_fin_four, Fintype.card_fin]
  decide

/-- Bundled `K_4` boundary counterexample showing failure of `G.oddGirth * G.minDegree ≤ 2 * |V|`
at odd girth `3`. -/
theorem top_fin_four_oddGirth_degree_counterexample :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 4)).eoddGirth = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).oddGirth = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).minDegree = 3 ∧
      2 * Fintype.card (Fin 4) <
        (⊤ : SimpleGraph (Fin 4)).oddGirth * (⊤ : SimpleGraph (Fin 4)).minDegree :=
  ⟨not_isBipartite_top_fin_four, eoddGirth_top_fin_four, oddGirth_top_fin_four,
    by simp, two_mul_card_lt_oddGirth_mul_minDegree_top_fin_four⟩

/-- On `C_5` (`cycleGraph 5`), equality holds in `oddGirth_mul_minDegree_le_two_mul_card`:
`5 * 2 = 2 * 5`. -/
theorem oddGirth_mul_minDegree_cycleGraph_five :
    (cycleGraph 5).oddGirth * (cycleGraph 5).minDegree = 2 * Fintype.card (Fin 5) := by
  rw [oddGirth_cycleGraph_five]
  decide

/-- Bundled `C_5` sharpness witness attaining equality `5 * 2 = 2 * 5` in the odd-girth
minimum-degree bound. -/
theorem cycleGraph_five_oddGirth_degree_sharpness :
    ¬ (cycleGraph 5).IsBipartite ∧
      (cycleGraph 5).eoddGirth = 5 ∧
      (cycleGraph 5).oddGirth = 5 ∧
      (cycleGraph 5).minDegree = 2 ∧
      (cycleGraph 5).oddGirth * (cycleGraph 5).minDegree = 2 * Fintype.card (Fin 5) :=
  ⟨eoddGirth_ne_top.mp (by rw [eoddGirth_cycleGraph_five]; decide),
    eoddGirth_cycleGraph_five, oddGirth_cycleGraph_five, by decide,
    oddGirth_mul_minDegree_cycleGraph_five⟩

end Witnesses

end SimpleGraph
