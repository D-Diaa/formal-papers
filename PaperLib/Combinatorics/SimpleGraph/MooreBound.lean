/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Ring

/-!
# Moore Lower Bounds for Finite Simple Graphs

This module develops the general **Moore lower bound** on the order of a nonempty finite simple
graph `G : SimpleGraph V` in terms of its minimum vertex degree `d` and extended girth `G.egirth`,
covering both odd-girth (`2 * t + 1 ≤ G.egirth`) and even-girth (`2 * t ≤ G.egirth`) regimes,
concrete Moore-number evaluations, the cubic girth-`≥ 12` specialization `126 ≤ Fintype.card V`,
and sharpness witnesses attaining equality (`K₄` for odd girth and `K_{3,3}` for even girth).

## Main declarations

- `SimpleGraph.mooreBoundOdd`, `SimpleGraph.mooreBoundEven`: odd-girth (`g = 2t + 1`) and
  even-girth (`g = 2t`) Moore vertex-count lower bounds, with `_def`, `@[simp]` boundary lemmas,
  step recurrences, monotonicity, and concrete evaluations (`SimpleGraph.mooreBoundEven_three_six`,
  `SimpleGraph.mooreBoundOdd_three_two`, `SimpleGraph.mooreBoundEven_three_three`,
  `SimpleGraph.mooreBoundEven_three_two`, `SimpleGraph.mooreBoundOdd_three_one`).
- `SimpleGraph.mooreBoundOdd_le_card`: for `[Nonempty V]`, minimum degree `≥ d`, and
  `(2 * t + 1 : ℕ∞) ≤ G.egirth`, `mooreBoundOdd d t ≤ Fintype.card V`.
- `SimpleGraph.mooreBoundEven_le_card`: for `[Nonempty V]`, `1 ≤ d`, `1 ≤ t`, minimum degree
  `≥ d`, and `(2 * t : ℕ∞) ≤ G.egirth`, `mooreBoundEven d t ≤ Fintype.card V`.
- `SimpleGraph.card_ge_126_of_cubic_egirth_ge_12`: every nonempty finite cubic simple graph of
  extended girth at least `12` has at least `126` vertices.
- `SimpleGraph.degree_top_fin_four`, `SimpleGraph.egirth_top_fin_four`,
  `SimpleGraph.card_top_fin_four_eq_mooreBoundOdd`,
  `SimpleGraph.mooreBoundOdd_sharpness_top_fin_four`,
  `SimpleGraph.degree_completeBipartiteGraph_fin_three_three`,
  `SimpleGraph.egirth_completeBipartiteGraph_fin_three_three`,
  `SimpleGraph.card_completeBipartiteGraph_fin_three_three_eq_mooreBoundEven`,
  `SimpleGraph.mooreBoundEven_sharpness_completeBipartiteGraph_fin_three_three`: sharpness
  witnesses attaining equality in the odd (`K₄`) and even (`K_{3,3}`) Moore bounds on
  `[Nontrivial]` carriers.
-/

@[expose] public section

open scoped BigOperators Finset

namespace SimpleGraph

/-! ### 1. Moore Numbers and Concrete Evaluations -/

section MooreNumbers

/-- The odd-girth Moore number $M_{\mathrm{odd}}(d, t) = 1 + d \sum_{k=0}^{t-1} (d - 1)^k$, giving
the lower bound on $|V(G)|$ for a graph of minimum degree at least `d` and extended girth at least
`2 * t + 1`. -/
def mooreBoundOdd (d t : ℕ) : ℕ :=
  1 + d * ∑ k ∈ Finset.range t, (d - 1) ^ k

/-- Definitional unfolding of `SimpleGraph.mooreBoundOdd`. -/
theorem mooreBoundOdd_def (d t : ℕ) :
    mooreBoundOdd d t = 1 + d * ∑ k ∈ Finset.range t, (d - 1) ^ k := rfl

/-- The even-girth Moore number $M_{\mathrm{even}}(d, t) = 2 \sum_{k=0}^{t-1} (d - 1)^k$, giving
the lower bound on $|V(G)|$ for a graph of minimum degree at least `d ≥ 1` and extended girth at
least `2 * t` (`t ≥ 1`). -/
def mooreBoundEven (d t : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.range t, (d - 1) ^ k

/-- Definitional unfolding of `SimpleGraph.mooreBoundEven`. -/
theorem mooreBoundEven_def (d t : ℕ) :
    mooreBoundEven d t = 2 * ∑ k ∈ Finset.range t, (d - 1) ^ k := rfl

@[simp, grind =]
theorem mooreBoundOdd_zero_right (d : ℕ) : mooreBoundOdd d 0 = 1 := by
  simp [mooreBoundOdd]

@[simp, grind =]
theorem mooreBoundOdd_zero_left (t : ℕ) : mooreBoundOdd 0 t = 1 := by
  simp [mooreBoundOdd]

theorem mooreBoundOdd_succ (d t : ℕ) :
    mooreBoundOdd d (t + 1) = mooreBoundOdd d t + d * (d - 1) ^ t := by
  rw [mooreBoundOdd, mooreBoundOdd, Finset.sum_range_succ, mul_add, add_assoc]

@[simp, grind =]
theorem mooreBoundOdd_one_right (d : ℕ) : mooreBoundOdd d 1 = 1 + d := by
  simp [mooreBoundOdd]

theorem mooreBoundOdd_pos (d t : ℕ) : 0 < mooreBoundOdd d t := by
  rw [mooreBoundOdd]
  omega

@[simp, grind =]
theorem mooreBoundEven_zero_right (d : ℕ) : mooreBoundEven d 0 = 0 := by
  simp [mooreBoundEven]

theorem mooreBoundEven_succ (d t : ℕ) :
    mooreBoundEven d (t + 1) = mooreBoundEven d t + 2 * (d - 1) ^ t := by
  rw [mooreBoundEven, mooreBoundEven, Finset.sum_range_succ, mul_add]

@[simp, grind =]
theorem mooreBoundEven_one_right (d : ℕ) : mooreBoundEven d 1 = 2 := by
  simp [mooreBoundEven]

/-- Monotonicity of `SimpleGraph.mooreBoundOdd` in both degree `d` and radius `t`. -/
theorem mooreBoundOdd_mono {d₁ d₂ t₁ t₂ : ℕ} (hd : d₁ ≤ d₂) (ht : t₁ ≤ t₂) :
    mooreBoundOdd d₁ t₁ ≤ mooreBoundOdd d₂ t₂ := by
  rw [mooreBoundOdd, mooreBoundOdd]
  refine Nat.add_le_add_left (Nat.mul_le_mul hd ?_) 1
  calc ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k
    _ ≤ ∑ k ∈ Finset.range t₁, (d₂ - 1) ^ k :=
        Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left (Nat.sub_le_sub_right hd 1) k
    _ ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)

/-- Monotonicity of `SimpleGraph.mooreBoundEven` in both degree `d` and radius `t`. -/
theorem mooreBoundEven_mono {d₁ d₂ t₁ t₂ : ℕ} (hd : d₁ ≤ d₂) (ht : t₁ ≤ t₂) :
    mooreBoundEven d₁ t₁ ≤ mooreBoundEven d₂ t₂ := by
  rw [mooreBoundEven, mooreBoundEven]
  refine Nat.mul_le_mul_left 2 ?_
  calc ∑ k ∈ Finset.range t₁, (d₁ - 1) ^ k
    _ ≤ ∑ k ∈ Finset.range t₁, (d₂ - 1) ^ k :=
        Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left (Nat.sub_le_sub_right hd 1) k
    _ ≤ ∑ k ∈ Finset.range t₂, (d₂ - 1) ^ k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)

/-- Relation between the odd-girth and even-girth Moore numbers: for `1 ≤ d` and `1 ≤ t`,
$M_{\mathrm{even}}(d, t) = M_{\mathrm{odd}}(d, t - 1) + (d - 1)^{t - 1}$, matching the
single-vertex breadth-first expansion $1 + 3 + 6 + 12 + 24 + 48 + 32 = 126$ at $(d, t) = (3, 6)$. -/
theorem mooreBoundEven_eq_mooreBoundOdd_add_pow {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    mooreBoundEven d t = mooreBoundOdd d (t - 1) + (d - 1) ^ (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp [mooreBoundEven_one_right, mooreBoundOdd_zero_right]
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [mooreBoundEven_succ, ih hn1, mooreBoundOdd_succ]
    have hpow : (d - 1) ^ (n + 1) = (d - 1) * (d - 1) ^ n := pow_succ' (d - 1) n
    have hd_split : 1 + (d - 1) = d := by omega
    calc mooreBoundOdd d n + (d - 1) ^ n + 2 * (d - 1) ^ (n + 1)
      _ = mooreBoundOdd d n + ((1 + (d - 1)) * (d - 1) ^ n + (d - 1) ^ (n + 1)) := by
          rw [hpow]; ring
      _ = mooreBoundOdd d n + d * (d - 1) ^ n + (d - 1) ^ (n + 1) := by
          rw [hd_split, add_assoc]

/-- Concrete evaluation $M_{\mathrm{odd}}(3, 1) = 4$ (attained by $K_4$). -/
theorem mooreBoundOdd_three_one : mooreBoundOdd 3 1 = 4 := by decide

/-- Concrete evaluation $M_{\mathrm{odd}}(3, 2) = 10$ (attained by the Petersen graph). -/
@[simp, grind =]
theorem mooreBoundOdd_three_two : mooreBoundOdd 3 2 = 10 := by decide

/-- Concrete evaluation $M_{\mathrm{even}}(3, 2) = 6$ (attained by $K_{3,3}$). -/
@[simp, grind =]
theorem mooreBoundEven_three_two : mooreBoundEven 3 2 = 6 := by decide

/-- Concrete evaluation $M_{\mathrm{even}}(3, 3) = 14$ (attained by the Heawood graph). -/
@[simp, grind =]
theorem mooreBoundEven_three_three : mooreBoundEven 3 3 = 14 := by decide

/-- Concrete evaluation $M_{\mathrm{even}}(3, 6) = 126$ (attained by the Tutte $12$-cage). -/
@[simp, grind =]
theorem mooreBoundEven_three_six : mooreBoundEven 3 6 = 126 := by decide

end MooreNumbers

/-! ### 2. Breadth-First Tree Layers and General Moore Bounds -/

section GeneralMooreBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Unique path within girth radius: if two paths `p, q : G.Walk u v` satisfy
`p.length + q.length < G.egirth`, then `p = q`. -/
private lemma eq_of_isPath_of_length_add_lt_egirth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : (p.length + q.length : ℕ∞) < G.egirth) :
    p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

/-- Every simple path `p : G.Walk u v` satisfying `2 * p.length < G.egirth` realizes the exact
extended distance `G.edist u v = p.length`. -/
private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)
  have hpq : p = q := eq_of_isPath_of_length_add_lt_egirth hp hq hsum
  rw [hpq, hq_dist, p.reachable.coe_dist_eq_edist]

/-- Appending a non-nil walk `r` on the right preserves the penultimate vertex. -/
private lemma penultimate_append_of_not_nil {u w v : V} (q : G.Walk u w) {r : G.Walk w v}
    (hr : ¬ r.Nil) : (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons hadj q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with
      | nil => exact hr hnil
      | cons _ _ => exact Walk.not_nil_cons hnil
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

/-- Appending an edge `G.Adj v w` with `w ≠ p.penultimate` to a path `p : G.Walk u v` of length
`k ≥ 1` produces a simple path whenever `2 * k + 1 < G.egirth`. -/
private lemma isPath_concat_of_ne_penultimate {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by
    cases hnil
    exact hadj.ne rfl
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦ by
    have hpen : w = r.penultimate := hr.eq_penultimate_of_mem_edges he
    have hp_pen : p.penultimate = r.penultimate := by
      rw [hp_eq, penultimate_append_of_not_nil q hr_not_nil]
    exact hw (hpen.trans hp_pen.symm)
  have hc : (Walk.cons hadj r).IsCycle :=
    (Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg Walk.length hp_eq
    rw [Walk.length_append] at this
    omega
  have hcl : ((Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

section FiniteLayers

variable [Fintype V]

/-- Distance sphere `{v : V | G.edist u v = k}` as a `Finset V` for Moore tree counting. -/
private noncomputable def mooreSphere (G : SimpleGraph V) (u : V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist u v = k

private lemma mem_mooreSphere {u v : V} {k : ℕ} :
    v ∈ mooreSphere G u k ↔ G.edist u v = k := by
  classical simp [mooreSphere]

private lemma disjoint_mooreSphere (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (mooreSphere G u i) (mooreSphere G u j) := by
  rw [Finset.disjoint_left]
  intro v hi hj
  rw [mem_mooreSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

private lemma card_mooreSphere_zero (u : V) : #(mooreSphere G u 0) = 1 := by
  have heq : mooreSphere G u 0 = {u} := by
    ext v
    simp only [mem_mooreSphere, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
    exact eq_comm
  rw [heq, Finset.card_singleton]

private lemma card_mooreSphere_one [DecidableRel G.Adj] (u : V) :
    #(mooreSphere G u 1) = G.degree u := by
  have heq : mooreSphere G u 1 = G.neighborFinset u := by
    ext v
    simp [mem_mooreSphere, mem_neighborFinset]
  rw [heq, card_neighborFinset_eq_degree]

/-- Step expansion of `mooreSphere`: for `1 ≤ k` and `2 * k + 3 ≤ G.egirth`, each vertex at
distance `k` from `u` has at least `d - 1` forward neighbors in the sphere at distance `k + 1`,
and these forward neighbor sets are pairwise disjoint. -/
private lemma card_mooreSphere_succ_ge [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 3 : ℕ∞) ≤ G.egirth) :
    (d - 1) * #(mooreSphere G u k) ≤ #(mooreSphere G u (k + 1)) := by
  classical
  have hex : ∀ v ∈ mooreSphere G u k,
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := fun v hv ↦ by
    have hed : G.edist u v = k := mem_mooreSphere.mp hv
    have hr : G.Reachable u v := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
    have hdist : G.dist u v = k := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
    exact ⟨p, hp, hpl.trans hdist⟩
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ mooreSphere G u k then
      (G.neighborFinset v).erase (Classical.choose (hex v hv)).penultimate
    else ∅
  have hfwd_sub : (mooreSphere G u k).biUnion fwd ⊆ mooreSphere G u (k + 1) := by
    intro w hw
    obtain ⟨v, hv, hwf⟩ := Finset.mem_biUnion.mp hw
    simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
    set p := Classical.choose (hex v hv)
    obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hlt1 : (2 * p.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [hpl']
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hp_cat : (p.concat hwf.2).IsPath :=
      isPath_concat_of_ne_penultimate hp hwf.2 hwf.1 hlt1
    have hlt2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, hpl']
      exact_mod_cast (by omega : 2 * (k + 1) < 2 * k + 3)
    have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlt2
    rw [Walk.length_concat, hpl'] at hed
    exact mem_mooreSphere.mpr (by exact_mod_cast hed)
  have hdisj : (mooreSphere G u k : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase,
      mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨hp₁, hpl₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    have hpl₁' : p₁.length = k := hpl₁
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨hp₂, hpl₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hpl₂' : p₂.length = k := hpl₂
    have hlt1 : (2 * p₁.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₁']; exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hlt2 : (2 * p₂.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [hpl₂']; exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 3)
    have hc₁ : (p₁.concat hw₁.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₁ hw₁.2 hw₁.1 hlt1
    have hc₂ : (p₂.concat hw₂.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₂ hw₂.2 hw₂.1 hlt2
    have hsum :
        ((p₁.concat hw₁.2).length + (p₂.concat hw₂.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, Walk.length_concat, hpl₁', hpl₂']
      exact_mod_cast (by omega : (k + 1) + (k + 1) < 2 * k + 3)
    have heq := eq_of_isPath_of_length_add_lt_egirth hc₁ hc₂ hsum
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ v ∈ mooreSphere G u k, d - 1 ≤ #(fwd v) := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = k := hpl
    have hne0 : ¬ p.Nil := fun hn ↦ by
      have hz := Walk.Nil.length_eq_zero hn
      omega
    have hadj_pen : G.Adj p.penultimate v := p.adj_penultimate hne0
    have hmem_pen : p.penultimate ∈ G.neighborFinset v :=
      (mem_neighborFinset G v p.penultimate).mpr hadj_pen.symm
    rw [Finset.card_erase_of_mem hmem_pen, card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd v) 1
  calc (d - 1) * #(mooreSphere G u k)
    _ = ∑ v ∈ mooreSphere G u k, (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ mooreSphere G u k, #(fwd v) := Finset.sum_le_sum hcard_fwd
    _ = #((mooreSphere G u k).biUnion fwd) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(mooreSphere G u (k + 1)) := Finset.card_le_card hfwd_sub

private lemma card_mooreSphere_ge_of_pos [DecidableRel G.Adj] {u : V} {d k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 1 : ℕ∞) ≤ G.egirth) :
    d * (d - 1) ^ (k - 1) ≤ #(mooreSphere G u k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, card_mooreSphere_one]
    exact hd u
  | succ n ih =>
    have hg_prev : (2 * (n + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hg_step : (2 * (n + 1) + 3 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 3 ≤ 2 * (n + 1 + 1) + 1)) hg
    have hprev := ih (Nat.succ_pos n) hg_prev
    have hstep := card_mooreSphere_succ_ge (u := u) (Nat.succ_pos n) hd hg_step
    calc d * (d - 1) ^ (n + 1)
      _ = (d - 1) * (d * (d - 1) ^ n) := by rw [pow_succ']; ring
      _ ≤ (d - 1) * #(mooreSphere G u (n + 1)) := Nat.mul_le_mul_left (d - 1) hprev
      _ ≤ #(mooreSphere G u (n + 1 + 1)) := hstep

/-- **Odd-girth Moore lower bound**: every nonempty finite simple graph of minimum degree at least
`d` and extended girth at least `2 * t + 1` has at least `mooreBoundOdd d t` vertices. -/
theorem mooreBoundOdd_le_card [Nonempty V] [DecidableRel G.Adj] {d t : ℕ}
    (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    mooreBoundOdd d t ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  let ball : Finset V := (Finset.range (t + 1)).biUnion (mooreSphere G u)
  have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint (mooreSphere G u) :=
    fun i _ j _ hij ↦ disjoint_mooreSphere u hij
  have hball_le : #ball ≤ Fintype.card V := Finset.card_le_univ ball
  have hball_eq : #ball = 1 + ∑ k ∈ Finset.range t, #(mooreSphere G u (k + 1)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', card_mooreSphere_zero, add_comm]
  have hsum_le : d * ∑ k ∈ Finset.range t, (d - 1) ^ k ≤
      ∑ k ∈ Finset.range t, #(mooreSphere G u (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    have hgk : (2 * (k + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * t + 1)) hg
    simpa using card_mooreSphere_ge_of_pos (u := u) (Nat.succ_pos k) hd hgk
  rw [mooreBoundOdd]
  omega

/-- Edge-centered half-branch for the even-girth Moore bound: for an edge `G.Adj u₀ u₁`,
`edgeBranch G u₀ u₁ k` consists of vertices `x` at distance `k` from `u₀` that remain strictly
closer to `u₀` than to `u₁` (`G.edist u₀ x < G.edist u₁ x`). -/
private noncomputable def edgeBranch (G : SimpleGraph V) (u₀ u₁ : V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun x ↦ G.edist u₀ x = k ∧ (k : ℕ∞) < G.edist u₁ x

private lemma mem_edgeBranch {u₀ u₁ x : V} {k : ℕ} :
    x ∈ edgeBranch G u₀ u₁ k ↔ G.edist u₀ x = k ∧ (k : ℕ∞) < G.edist u₁ x := by
  classical simp [edgeBranch]

private lemma disjoint_edgeBranch_of_ne (u₀ u₁ : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (edgeBranch G u₀ u₁ i) (edgeBranch G u₀ u₁ j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  rw [mem_edgeBranch] at hi hj
  exact hij (Nat.cast_injective (hi.1.symm.trans hj.1))

private lemma disjoint_edgeBranch_swap (u₀ u₁ : V) (i j : ℕ) :
    Disjoint (edgeBranch G u₀ u₁ i) (edgeBranch G u₁ u₀ j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  rw [mem_edgeBranch] at hi hj
  have h1 : (i : ℕ∞) < j := hj.1 ▸ hi.2
  have h2 : (j : ℕ∞) < i := hi.1 ▸ hj.2
  exact lt_asymm h1 h2

private lemma card_edgeBranch_zero {u₀ u₁ : V} (hadj : G.Adj u₀ u₁) :
    #(edgeBranch G u₀ u₁ 0) = 1 := by
  have heq : edgeBranch G u₀ u₁ 0 = {u₀} := by
    ext x
    simp only [mem_edgeBranch, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1.symm, fun hx ↦ ?_⟩
    subst hx
    exact ⟨rfl, edist_pos_of_ne hadj.ne.symm⟩
  rw [heq, Finset.card_singleton]

private lemma card_edgeBranch_succ_ge [DecidableRel G.Adj] {u₀ u₁ : V} (hadj : G.Adj u₀ u₁)
    {d k : ℕ} (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 4 : ℕ∞) ≤ G.egirth) :
    (d - 1) * #(edgeBranch G u₀ u₁ k) ≤ #(edgeBranch G u₀ u₁ (k + 1)) := by
  classical
  have hex : ∀ v ∈ edgeBranch G u₀ u₁ k,
      ∃ p : G.Walk u₀ v, p.IsPath ∧ p.length = k ∧ (Walk.cons hadj.symm p).IsPath := by
    intro v hv
    obtain ⟨hed₀, hlt₁⟩ := mem_edgeBranch.mp hv
    have hr : G.Reachable u₀ v := edist_ne_top_iff_reachable.mp (by rw [hed₀]; simp)
    obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
    have hdist : G.dist u₀ v = k := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed₀)
    have hpk : p.length = k := hpl.trans hdist
    have hu₁_not_mem : u₁ ∉ p.support := fun hmem ↦ by
      obtain ⟨_, r, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
      have hrl : r.length ≤ k := by
        have := congrArg Walk.length hp_eq
        rw [Walk.length_append] at this
        omega
      have hed_le : G.edist u₁ v ≤ k :=
        r.edist_le.trans (by exact_mod_cast hrl)
      exact not_lt_of_ge hed_le hlt₁
    exact ⟨p, hp, hpk, (Walk.cons_isPath_iff hadj.symm p).mpr ⟨hp, hu₁_not_mem⟩⟩
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ edgeBranch G u₀ u₁ k then
      (G.neighborFinset v).erase (Walk.cons hadj.symm (Classical.choose (hex v hv))).penultimate
    else ∅
  have hfwd_sub : (edgeBranch G u₀ u₁ k).biUnion fwd ⊆ edgeBranch G u₀ u₁ (k + 1) := by
    intro w hw
    obtain ⟨v, hv, hwf⟩ := Finset.mem_biUnion.mp hw
    simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpk, hqp⟩ := Classical.choose_spec (hex v hv)
    have hpk' : p.length = k := hpk
    set q : G.Walk u₁ v := Walk.cons hadj.symm p
    have hql : q.length = k + 1 := by simp [q, hpk']
    have hlt_q1 : (2 * q.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [hql]
      exact_mod_cast (by omega : 2 * (k + 1) + 1 < 2 * k + 4)
    have hq_cat : (q.concat hwf.2).IsPath :=
      isPath_concat_of_ne_penultimate hqp hwf.2 hwf.1 hlt_q1
    have hp_cat : (p.concat hwf.2).IsPath := by
      have hcons_eq : Walk.cons hadj.symm (p.concat hwf.2) = q.concat hwf.2 := rfl
      exact ((Walk.cons_isPath_iff hadj.symm _).mp (hcons_eq ▸ hq_cat)).1
    have hlt_p2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, hpk']
      exact_mod_cast (by omega : 2 * (k + 1) < 2 * k + 4)
    have hed₀ := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlt_p2
    rw [Walk.length_concat, hpk'] at hed₀
    have hed₁ : ((k + 1 : ℕ) : ℕ∞) < G.edist u₁ w := by
      by_contra! hle
      have hrw : G.Reachable u₁ w := (q.concat hwf.2).reachable
      obtain ⟨r, hr, hrl_dist⟩ := hrw.exists_path_of_dist
      have hrl : r.length ≤ k + 1 := by
        have : (r.length : ℕ∞) ≤ (k + 1 : ℕ) := by
          rw [hrl_dist, hrw.coe_dist_eq_edist]
          exact hle
        exact Nat.cast_le.mp this
      have hsum : (r.length + (q.concat hwf.2).length : ℕ∞) < G.egirth := by
        refine lt_of_lt_of_le ?_ hg
        rw [Walk.length_concat, hql]
        exact_mod_cast (by omega : r.length + (k + 1 + 1) < 2 * k + 4)
      have hr_eq := eq_of_isPath_of_length_add_lt_egirth hr hq_cat hsum
      have := congrArg Walk.length hr_eq
      rw [Walk.length_concat, hql] at this
      omega
    exact mem_edgeBranch.mpr ⟨by exact_mod_cast hed₀, by exact_mod_cast hed₁⟩
  have hdisj : (edgeBranch G u₀ u₁ k : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase,
      mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨_, hpk₁, hqp₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    have hpk₁' : p₁.length = k := hpk₁
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨_, hpk₂, hqp₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hpk₂' : p₂.length = k := hpk₂
    set q₁ : G.Walk u₁ v₁ := Walk.cons hadj.symm p₁
    set q₂ : G.Walk u₁ v₂ := Walk.cons hadj.symm p₂
    have hlt₁ : (2 * q₁.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [show q₁.length = k + 1 by simp [q₁, hpk₁']]
      exact_mod_cast (by omega : 2 * (k + 1) + 1 < 2 * k + 4)
    have hlt₂ : (2 * q₂.length + 1 : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [show q₂.length = k + 1 by simp [q₂, hpk₂']]
      exact_mod_cast (by omega : 2 * (k + 1) + 1 < 2 * k + 4)
    have hq₁_cat := isPath_concat_of_ne_penultimate hqp₁ hw₁.2 hw₁.1 hlt₁
    have hq₂_cat := isPath_concat_of_ne_penultimate hqp₂ hw₂.2 hw₂.1 hlt₂
    have hp₁_cat : (p₁.concat hw₁.2).IsPath :=
      ((Walk.cons_isPath_iff hadj.symm _).mp hq₁_cat).1
    have hp₂_cat : (p₂.concat hw₂.2).IsPath :=
      ((Walk.cons_isPath_iff hadj.symm _).mp hq₂_cat).1
    have hsum :
        ((p₁.concat hw₁.2).length + (p₂.concat hw₂.2).length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_concat, Walk.length_concat, hpk₁', hpk₂']
      exact_mod_cast (by omega : (k + 1) + (k + 1) < 2 * k + 4)
    have heq := eq_of_isPath_of_length_add_lt_egirth hp₁_cat hp₂_cat hsum
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ v ∈ edgeBranch G u₀ u₁ k, d - 1 ≤ #(fwd v) := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set q : G.Walk u₁ v := Walk.cons hadj.symm (Classical.choose (hex v hv))
    have hadj_pen : G.Adj q.penultimate v := q.adj_penultimate Walk.not_nil_cons
    have hmem_pen : q.penultimate ∈ G.neighborFinset v :=
      (mem_neighborFinset G v q.penultimate).mpr hadj_pen.symm
    rw [Finset.card_erase_of_mem hmem_pen, card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd v) 1
  calc (d - 1) * #(edgeBranch G u₀ u₁ k)
    _ = ∑ v ∈ edgeBranch G u₀ u₁ k, (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ edgeBranch G u₀ u₁ k, #(fwd v) := Finset.sum_le_sum hcard_fwd
    _ = #((edgeBranch G u₀ u₁ k).biUnion fwd) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(edgeBranch G u₀ u₁ (k + 1)) := Finset.card_le_card hfwd_sub

private lemma card_edgeBranch_ge [DecidableRel G.Adj] {u₀ u₁ : V} (hadj : G.Adj u₀ u₁)
    {d k : ℕ} (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * k + 2 : ℕ∞) ≤ G.egirth) :
    (d - 1) ^ k ≤ #(edgeBranch G u₀ u₁ k) := by
  induction k with
  | zero =>
    rw [pow_zero, card_edgeBranch_zero hadj]
  | succ n ih =>
    have hg_prev : (2 * n + 2 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * n + 2 ≤ 2 * (n + 1) + 2)) hg
    have hg_step : (2 * n + 4 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * n + 4 ≤ 2 * (n + 1) + 2)) hg
    calc (d - 1) ^ (n + 1)
      _ = (d - 1) * (d - 1) ^ n := pow_succ' (d - 1) n
      _ ≤ (d - 1) * #(edgeBranch G u₀ u₁ n) := Nat.mul_le_mul_left (d - 1) (ih hg_prev)
      _ ≤ #(edgeBranch G u₀ u₁ (n + 1)) := card_edgeBranch_succ_ge hadj hd hg_step

/-- **Even-girth Moore lower bound**: every nonempty finite simple graph with `1 ≤ d`, `1 ≤ t`,
minimum degree at least `d`, and extended girth at least `2 * t` has at least `mooreBoundEven d t`
vertices. -/
theorem mooreBoundEven_le_card [Nonempty V] [DecidableRel G.Adj] {d t : ℕ} (hd1 : 1 ≤ d)
    (ht : 1 ≤ t) (hd : ∀ v : V, d ≤ G.degree v) (hg : (2 * t : ℕ∞) ≤ G.egirth) :
    mooreBoundEven d t ≤ Fintype.card V := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp <| by
    rw [card_neighborFinset_eq_degree G u₀]
    exact lt_of_lt_of_le (Nat.zero_lt_of_lt hd1) (hd u₀)
  have hadj : G.Adj u₀ u₁ := (mem_neighborFinset G u₀ u₁).mp hu₁
  let leftTree : Finset V := (Finset.range (m + 1)).biUnion (edgeBranch G u₀ u₁)
  let rightTree : Finset V := (Finset.range (m + 1)).biUnion (edgeBranch G u₁ u₀)
  have hdisj_L : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint (edgeBranch G u₀ u₁) :=
    fun i _ j _ hij ↦ disjoint_edgeBranch_of_ne u₀ u₁ hij
  have hdisj_R : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint (edgeBranch G u₁ u₀) :=
    fun i _ j _ hij ↦ disjoint_edgeBranch_of_ne u₁ u₀ hij
  have hdisj_LR : Disjoint leftTree rightTree := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxL
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxR
    exact Finset.disjoint_left.mp (disjoint_edgeBranch_swap u₀ u₁ i j) hxi hxj
  have hcard_L : ∑ k ∈ Finset.range (m + 1), (d - 1) ^ k ≤ #leftTree := by
    rw [Finset.card_biUnion hdisj_L]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < m + 1 := Finset.mem_range.mp hk
    have hgk : (2 * k + 2 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (m + 1))) hg
    exact card_edgeBranch_ge hadj hd hgk
  have hcard_R : ∑ k ∈ Finset.range (m + 1), (d - 1) ^ k ≤ #rightTree := by
    rw [Finset.card_biUnion hdisj_R]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < m + 1 := Finset.mem_range.mp hk
    have hgk : (2 * k + 2 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (m + 1))) hg
    exact card_edgeBranch_ge hadj.symm hd hgk
  have hunion_le : #(leftTree ∪ rightTree) ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj_LR] at hunion_le
  rw [mooreBoundEven]
  omega

/-- **Cubic girth-`12` order lower bound**: every nonempty finite `3`-regular simple graph of
extended girth at least `12` has at least `126` vertices. -/
theorem card_ge_126_of_cubic_egirth_ge_12 [Nonempty V] [DecidableRel G.Adj]
    (hcub : ∀ v : V, G.degree v = 3) (hg : (12 : ℕ∞) ≤ G.egirth) :
    126 ≤ Fintype.card V := by
  have hg' : (2 * (6 : ℕ) : ℕ∞) ≤ G.egirth := by
    exact_mod_cast hg
  have h := mooreBoundEven_le_card (G := G) (d := 3) (t := 6) (by decide) (by decide)
    (fun v ↦ (hcub v).ge) hg'
  rwa [mooreBoundEven_three_six] at h

end FiniteLayers

end GeneralMooreBounds

/-! ### 3. Sharpness Witnesses Attaining the Odd and Even Moore Bounds -/

section SharpnessWitnesses

/-- Every vertex of $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has degree `3`. -/
theorem degree_top_fin_four (v : Fin 4) : (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
  simp

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has extended girth `3 = 2 * 1 + 1`. -/
theorem egirth_top_fin_four : (⊤ : SimpleGraph (Fin 4)).egirth = 3 :=
  egirth_top (by
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
    decide)

/-- **Odd-girth Moore sharpness ($K_4$)**: on `Fin 4` (`[Nontrivial (Fin 4)]`), $K_4$ is `3`-regular
with `egirth = 3 = 2 * 1 + 1` and attains equality
`Fintype.card (Fin 4) = mooreBoundOdd 3 1 = 4`. -/
theorem card_top_fin_four_eq_mooreBoundOdd :
    Fintype.card (Fin 4) = mooreBoundOdd 3 1 := by decide

/-- Every vertex of $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) has degree `3`. -/
theorem degree_completeBipartiteGraph_fin_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] (v : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := by
  cases v with
  | inl i =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | inr j =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The complete bipartite graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) has extended
girth `4 = 2 * 2`. -/
theorem egirth_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · let w : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (.inl 0) (.inl 0) :=
      .cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr 0))
        (.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 0) (.inl 1))
          (.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 1) (.inr 1))
            (.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 1) (.inl 0))
              .nil)))
    have hw : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [Walk.isPath_def]
      · simp
    exact hw.egirth_le_length
  · rw [le_egirth]
    intro a c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hcol : (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2 :=
      (CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable
    have hev : Even c.length :=
      isBipartite_iff_forall_walk_even_length.mp hcol a c
    obtain ⟨r, hr⟩ := hev
    exact_mod_cast (by omega : 4 ≤ c.length)

/-- Vertex count equality for $K_{3,3}$ at $(d, t) = (3, 2)$:
`Fintype.card (Fin 3 ⊕ Fin 3) = mooreBoundEven 3 2 = 6`. -/
theorem card_completeBipartiteGraph_fin_three_three_eq_mooreBoundEven :
    Fintype.card (Fin 3 ⊕ Fin 3) = mooreBoundEven 3 2 := by decide

/-- **Odd-girth Moore sharpness ($K_4$)**: on the nontrivial carrier `Fin 4`, $K_4$ is `3`-regular
with `egirth = 3 = 2 * 1 + 1` and attains equality
`mooreBoundOdd 3 1 = Fintype.card (Fin 4) = 4`. -/
theorem mooreBoundOdd_sharpness_top_fin_four :
    (∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3) ∧
      (⊤ : SimpleGraph (Fin 4)).egirth = 3 ∧
      mooreBoundOdd 3 1 = Fintype.card (Fin 4) := by
  refine ⟨degree_top_fin_four, egirth_top_fin_four, ?_⟩
  exact le_antisymm
    (mooreBoundOdd_le_card (G := (⊤ : SimpleGraph (Fin 4))) (d := 3) (t := 1)
      (fun v ↦ (degree_top_fin_four v).ge) (by rw [egirth_top_fin_four]; decide))
    (by decide)

/-- **Even-girth Moore sharpness ($K_{3,3}$)**: on the nontrivial carrier `Fin 3 ⊕ Fin 3`,
$K_{3,3}$ is `3`-regular with `egirth = 4 = 2 * 2` and attains equality
`mooreBoundEven 3 2 = Fintype.card (Fin 3 ⊕ Fin 3) = 6`. -/
theorem mooreBoundEven_sharpness_completeBipartiteGraph_fin_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).egirth = 4 ∧
      mooreBoundEven 3 2 = Fintype.card (Fin 3 ⊕ Fin 3) := by
  refine ⟨degree_completeBipartiteGraph_fin_three_three,
    egirth_completeBipartiteGraph_fin_three_three, ?_⟩
  exact le_antisymm
    (mooreBoundEven_le_card (G := completeBipartiteGraph (Fin 3) (Fin 3)) (d := 3) (t := 2)
      (by decide) (by decide) (fun v ↦ (degree_completeBipartiteGraph_fin_three_three v).ge)
      (by rw [egirth_completeBipartiteGraph_fin_three_three]; decide))
    (by decide)

end SharpnessWitnesses

end SimpleGraph
