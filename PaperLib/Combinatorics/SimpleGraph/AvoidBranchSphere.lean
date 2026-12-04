/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EdgeLift
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.MooreBound

/-!
# Branch-Avoiding Metric Spheres in High-Girth Regular Graphs and Forests

This module defines branch-avoiding metric spheres `SimpleGraph.avoidBranchSphere` for simple
graphs, proves distance additivity across geodesically star-convex avoided sets within girth
bounds, establishes exact sphere-counting formulas under both odd-girth and even-girth hypotheses,
specializes both results to acyclic graphs (forests and trees), and provides concrete examples and
sharpness witnesses on $K_4$, $L[K_4]$, $K_{3,3}$, $P_4$, and non-convex avoided sets.

## Main definitions

* `SimpleGraph.avoidBranchSphere`: the branch-avoiding metric sphere consisting of vertices at
  extended distance `ℓ` from `c` reached by a simple path of length `ℓ` whose support meets `S` at
  most at `c`.

## Main results

* `SimpleGraph.avoidBranchSphere_def`, `SimpleGraph.mem_avoidBranchSphere_iff`,
  `SimpleGraph.avoidBranchSphere_zero`, `SimpleGraph.avoidBranchSphere_subset_metricSphere`,
  `SimpleGraph.avoidBranchSphere_anti`: basic definitional, zero-radius, sphere-inclusion, and
  antitonicity API.
* `SimpleGraph.edist_eq_edist_add_of_mem_avoidBranchSphere`,
  `SimpleGraph.mem_avoidBranchSphere_iff_exists_isPath_snd_notMem`: distance additivity across
  geodesically star-convex avoided sets and first-step characterization within the girth radius.
* `SimpleGraph.ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth`,
  `SimpleGraph.ncard_avoidBranchSphere_eq`: exact sphere-counting formulas
  `(d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ (ℓ - 1)` under odd-girth and even-girth bounds.
* `SimpleGraph.mem_avoidBranchSphere_iff_of_isAcyclic`,
  `SimpleGraph.mem_avoidBranchSphere_iff_of_isAcyclic_of_convex`,
  `SimpleGraph.edist_eq_edist_add_of_mem_avoidBranchSphere_of_isAcyclic`: specializations to acyclic
  simple graphs.
* `SimpleGraph.isRegularOfDegree_edgeLift_top_fin_four`, `SimpleGraph.egirth_edgeLift_top_fin_four`,
  `SimpleGraph.card_edgeLift_top_fin_four`,
  `SimpleGraph.ncard_avoidBranchSphere_edgeLift_top_fin_four_singleton`,
  `SimpleGraph.ncard_avoidBranchSphere_edgeLift_top_fin_four_edge`,
  `SimpleGraph.ncard_avoidBranchSphere_top_fin_four`,
  `SimpleGraph.ncard_avoidBranchSphere_completeBipartiteGraph_fin_three_three`,
  `SimpleGraph.egirth_edgeLift_completeBipartiteGraph_fin_three_three`,
  `SimpleGraph.mem_avoidBranchSphere_pathGraph_four`,
  `SimpleGraph.exists_nontrivial_avoidBranchSphere_not_convex_witness`: concrete evaluations and a
  star-convexity sharpness witness on $K_4$, $L[K_4]$, $K_{3,3}$, and $P_4$.

## References

* N. Alon, S. Hoory, and N. Linial, *The Moore Bound for Irregular Graphs*, Graphs Combin. **18**
  (2002), no. 1, 53–57, `doi:10.1007/s003730200002`.
* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete (3) **18**, Springer, Berlin, 1989,
  `doi:10.1007/978-3-642-74341-2`.

## Tags

simple graph, metric sphere, girth, regular graph, acyclic graph, edge lift
-/

public section

namespace SimpleGraph

/-! ### Branch-Avoiding Metric Spheres -/

section AvoidBranchSphere

variable {V : Type*}

/-- The **branch-avoiding metric sphere** `G.avoidBranchSphere c ℓ S`: vertices `b` at distance `ℓ`
from `c` reached by a simple path of length `ℓ` whose support meets `S` at most at `c`. -/
@[expose] def avoidBranchSphere (G : SimpleGraph V) (c : V) (ℓ : ℕ) (S : Set V) : Set V :=
  {b : V | G.edist c b = ℓ ∧
    ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ ∀ v ∈ p.support, v ∈ S → v = c}

/-- Definitional expansion of `SimpleGraph.avoidBranchSphere`. -/
lemma avoidBranchSphere_def (G : SimpleGraph V) (c : V) (ℓ : ℕ) (S : Set V) :
    G.avoidBranchSphere c ℓ S =
      {b : V | G.edist c b = ℓ ∧
        ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ ∀ v ∈ p.support, v ∈ S → v = c} := rfl

/-- Membership characterization of `SimpleGraph.avoidBranchSphere`. -/
lemma mem_avoidBranchSphere_iff {G : SimpleGraph V} {c b : V} {ℓ : ℕ} {S : Set V} :
    b ∈ G.avoidBranchSphere c ℓ S ↔
      G.edist c b = ℓ ∧
        ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ ∀ v ∈ p.support, v ∈ S → v = c := Iff.rfl

/-- At radius `0`, `G.avoidBranchSphere c 0 S` is the singleton `{c}`. -/
@[simp]
lemma avoidBranchSphere_zero (G : SimpleGraph V) (c : V) (S : Set V) :
    G.avoidBranchSphere c 0 S = {c} := by
  ext b
  simp only [mem_avoidBranchSphere_iff, Nat.cast_zero, edist_eq_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1.symm, ?_⟩
  rintro rfl
  exact ⟨rfl, .nil, Walk.IsPath.nil, rfl, fun v hv _ ↦ by simpa using hv⟩

/-- Every branch-avoiding metric sphere is contained in the corresponding metric sphere. -/
lemma avoidBranchSphere_subset_metricSphere (G : SimpleGraph V) (c : V) (ℓ : ℕ) (S : Set V) :
    G.avoidBranchSphere c ℓ S ⊆ G.metricSphere c ℓ :=
  fun _ h ↦ mem_metricSphere_iff.mpr h.1

/-- `SimpleGraph.avoidBranchSphere` is antitone in the avoided set `S`. -/
lemma avoidBranchSphere_anti (G : SimpleGraph V) (c : V) (ℓ : ℕ) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    G.avoidBranchSphere c ℓ S₂ ⊆ G.avoidBranchSphere c ℓ S₁ :=
  fun _ ⟨hed, p, hp, hlen, hpS⟩ ↦ ⟨hed, p, hp, hlen, fun v hv hv1 ↦ hpS v hv (h hv1)⟩

private lemma two_add_one_lt_cast_add_one {a b : ℕ} (h : a ≤ b)
    {g : ℕ∞} (hg : (2 * (b + 1) + 1 : ℕ∞) ≤ g) : (2 * a + 1 : ℕ∞) < g :=
  lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * a + 1 < 2 * (b + 1) + 1)) hg

private lemma eq_of_isPath_of_length_add_lt_egirth' {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : (p.length + q.length : ℕ∞) < G.egirth) : p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth' {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)) hlen
  rw [eq_of_isPath_of_length_add_lt_egirth' hp hq hsum, hq_dist, p.reachable.coe_dist_eq_edist]

private lemma penultimate_append_of_not_nil' {G : SimpleGraph V} {u w v : V}
    (q : G.Walk u w) {r : G.Walk w v} (hr : ¬ r.Nil) :
    (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons hadj q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with
      | nil => exact hr hnil
      | cons _ _ => exact Walk.not_nil_cons hnil
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

private lemma isPath_concat_of_ne_penultimate' {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by cases hnil; exact hadj.ne rfl
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦ by
    have hpen : w = r.penultimate := hr.eq_penultimate_of_mem_edges he
    have hp_pen : p.penultimate = r.penultimate := by
      rw [hp_eq, penultimate_append_of_not_nil' q hr_not_nil]
    exact hw (hpen.trans hp_pen.symm)
  have hc : (Walk.cons hadj r).IsCycle :=
    (Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg Walk.length hp_eq; rw [Walk.length_append] at this; omega
  have hcl : ((Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

private lemma snd_concat_of_not_nil {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    (hp : ¬ p.Nil) (hadj : G.Adj v w) : (p.concat hadj).snd = p.snd := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ => simp [Walk.snd]

private lemma snd_dropLast_of_two_le_length {G : SimpleGraph V} {u w : V} {q : G.Walk u w}
    (hq : 2 ≤ q.length) : q.dropLast.snd = q.snd := by
  cases q with
  | nil => simp at hq
  | cons _ q₁ =>
    cases q₁ with
    | nil => simp at hq
    | cons _ _ => simp [Walk.snd]

private lemma snd_takeUntil_of_ne {G : SimpleGraph V} {u v w : V} [DecidableEq V]
    {p : G.Walk u w} (hv : v ∈ p.support) (huv : u ≠ v) :
    (p.takeUntil v hv).snd = p.snd := by
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact (huv hv.symm).elim
  | cons h p' =>
    have h' : v ∈ p'.support := by
      rw [Walk.support_cons, List.mem_cons] at hv
      exact hv.resolve_left huv.symm
    rw [Walk.takeUntil_cons h' huv h]
    simp [Walk.snd]

private lemma isPath_append_of_avoidBranch {G : SimpleGraph V} {a c b : V} {S : Set V}
    {q : G.Walk a c} {p : G.Walk c b} (hq : q.IsPath) (hp : p.IsPath)
    (hqS : ∀ v ∈ q.support, v ∈ S) (hpS : ∀ v ∈ p.support, v ∈ S → v = c) :
    (q.append p).IsPath := by
  refine (Walk.isPath_append q p).mpr ⟨hq, hp.tail, fun v hvq hvp ↦ ?_⟩
  have hvc : v = c := hpS v (List.mem_of_mem_tail hvp) (hqS v hvq)
  have hc_not : c ∉ p.support.tail := by
    have hnd := hp.support_nodup
    rw [← Walk.cons_tail_support] at hnd
    exact (List.nodup_cons.mp hnd).1
  exact hc_not (hvc ▸ hvp)

/-- **Distance additivity on convex neighborhoods**: if every vertex `a ∈ S` is connected to `c` by
a shortest path of length at most `D` lying wholly inside `S`, `b ∈ G.avoidBranchSphere c ℓ S`,
and `(2 * (D + ℓ) + 1 : ℕ∞) ≤ G.egirth`, then `G.edist a b = G.edist a c + ℓ` for all `a ∈ S`. -/
theorem edist_eq_edist_add_of_mem_avoidBranchSphere {G : SimpleGraph V} {c b : V} {D ℓ : ℕ}
    {S : Set V}
    (hS : ∀ a ∈ S, ∃ q : G.Walk a c,
      q.IsPath ∧ q.length = G.dist a c ∧ q.length ≤ D ∧ ∀ v ∈ q.support, v ∈ S)
    (hb : b ∈ G.avoidBranchSphere c ℓ S)
    (hg : (2 * (D + ℓ) + 1 : ℕ∞) ≤ G.egirth) :
    ∀ a ∈ S, G.edist a b = G.edist a c + ℓ := by
  intro a ha
  obtain ⟨_, p, hp, hplen, hpS⟩ := mem_avoidBranchSphere_iff.mp hb
  obtain ⟨q, hq, hq_dist, hq_le, hqS⟩ := hS a ha
  have hw_path : (q.append p).IsPath := isPath_append_of_avoidBranch hq hp hqS hpS
  have hlt : (2 * (q.append p).length : ℕ∞) < G.egirth := by
    refine lt_of_lt_of_le ?_ hg
    rw [Walk.length_append, hplen]
    exact_mod_cast (by omega : 2 * (q.length + ℓ) < 2 * (D + ℓ) + 1)
  rw [edist_eq_length_of_isPath_of_two_mul_lt_egirth' hw_path hlt,
    Walk.length_append, hq_dist, hplen, Nat.cast_add, q.reachable.coe_dist_eq_edist]

/-- Within odd-girth radius `(2 * ℓ + 1 : ℕ∞) ≤ G.egirth` for `1 ≤ ℓ`, membership in
`G.avoidBranchSphere c ℓ S` (when `S` is geodesically star-convex around `c` within radius `ℓ`) is
equivalent to having distance `ℓ` via a path whose first step leaves `S`. -/
theorem mem_avoidBranchSphere_iff_exists_isPath_snd_notMem {G : SimpleGraph V} {c b : V}
    {ℓ : ℕ} {S : Set V} (hℓ : 1 ≤ ℓ) (hg : (2 * ℓ + 1 : ℕ∞) ≤ G.egirth)
    (hS : ∀ a ∈ S, G.edist c a ≤ ℓ →
      ∃ q : G.Walk a c, q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ S) :
    b ∈ G.avoidBranchSphere c ℓ S ↔
      G.edist c b = ℓ ∧ ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ p.snd ∉ S := by
  constructor
  · rintro ⟨hed, p, hp, hlen, hpS⟩
    refine ⟨hed, p, hp, hlen, fun hsnd ↦ ?_⟩
    have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    exact (p.adj_snd hnp).ne (hpS p.snd (p.getVert_mem_support 1) hsnd).symm
  · rintro ⟨hed, p, hp, hlen, hsnd⟩
    refine ⟨hed, p, hp, hlen, fun v hv hvS ↦ ?_⟩
    by_contra hvc
    classical
    let p₁ := p.takeUntil v hv
    have hp₁ : p₁.IsPath := hp.takeUntil hv
    have hp₁_le : p₁.length ≤ ℓ := (p.length_takeUntil_le_length hv).trans_eq hlen
    obtain ⟨q, hq, hq_dist, hqS⟩ := hS v hvS (p₁.edist_le.trans (Nat.cast_le.mpr hp₁_le))
    have hq'_le : q.reverse.length ≤ ℓ := by
      rw [Walk.length_reverse, hq_dist, dist_comm]
      exact (G.dist_le p₁).trans hp₁_le
    have hsum : (p₁.length + q.reverse.length : ℕ∞) < G.egirth :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : p₁.length + q.reverse.length < 2 * ℓ + 1)) hg
    have hpq : p₁ = q.reverse := eq_of_isPath_of_length_add_lt_egirth' hp₁ hq.reverse hsum
    have hmem_q : q.reverse.snd ∈ q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse]
      exact q.reverse.getVert_mem_support 1
    have hsnd_eq : p.snd = q.reverse.snd := by
      calc p.snd = p₁.snd := (snd_takeUntil_of_ne hv (Ne.symm hvc)).symm
        _ = q.reverse.snd := congrArg Walk.snd hpq
    exact hsnd (hsnd_eq ▸ hqS q.reverse.snd hmem_q)

private noncomputable def avoidBranchFinset (G : SimpleGraph V) [Fintype V]
    (c : V) (S : Set V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun b ↦
    G.edist c b = k ∧ ∃ p : G.Walk c b, p.IsPath ∧ p.length = k ∧ p.snd ∉ S

private lemma mem_avoidBranchFinset {G : SimpleGraph V} [Fintype V] {c b : V} {S : Set V}
    {k : ℕ} :
    b ∈ avoidBranchFinset G c S k ↔
      G.edist c b = k ∧ ∃ p : G.Walk c b, p.IsPath ∧ p.length = k ∧ p.snd ∉ S := by
  classical simp [avoidBranchFinset]

private lemma coe_avoidBranchFinset_one {G : SimpleGraph V} [Fintype V] (c : V) (S : Set V) :
    (avoidBranchFinset G c S 1 : Set V) = G.neighborSet c \ S := by
  ext b
  rw [Finset.mem_coe, mem_avoidBranchFinset, Set.mem_sdiff, mem_neighborSet]
  constructor
  · rintro ⟨hed, p, _, hlen, hsnd⟩
    have hadj : G.Adj c b := edist_eq_one_iff_adj.mp (by simpa using hed)
    have hp_eq : p = hadj.toWalk := Walk.eq_of_length_le_one (by omega) (by simp)
    exact ⟨hadj, (by rw [hp_eq]; rfl : p.snd = b) ▸ hsnd⟩
  · rintro ⟨hadj, hbS⟩
    exact ⟨by simpa using edist_eq_one_iff_adj.mpr hadj,
      hadj.toWalk, hadj.isPath_toWalk, hadj.length_toWalk, hbS⟩

private lemma isPath_concat_of_avoidBranch {G : SimpleGraph V} {c v w : V} {k : ℕ}
    {p : G.Walk c v} (hp : p.IsPath) (hpl : p.length = k)
    (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hg : (2 * (k + 1) + 1 : ℕ∞) ≤ G.egirth) :
    (p.concat hadj).IsPath :=
  isPath_concat_of_ne_penultimate' hp hadj hw
    (hpl ▸ two_add_one_lt_cast_add_one le_rfl hg)

private lemma card_avoidBranchFinset_succ {G : SimpleGraph V} [Fintype V] [G.LocallyFinite]
    {c : V} {S : Set V} {d k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree d)
    (hg : (2 * (k + 1) + 1 : ℕ∞) ≤ G.egirth) :
    (avoidBranchFinset G c S (k + 1)).card = (d - 1) * (avoidBranchFinset G c S k).card := by
  classical
  have hex : ∀ v ∈ avoidBranchFinset G c S k,
      ∃ p : G.Walk c v, p.IsPath ∧ p.length = k ∧ p.snd ∉ S := fun v hv ↦
    (mem_avoidBranchFinset.mp hv).2
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ avoidBranchFinset G c S k then
      (G.neighborFinset v).erase (Classical.choose (hex v hv)).penultimate
    else ∅
  -- Step 1: Identify `avoidBranchFinset (k + 1)` with `biUnion fwd`.
  have hfwd_eq : avoidBranchFinset G c S (k + 1) = (avoidBranchFinset G c S k).biUnion fwd := by
    ext w
    rw [Finset.mem_biUnion]
    constructor
    · intro hw
      obtain ⟨hed_w, q, hq, hql, hqsnd⟩ := mem_avoidBranchFinset.mp hw
      have hnp_q : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      let v := q.penultimate
      let p' := q.dropLast
      have hp' : p'.IsPath := hq.dropLast
      have hp'l : p'.length = k := by simp [p', hql]
      have hp'snd : p'.snd ∉ S := by rwa [snd_dropLast_of_two_le_length (by omega)]
      have hed_v : G.edist c v = k := by
        refine le_antisymm (p'.edist_le.trans (by rw [hp'l])) ?_
        have htri : (k + 1 : ℕ∞) ≤ G.edist c v + 1 := by
          calc (k + 1 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ = G.edist c w := hed_w.symm
            _ ≤ G.edist c v + G.edist v w := G.edist_triangle
            _ = G.edist c v + 1 := by rw [edist_eq_one_iff_adj.mpr (q.adj_penultimate hnp_q)]
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (p'.edist_le.trans (by rw [hp'l])))
        rw [← hm] at htri ⊢
        have hkm : k + 1 ≤ m + 1 := by exact_mod_cast htri
        exact Nat.cast_le.mpr (by omega)
      have hv_mem : v ∈ avoidBranchFinset G c S k :=
        mem_avoidBranchFinset.mpr ⟨hed_v, p', hp', hp'l, hp'snd⟩
      refine ⟨v, hv_mem, ?_⟩
      simp only [fwd, hv_mem, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset]
      set p := Classical.choose (hex v hv_mem)
      obtain ⟨hp, hpl, _⟩ := Classical.choose_spec (hex v hv_mem)
      have hp_eq : p = p' := eq_of_isPath_of_length_add_lt_egirth' hp hp'
        (lt_of_lt_of_le (by rw [hpl, hp'l]; exact_mod_cast (by omega : k + k < 2 * (k + 1) + 1))
          hg)
      have hw_not_mem : w ∉ p'.support := by
        have hq' := hq
        rw [← Walk.concat_dropLast (q.adj_penultimate hnp_q), Walk.isPath_concat] at hq'
        exact hq'.2
      have hmem : p.penultimate ∈ p'.support := by
        rw [hp_eq]
        exact p'.getVert_mem_support (p'.length - 1)
      refine ⟨fun hweq ↦ hw_not_mem (Eq.mp (congrArg (· ∈ p'.support) hweq.symm) hmem),
        q.adj_penultimate hnp_q⟩
    · rintro ⟨v, hv, hwf⟩
      simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
      set p := Classical.choose (hex v hv)
      obtain ⟨hp, hpl, hpsnd⟩ := Classical.choose_spec (hex v hv)
      have hp_cat : (p.concat hwf.2).IsPath :=
        isPath_concat_of_avoidBranch hp hpl hwf.2 hwf.1 hg
      have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp_cat
        (lt_of_lt_of_le (by rw [Walk.length_concat, hpl]
                            exact_mod_cast (by omega : 2 * (k + 1) < 2 * (k + 1) + 1)) hg)
      rw [Walk.length_concat, hpl] at hed
      have hsnd_cat : (p.concat hwf.2).snd ∉ S := by
        rwa [snd_concat_of_not_nil (Walk.not_nil_iff_lt_length.mpr (hpl ▸ hk))]
      exact mem_avoidBranchFinset.mpr
        ⟨by exact_mod_cast hed, p.concat hwf.2, hp_cat, by rw [Walk.length_concat, hpl], hsnd_cat⟩
  -- Step 2: Prove pairwise disjointness of `fwd` via unique short paths below `G.egirth`.
  have hdisj : (avoidBranchFinset G c S k : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨hp₁, hpl₁, _⟩ := Classical.choose_spec (hex v₁ hv₁)
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨hp₂, hpl₂, _⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hc₁ := isPath_concat_of_avoidBranch hp₁ hpl₁ hw₁.2 hw₁.1 hg
    have hc₂ := isPath_concat_of_avoidBranch hp₂ hpl₂ hw₂.2 hw₂.1 hg
    have heq := eq_of_isPath_of_length_add_lt_egirth' hc₁ hc₂
      (lt_of_lt_of_le (by rw [Walk.length_concat, Walk.length_concat, hpl₁, hpl₂]
                          exact_mod_cast (by omega : (k + 1) + (k + 1) < 2 * (k + 1) + 1)) hg)
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  -- Step 3: Each fiber `fwd v` has size `d - 1`, so summing gives `(d - 1) * |F_k|`.
  have hcard_fwd : ∀ v ∈ avoidBranchFinset G c S k, (fwd v).card = d - 1 := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpl, _⟩ := Classical.choose_spec (hex v hv)
    have hmem_pen : p.penultimate ∈ G.neighborFinset v :=
      (mem_neighborFinset G v p.penultimate).mpr
        (p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (hpl ▸ hk))).symm
    have hdeg_v : (G.neighborFinset v).card = d := by
      rw [card_neighborFinset_eq_degree]
      exact hreg.degree_eq v
    rw [Finset.card_erase_of_mem hmem_pen, hdeg_v]
  calc (avoidBranchFinset G c S (k + 1)).card
      = ((avoidBranchFinset G c S k).biUnion fwd).card := by rw [hfwd_eq]
    _ = ∑ v ∈ avoidBranchFinset G c S k, (fwd v).card := Finset.card_biUnion hdisj
    _ = ∑ _v ∈ avoidBranchFinset G c S k, (d - 1) := Finset.sum_congr rfl hcard_fwd
    _ = (d - 1) * (avoidBranchFinset G c S k).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Sharp exact sphere count on branch-avoiding spheres** under odd girth `(2 * ℓ + 1 : ℕ∞) ≤
G.egirth`: for any finite `d`-regular graph, `1 ≤ ℓ`, and star-convex avoided set `S`,
`(G.avoidBranchSphere c ℓ S).ncard = (d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ (ℓ - 1)`. -/
theorem ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth {G : SimpleGraph V} [Finite V]
    [G.LocallyFinite] {c : V} {d ℓ : ℕ} {S : Set V}
    (hreg : G.IsRegularOfDegree d) (hℓ : 1 ≤ ℓ) (hg : (2 * ℓ + 1 : ℕ∞) ≤ G.egirth)
    (hS : ∀ a ∈ S, G.edist c a ≤ ℓ →
      ∃ q : G.Walk a c, q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ S) :
    (G.avoidBranchSphere c ℓ S).ncard =
      (d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ (ℓ - 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hset_eq : G.avoidBranchSphere c ℓ S = (avoidBranchFinset G c S ℓ : Set V) := by
    ext b; rw [Finset.mem_coe, mem_avoidBranchFinset]
    exact mem_avoidBranchSphere_iff_exists_isPath_snd_notMem hℓ hg hS
  rw [hset_eq, Set.ncard_coe_finset]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcard_rec : ∀ n : ℕ, (2 * (n + 1) + 1 : ℕ∞) ≤ G.egirth →
      (avoidBranchFinset G c S (n + 1)).card =
        (d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ n := fun n ↦ by
    induction n with
    | zero =>
      intro _
      rw [pow_zero, mul_one, zero_add]
      have hdiff_eq : (avoidBranchFinset G c S 1).card = (G.neighborSet c \ S).ncard := by
        rw [← Set.ncard_coe_finset, coe_avoidBranchFinset_one]
      have hdisj : Disjoint (G.neighborSet c \ S) (G.neighborSet c ∩ S) :=
        Set.disjoint_of_subset_right Set.inter_subset_right Set.disjoint_sdiff_left
      have hsum_nc : (G.neighborSet c \ S).ncard + (G.neighborSet c ∩ S).ncard = d := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.sdiff_union_inter, G.ncard_neighborSet, hreg.degree_eq c]
      omega
    | succ n ih =>
      intro hgn
      have hg_prev : (2 * (n + 1) + 1 : ℕ∞) ≤ G.egirth :=
        le_trans (by exact_mod_cast (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 1 + 1) + 1)) hgn
      rw [card_avoidBranchFinset_succ (Nat.succ_pos n) hreg hgn, ih hg_prev, pow_succ']
      ring
  exact hcard_rec m hg

/-- **Exact branch-avoiding sphere count** under `(2 * ℓ + 2 : ℕ∞) ≤ G.egirth`, a corollary of
`ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth`: for any finite `d`-regular graph,
`1 ≤ ℓ`, and geodesically star-convex avoided set `S`,
`(G.avoidBranchSphere c ℓ S).ncard = (d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ (ℓ - 1)`. -/
theorem ncard_avoidBranchSphere_eq {G : SimpleGraph V} [Finite V] [G.LocallyFinite]
    {c : V} {d ℓ : ℕ} {S : Set V}
    (hreg : G.IsRegularOfDegree d) (hℓ : 1 ≤ ℓ) (hg : (2 * ℓ + 2 : ℕ∞) ≤ G.egirth)
    (hS : ∀ a ∈ S, G.edist c a ≤ ℓ →
      ∃ q : G.Walk a c, q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ S) :
    (G.avoidBranchSphere c ℓ S).ncard =
      (d - (G.neighborSet c ∩ S).ncard) * (d - 1) ^ (ℓ - 1) :=
  ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth hreg hℓ
    (le_trans (by exact_mod_cast (by omega : 2 * ℓ + 1 ≤ 2 * ℓ + 2)) hg) hS

/-- In an acyclic graph, `b ∈ G.avoidBranchSphere c ℓ S` reduces to the existence of a simple path
of length `ℓ` from `c` to `b` avoiding `S \ {c}` (every path is automatically geodesic). -/
theorem mem_avoidBranchSphere_iff_of_isAcyclic {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {c b : V} {ℓ : ℕ} {S : Set V} :
    b ∈ G.avoidBranchSphere c ℓ S ↔
      ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ ∀ v ∈ p.support, v ∈ S → v = c := by
  refine ⟨fun h ↦ h.2, fun ⟨p, hp, hlen, hpS⟩ ↦ ⟨?_, p, hp, hlen, hpS⟩⟩
  have hlt : (2 * p.length : ℕ∞) < G.egirth := by
    rw [hacyc.egirth_eq_top]; exact ENat.natCast_lt_top _
  rw [edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp hlt, hlen]

/-- In an acyclic graph, for `1 ≤ ℓ` and star-convex `S`, membership in
`G.avoidBranchSphere c ℓ S` simplifies to the existence of a path of length `ℓ` whose first step
leaves `S`. -/
theorem mem_avoidBranchSphere_iff_of_isAcyclic_of_convex {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {c b : V} {ℓ : ℕ} {S : Set V} (hℓ : 1 ≤ ℓ)
    (hS : ∀ a ∈ S, G.edist c a ≤ ℓ →
      ∃ q : G.Walk a c, q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ S) :
    b ∈ G.avoidBranchSphere c ℓ S ↔
      ∃ p : G.Walk c b, p.IsPath ∧ p.length = ℓ ∧ p.snd ∉ S := by
  have hg : (2 * ℓ + 1 : ℕ∞) ≤ G.egirth := by rw [hacyc.egirth_eq_top]; exact le_top
  rw [mem_avoidBranchSphere_iff_exists_isPath_snd_notMem hℓ hg hS]
  refine ⟨fun h ↦ h.2, fun ⟨p, hp, hlen, hsnd⟩ ↦ ⟨?_, p, hp, hlen, hsnd⟩⟩
  have hlt : (2 * p.length : ℕ∞) < G.egirth := by
    rw [hacyc.egirth_eq_top]; exact ENat.natCast_lt_top _
  rw [edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp hlt, hlen]

/-- In an acyclic graph, branch-avoiding spheres satisfy unconditional distance additivity over
any connected-to-`c` subset `S`. -/
theorem edist_eq_edist_add_of_mem_avoidBranchSphere_of_isAcyclic {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {c b : V} {ℓ : ℕ} {S : Set V}
    (hS : ∀ a ∈ S, ∃ q : G.Walk a c, q.IsPath ∧ ∀ v ∈ q.support, v ∈ S)
    (hb : b ∈ G.avoidBranchSphere c ℓ S) :
    ∀ a ∈ S, G.edist a b = G.edist a c + ℓ := by
  intro a ha
  obtain ⟨_, p, hp, hplen, hpS⟩ := mem_avoidBranchSphere_iff.mp hb
  obtain ⟨q, hq, hqS⟩ := hS a ha
  have hw_path : (q.append p).IsPath := isPath_append_of_avoidBranch hq hp hqS hpS
  have hlt_q : (2 * q.length : ℕ∞) < G.egirth := by
    rw [hacyc.egirth_eq_top]; exact ENat.natCast_lt_top _
  have hlt_w : (2 * (q.append p).length : ℕ∞) < G.egirth := by
    rw [hacyc.egirth_eq_top]; exact ENat.natCast_lt_top _
  rw [edist_eq_length_of_isPath_of_two_mul_lt_egirth' hw_path hlt_w,
    edist_eq_length_of_isPath_of_two_mul_lt_egirth' hq hlt_q,
    Walk.length_append, hplen, Nat.cast_add]

end AvoidBranchSphere

/-! ### Concrete Examples and Sharpness Witnesses -/

section Witnesses

private lemma two_vertex_starConvex {V : Type*} {G : SimpleGraph V} {c u : V}
    (hadj : G.Adj c u) (r : ℕ) :
    ∀ a ∈ ({c, u} : Set V), G.edist c a ≤ r →
      ∃ q : G.Walk a c,
        q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ ({c, u} : Set V) := by
  rintro a (rfl | rfl) _
  · exact ⟨.nil, Walk.IsPath.nil, by simp, fun v hv ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact Or.inl hv⟩
  · refine ⟨hadj.symm.toWalk, hadj.symm.isPath_toWalk,
      by rw [Adj.length_toWalk, dist_eq_one_iff_adj.mpr hadj.symm], fun v hv ↦ ?_⟩
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp

/-- Local finiteness of `(⊤ : SimpleGraph (Fin 4)).edgeLift`. -/
noncomputable local instance instLocallyFiniteEdgeLiftTopFinFour :
    (⊤ : SimpleGraph (Fin 4)).edgeLift.LocallyFinite :=
  fun p ↦ instFintypeNeighborSetEdgeLift _ p

/-- `L[K₄]` (`(⊤ : SimpleGraph (Fin 4)).edgeLift`) is `3`-regular. -/
theorem isRegularOfDegree_edgeLift_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).edgeLift.IsRegularOfDegree 3 :=
  IsRegularOfDegree.edgeLift (fun v ↦ degree_top_fin_four v)

/-- `L[K₄]` has extended girth `6`. -/
theorem egirth_edgeLift_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).edgeLift.egirth = 6 := by
  rw [edgeLift_egirth, egirth_top_fin_four]
  decide

/-- `L[K₄]` has exactly `4 * 2 ^ 6 = 256` vertices. -/
theorem card_edgeLift_top_fin_four :
    Fintype.card (Fin 4 × ((⊤ : SimpleGraph (Fin 4)).edgeSet → Bool)) = 256 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ degree_top_fin_four v
  rw [card_edgeLift_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 4)) hreg, Fintype.card_fin]
  decide

/-- In `L[K₄]` (which has girth `6 = 2 * 2 + 2`), the branch-avoiding sphere of radius `2` around
`c = (0, fun _ ↦ false)` avoiding `{c}` has exact cardinality `3 * 2 ^ 1 = 6`. -/
theorem ncard_avoidBranchSphere_edgeLift_top_fin_four_singleton :
    let G := (⊤ : SimpleGraph (Fin 4)).edgeLift
    let c : Fin 4 × ((⊤ : SimpleGraph (Fin 4)).edgeSet → Bool) := (0, fun _ ↦ false)
    (G.avoidBranchSphere c 2 {c}).ncard = 6 := by
  intro G c
  have hS : ∀ a ∈ ({c} : Set _), G.edist c a ≤ 2 →
      ∃ q : G.Walk a c, q.IsPath ∧ q.length = G.dist a c ∧ ∀ v ∈ q.support, v ∈ ({c} : Set _) := by
    rintro a rfl _
    exact ⟨.nil, Walk.IsPath.nil, by simp, fun v hv ↦ by simpa using hv⟩
  have hinter : G.neighborSet c ∩ {c} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro hadj rfl
    exact G.irrefl hadj
  have hcnt := ncard_avoidBranchSphere_eq (G := G) (c := c) (d := 3) (ℓ := 2) (S := {c})
    isRegularOfDegree_edgeLift_top_fin_four (by decide)
    (by rw [egirth_edgeLift_top_fin_four]; decide) hS
  rw [hinter, Set.ncard_empty] at hcnt
  simpa using hcnt

/-- In `L[K₄]`, avoiding a root `c` together with one adjacent neighbor `n₁` cuts the radius-`2`
branch-avoiding sphere cardinality from `6` down to `(3 - 1) * 2 ^ 1 = 4`. -/
theorem ncard_avoidBranchSphere_edgeLift_top_fin_four_edge :
    let G := (⊤ : SimpleGraph (Fin 4)).edgeLift
    let c : Fin 4 × ((⊤ : SimpleGraph (Fin 4)).edgeSet → Bool) := (0, fun _ ↦ false)
    let n₁ := (⊤ : SimpleGraph (Fin 4)).edgeLiftNeighbor 0 (fun _ ↦ false) 1
    (G.avoidBranchSphere c 2 {c, n₁}).ncard = 4 := by
  intro G c n₁
  have hadj : G.Adj c n₁ := (edgeLift_adj_edgeLiftNeighbor _ _ _ _).mpr (by decide)
  have hinter : G.neighborSet c ∩ {c, n₁} = {n₁} := by
    ext x; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, h⟩ ↦ h.elim (fun hc ↦ (G.irrefl (hc ▸ hx)).elim) id, ?_⟩
    rintro rfl
    exact ⟨hadj, Or.inr rfl⟩
  have hcnt := ncard_avoidBranchSphere_eq (G := G) (c := c) (d := 3) (ℓ := 2) (S := {c, n₁})
    isRegularOfDegree_edgeLift_top_fin_four (by decide)
    (by rw [egirth_edgeLift_top_fin_four]; decide)
    (two_vertex_starConvex hadj 2)
  rw [hinter, Set.ncard_singleton] at hcnt
  simpa using hcnt

/-- In `K₄` (which has odd girth `3 = 2 * 1 + 1`), the sharp radius-`1` branch-avoiding sphere
around `0` avoiding `{0, 1}` has exact cardinality `(3 - 1) * 2 ^ 0 = 2`. -/
theorem ncard_avoidBranchSphere_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).avoidBranchSphere 0 1 {0, 1}).ncard = 2 := by
  have hinter : (⊤ : SimpleGraph (Fin 4)).neighborSet 0 ∩ {0, 1} = {1} := by
    ext x; fin_cases x <;> decide
  have hcnt := ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth
    (G := (⊤ : SimpleGraph (Fin 4))) (c := 0) (d := 3) (ℓ := 1) (S := {0, 1})
    (fun v ↦ degree_top_fin_four v) (by decide)
    (by rw [egirth_top_fin_four]; decide)
    (two_vertex_starConvex (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1) 1)
  rw [hinter, Set.ncard_singleton] at hcnt
  simpa using hcnt

/-- In `K_{3,3}` (`egirth = 4 = 2 * 1 + 2`), the radius-`1` branch-avoiding sphere around
`Sum.inl 0` avoiding `{Sum.inl 0, Sum.inr 0}` has cardinality `(3 - 1) * 2 ^ 0 = 2`. -/
theorem ncard_avoidBranchSphere_completeBipartiteGraph_fin_three_three :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).avoidBranchSphere
      (.inl 0) 1 {.inl 0, .inr 0}).ncard = 2 := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hadj : G.Adj (.inl 0) (.inr 0) := by simp [G]
  have hinter : G.neighborSet (.inl 0) ∩ {.inl 0, .inr 0} = {.inr 0} := by
    ext x; rcases x with i | j <;> simp [G]
  have hcnt := ncard_avoidBranchSphere_eq (G := G) (c := .inl 0) (d := 3) (ℓ := 1)
    (S := {.inl 0, .inr 0}) (fun v ↦ degree_completeBipartiteGraph_fin_three_three v) (by decide)
    (by rw [egirth_completeBipartiteGraph_fin_three_three]; decide)
    (two_vertex_starConvex hadj 1)
  rw [hinter, Set.ncard_singleton] at hcnt
  simpa using hcnt

/-- Local finiteness of `(completeBipartiteGraph (Fin 3) (Fin 3)).edgeLift`. -/
noncomputable local instance instLocallyFiniteEdgeLiftCompleteBipartiteFinThreeThree :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeLift.LocallyFinite :=
  fun p ↦
    let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := Classical.decRel _
    instFintypeNeighborSetEdgeLift _ p

/-- `L[K_{3,3}]` is `3`-regular and has extended girth `8`. -/
theorem egirth_edgeLift_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeLift.IsRegularOfDegree 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).edgeLift.egirth = 8 := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := Classical.decRel _
  refine ⟨IsRegularOfDegree.edgeLift (fun v ↦ degree_completeBipartiteGraph_fin_three_three v), ?_⟩
  rw [edgeLift_egirth, egirth_completeBipartiteGraph_fin_three_three]
  decide

/-- Positive acyclic witness on `pathGraph 4`: `3 ∈ (pathGraph 4).avoidBranchSphere 1 2 {0, 1}`,
while `0 ∉ (pathGraph 4).avoidBranchSphere 1 2 {0, 1}` because the unique path hits `0`. -/
theorem mem_avoidBranchSphere_pathGraph_four :
    (3 : Fin 4) ∈ (pathGraph 4).avoidBranchSphere 1 2 {0, 1} ∧
      (0 : Fin 4) ∉ (pathGraph 4).avoidBranchSphere 1 2 {0, 1} := by
  have hacyc : (pathGraph 4).IsAcyclic := isAcyclic_pathGraph 4
  constructor
  · rw [mem_avoidBranchSphere_iff_of_isAcyclic hacyc]
    have h12 : (pathGraph 4).Adj 1 2 := by decide
    have h23 : (pathGraph 4).Adj 2 3 := by decide
    exact ⟨Walk.cons h12 (Walk.cons h23 .nil), by simp [Walk.isPath_def], rfl, by simp⟩
  · intro h0
    rw [mem_avoidBranchSphere_iff_of_isAcyclic hacyc] at h0
    obtain ⟨p, hp, hlen, _⟩ := h0
    have h01 : (pathGraph 4).Adj 1 0 := by decide
    have h2 := ((hacyc.subsingleton_path 1 0).elim ⟨p, hp⟩ ⟨h01.toWalk, h01.isPath_toWalk⟩)
    have hl := congrArg (Walk.length ∘ Subtype.val) h2
    simp only [Function.comp_apply, Adj.length_toWalk] at hl
    omega

/-- Sharpness witness for the star-convexity hypothesis in `ncard_avoidBranchSphere_eq`:
on `L[K₄]` (`egirth = 6`), avoiding a single vertex `b₀` at distance `2` from `c` leaves
`G.neighborSet c ∩ {b₀} = ∅` (so `(d - 0) * (d - 1) ^ 1 = 6`), while the actual sphere
`avoidBranchSphere G c 2 {b₀}` has cardinality strictly less than `6`. -/
theorem exists_nontrivial_avoidBranchSphere_not_convex_witness :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite) (c : V) (S : Set V),
      G.IsRegularOfDegree 3 ∧ (2 * 2 + 2 : ℕ∞) ≤ G.egirth ∧
        (G.avoidBranchSphere c 2 S).ncard < (3 - (G.neighborSet c ∩ S).ncard) * (3 - 1) ^ 1 := by
  -- Step 1: Build path `c - n₁ - b₀` in `L[K₄]` placing `b₀` in `avoidBranchSphere c 2 ∅`.
  let G := (⊤ : SimpleGraph (Fin 4)).edgeLift
  let c : Fin 4 × ((⊤ : SimpleGraph (Fin 4)).edgeSet → Bool) := (0, fun _ ↦ false)
  let n₁ := (⊤ : SimpleGraph (Fin 4)).edgeLiftNeighbor 0 (fun _ ↦ false) 1
  let b₀ := (⊤ : SimpleGraph (Fin 4)).edgeLiftNeighbor 1 n₁.2 2
  have h01 : G.Adj c n₁ := (edgeLift_adj_edgeLiftNeighbor _ _ _ _).mpr (by decide)
  have h12 : G.Adj n₁ b₀ := (edgeLift_adj_edgeLiftNeighbor _ _ _ _).mpr (by decide)
  let p : G.Walk c b₀ := Walk.cons h01 (Walk.cons h12 .nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    have hc_ne_b0 : c ≠ b₀ := fun h ↦ by have := congrArg Prod.fst h; simp [c, b₀] at this
    simp [p, hc_ne_b0, h01.ne, h12.ne]
  have hed_b0 : G.edist c b₀ = 2 := by
    refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp ?_
    rw [egirth_edgeLift_top_fin_four]
    simp only [p, Walk.length_cons, Walk.length_nil]
    decide
  have hb0_in_empty : b₀ ∈ G.avoidBranchSphere c 2 ∅ :=
    ⟨hed_b0, p, hp, rfl, fun _ _ hv ↦ hv.elim⟩
  -- Step 2: Avoiding `{b₀}` drops `b₀` from the sphere, forcing cardinality `< 6`.
  have hnot_in_b0 : b₀ ∉ G.avoidBranchSphere c 2 {b₀} := by
    rintro ⟨_, q, _, _, hqS⟩
    have := congrArg Prod.fst (hqS b₀ q.end_mem_support rfl)
    simp [b₀, c] at this
  have hnc_lt : (G.avoidBranchSphere c 2 {b₀}).ncard < (G.avoidBranchSphere c 2 ∅).ncard :=
    Set.ncard_lt_ncard
      ⟨avoidBranchSphere_anti G c 2 (Set.empty_subset {b₀}),
        fun hsup ↦ hnot_in_b0 (hsup hb0_in_empty)⟩
      (Set.toFinite _)
  have hcnt_emp := ncard_avoidBranchSphere_eq (G := G) (c := c) (d := 3) (ℓ := 2) (S := ∅)
    isRegularOfDegree_edgeLift_top_fin_four (by decide)
    (by rw [egirth_edgeLift_top_fin_four]; decide)
    (fun _ ha ↦ ha.elim)
  -- Step 3: Verify `G.neighborSet c ∩ {b₀} = ∅` via the lift bit on `s(0, 1)`.
  have hinter_b0 : G.neighborSet c ∩ {b₀} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro hadj rfl
    let e₀₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
    have he1 : (e₀₁ : Sym2 (Fin 4)) = s(0, 1) := rfl
    have he12 : (e₀₁ : Sym2 (Fin 4)) ≠ s(1, 2) := by decide
    have he02 : (e₀₁ : Sym2 (Fin 4)) ≠ s(c.1, b₀.1) := by
      have hc1 : c.1 = 0 := rfl
      have hb1 : b₀.1 = 2 := edgeLiftNeighbor_fst _ _ _ _
      rw [hc1, hb1]
      decide
    have h_true : b₀.2 e₀₁ = true := by
      rw [edgeLiftNeighbor_snd_ne _ 1 n₁.2 2 he12,
        edgeLiftNeighbor_snd_eq _ 0 (fun _ ↦ false) 1 he1]
      rfl
    have h_false : b₀.2 e₀₁ = false := (((edgeLift_adj _ c b₀).mp hadj).2 e₀₁).2 he02
    exact Bool.false_ne_true (h_false.symm.trans h_true)
  rw [Set.inter_empty, Set.ncard_empty] at hcnt_emp
  refine ⟨_, inferInstance, G, inferInstance, c, {b₀},
    isRegularOfDegree_edgeLift_top_fin_four,
    by rw [egirth_edgeLift_top_fin_four]; decide, ?_⟩
  rw [hinter_b0, Set.ncard_empty]
  omega

end Witnesses

end SimpleGraph
