/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.Ends
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The Star-Comb Lemma, Dispersed Vertex Sets, and Countably Infinite Graph Ramsey

This module develops (under standard Lean axioms) infinite stars and infinite combs attached to a
vertex set in a simple graph, proves the Star-Comb Lemma for trees, connected graphs, and
connected induced subgraphs, introduces dispersed (comb-free) vertex sets, and establishes the
countably infinite two-color graph Ramsey dichotomy together with infinite independent sets in
rayless graphs.

## Main declarations

- `SimpleGraph.IsInfStar`, `SimpleGraph.IsInfStar.mono_set`, `SimpleGraph.IsInfStar.map`,
  `SimpleGraph.IsInfStar.mono_graph`, `SimpleGraph.IsInfStar.infinite`,
  `SimpleGraph.IsInfStar.exists_ne_center`, `SimpleGraph.IsInfStar.diff_singleton_center`:
  infinite stars centered at `c` with tips in `D`, functoriality, and positive-length
  edge-disjoint arm extraction.
- `SimpleGraph.IsInfComb`, `SimpleGraph.IsInfComb.of_injective`, `SimpleGraph.IsInfComb.mono_set`,
  `SimpleGraph.IsInfComb.map`, `SimpleGraph.IsInfComb.mono_graph`,
  `SimpleGraph.IsInfComb.infinite`, `SimpleGraph.IsInfComb.tail`: infinite combs along a spine ray
  `r` with teeth in `D`, subsequence normalization, functoriality, and ray-tail invariance.
- `SimpleGraph.IsTree.exists_isInfComb_or_isInfStar`,
  `SimpleGraph.Connected.exists_isInfComb_or_isInfStar`,
  `SimpleGraph.exists_isInfComb_or_isInfStar_of_connected_induce`: the Star-Comb Lemma for trees,
  connected graphs, and connected induced subgraphs.
- `SimpleGraph.IsDispersed`, `SimpleGraph.IsDispersed.anti`, `SimpleGraph.IsDispersed.of_finite`,
  `SimpleGraph.IsRayless.isDispersed`,
  `SimpleGraph.IsDispersed.exists_isInfStar_of_connected_induce`: dispersed vertex sets and forced
  infinite stars inside connected induced subgraphs.
- `SimpleGraph.exists_infinite_isClique_or_isIndepSet`,
  `SimpleGraph.IsRayless.exists_infinite_isIndepSet`: infinite clique-or-independent-set Ramsey
  dichotomy and infinite independent sets in rayless graphs.
- `SimpleGraph.exists_isInfComb_natRayGraph_univ`,
  `SimpleGraph.not_isDispersed_natRayGraph_univ`,
  `SimpleGraph.not_exists_isInfStar_natRayGraph_univ`,
  `SimpleGraph.isInfStar_optionStarGraph_none`,
  `SimpleGraph.isDispersed_optionStarGraph_univ`: concrete positive and negative witnesses on
  `SimpleGraph.natRayGraph` and `SimpleGraph.optionStarGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Infinite Stars -/

section InfStar

variable {V W : Type*}

/-- A graph `G` contains an *infinite star* centered at `c` with tips in `D` if there exist
infinitely many pairwise distinct vertices `t n ∈ D` and simple `G`-paths `P n` from `c` to `t n`
whose vertex supports meet pairwise only at `c`. -/
def IsInfStar (G : SimpleGraph V) (c : V) (D : Set V) : Prop :=
  ∃ (t : ℕ → V) (P : ∀ n, G.Walk c (t n)),
    Function.Injective t ∧ (∀ n, t n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
    ∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ (P i).support → x ∈ (P j).support → x = c

theorem isInfStar_def (G : SimpleGraph V) (c : V) (D : Set V) :
    G.IsInfStar c D = (∃ (t : ℕ → V) (P : ∀ n, G.Walk c (t n)),
      Function.Injective t ∧ (∀ n, t n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ (P i).support → x ∈ (P j).support → x = c) := by rfl

@[simp, grind =]
theorem isInfStar_iff {G : SimpleGraph V} {c : V} {D : Set V} :
    G.IsInfStar c D ↔ ∃ (t : ℕ → V) (P : ∀ n, G.Walk c (t n)),
      Function.Injective t ∧ (∀ n, t n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ (P i).support → x ∈ (P j).support → x = c := by rfl

/-- Subset monotonicity of `SimpleGraph.IsInfStar` in the target set `D`. -/
theorem IsInfStar.mono_set {G : SimpleGraph V} {c : V} {D D' : Set V}
    (h : G.IsInfStar c D) (hDD' : D ⊆ D') : G.IsInfStar c D' := by
  obtain ⟨t, P, ht, htD, hP, hdisj⟩ := h
  exact ⟨t, P, ht, fun n ↦ hDD' (htD n), hP, hdisj⟩

/-- Pushforward of an infinite star along an injective graph homomorphism. -/
theorem IsInfStar.map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) {c : V} {D : Set V} (h : G.IsInfStar c D) :
    H.IsInfStar (f c) (f '' D) := by
  obtain ⟨t, P, ht, htD, hP, hdisj⟩ := h
  refine ⟨fun n ↦ f (t n), fun n ↦ (P n).map f, hf.comp ht, fun n ↦ ⟨t n, htD n, rfl⟩,
    fun n ↦ ?_, fun i j hij x hxi hxj ↦ ?_⟩
  · rw [Walk.isPath_def, Walk.support_map]; exact (hP n).support_nodup.map hf
  · rw [Walk.support_map, List.mem_map] at hxi hxj
    obtain ⟨a, ha, rfl⟩ := hxi; obtain ⟨b, hb, hfab⟩ := hxj
    cases hf hfab; exact congrArg f (hdisj hij ha hb)

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsInfStar`. -/
theorem IsInfStar.mono_graph {G G' : SimpleGraph V} {c : V} {D : Set V}
    (hGG' : G ≤ G') (h : G.IsInfStar c D) : G'.IsInfStar c D :=
  (h.map (Hom.ofLE hGG') Function.injective_id).mono_set (by simp)

/-- Every vertex set `D` admitting an infinite star is infinite. -/
theorem IsInfStar.infinite {G : SimpleGraph V} {c : V} {D : Set V}
    (h : G.IsInfStar c D) : D.Infinite := by
  obtain ⟨t, _, ht, htD, _, _⟩ := h
  exact (Set.infinite_range_of_injective ht).mono (Set.range_subset_iff.mpr htD)

private lemma disjoint_edges_of_inter_support_eq {G : SimpleGraph V} {c u v : V}
    {p : G.Walk c u} {q : G.Walk c v}
    (hinter : ∀ ⦃x : V⦄, x ∈ p.support → x ∈ q.support → x = c) :
    Disjoint {e | e ∈ p.edges} {e | e ∈ q.edges} := by
  rw [Set.disjoint_left]; intro e hep heq
  have hadj : e ∈ G.edgeSet := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | _ x y =>
    have hx := hinter (p.fst_mem_support_of_mem_edges hep) (q.fst_mem_support_of_mem_edges heq)
    have hy := hinter (p.snd_mem_support_of_mem_edges hep) (q.snd_mem_support_of_mem_edges heq)
    exact G.ne_of_adj hadj (hx.trans hy.symm)

/-- Dropping at most one arm ending at the center `c`, every infinite star yields infinitely many
positive-length, pairwise edge-disjoint arm paths whose tips avoid `c`. -/
theorem IsInfStar.exists_ne_center {G : SimpleGraph V} {c : V} {D : Set V}
    (h : G.IsInfStar c D) :
    ∃ (t : ℕ → V) (P : ∀ n, G.Walk c (t n)),
      Function.Injective t ∧ (∀ n, t n ∈ D ∧ t n ≠ c) ∧ (∀ n, (P n).IsPath) ∧
      (∀ n, 1 ≤ (P n).length) ∧
      (∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ (P i).support → x ∈ (P j).support → x = c) ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint {e | e ∈ (P i).edges} {e | e ∈ (P j).edges} := by
  classical
  obtain ⟨t, P, ht, htD, hP, hdisj⟩ := h
  have hlen : ∀ n, t n ≠ c → 1 ≤ (P n).length := by
    intro n hne; rcases P n with _ | ⟨_, _⟩; · exact (hne rfl).elim
    simp
  by_cases hc : ∃ k, t k = c
  · obtain ⟨k, hk⟩ := hc
    let φ : ℕ → ℕ := fun n ↦ if n < k then n else n + 1
    have hφ : StrictMono φ := fun a b hab ↦ by dsimp only [φ]; split_ifs <;> omega
    have hφ_ne : ∀ n, φ n ≠ k := fun n ↦ by dsimp only [φ]; split_ifs <;> omega
    have hne : ∀ n, t (φ n) ≠ c := fun n heq ↦ hφ_ne n (ht (heq.trans hk.symm))
    exact ⟨fun n ↦ t (φ n), fun n ↦ P (φ n), ht.comp hφ.injective,
      fun n ↦ ⟨htD (φ n), hne n⟩, fun n ↦ hP (φ n), fun n ↦ hlen (φ n) (hne n),
      fun i j hij ↦ hdisj (hφ.injective.ne hij),
      fun i j hij ↦ disjoint_edges_of_inter_support_eq (hdisj (hφ.injective.ne hij))⟩
  · push Not at hc
    exact ⟨t, P, ht, fun n ↦ ⟨htD n, hc n⟩, hP, fun n ↦ hlen n (hc n), hdisj,
      fun i j hij ↦ disjoint_edges_of_inter_support_eq (hdisj hij)⟩

/-- Deleting the center `c` from the tip set `D` preserves `SimpleGraph.IsInfStar`. -/
theorem IsInfStar.diff_singleton_center {G : SimpleGraph V} {c : V} {D : Set V}
    (h : G.IsInfStar c D) : G.IsInfStar c (D \ {c}) := by
  obtain ⟨t, P, ht, htD, hP, _, hdisj, _⟩ := h.exists_ne_center
  exact ⟨t, P, ht, fun n ↦ ⟨(htD n).1, (htD n).2⟩, hP, hdisj⟩

end InfStar

/-! ### 2. Infinite Combs -/

section InfComb

variable {V W : Type*}

/-- A graph `G` contains an *infinite comb* along a spine ray `r : G.Ray` with teeth in `D` if
there exist infinitely many pairwise distinct vertices `d n ∈ D`, a strictly increasing sequence
of attachment indices `k : ℕ → ℕ`, and pairwise vertex-disjoint simple `G`-paths `P n` from
`r (k n)` to `d n` meeting `Set.range r.1` only at `r (k n)`. -/
def IsInfComb (G : SimpleGraph V) (r : G.Ray) (D : Set V) : Prop :=
  ∃ (d : ℕ → V) (k : ℕ → ℕ) (P : ∀ n, G.Walk (r.1 (k n)) (d n)),
    Function.Injective d ∧ StrictMono k ∧ (∀ n, d n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
    (∀ n, ∀ x ∈ (P n).support, x ∈ Set.range r.1 → x = r.1 (k n)) ∧
    ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint {x | x ∈ (P i).support} {x | x ∈ (P j).support}

theorem isInfComb_def (G : SimpleGraph V) (r : G.Ray) (D : Set V) :
    G.IsInfComb r D = (∃ (d : ℕ → V) (k : ℕ → ℕ) (P : ∀ n, G.Walk (r.1 (k n)) (d n)),
      Function.Injective d ∧ StrictMono k ∧ (∀ n, d n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
      (∀ n, ∀ x ∈ (P n).support, x ∈ Set.range r.1 → x = r.1 (k n)) ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint {x | x ∈ (P i).support} {x | x ∈ (P j).support}) := by rfl

@[simp, grind =]
theorem isInfComb_iff {G : SimpleGraph V} {r : G.Ray} {D : Set V} :
    G.IsInfComb r D ↔ ∃ (d : ℕ → V) (k : ℕ → ℕ) (P : ∀ n, G.Walk (r.1 (k n)) (d n)),
      Function.Injective d ∧ StrictMono k ∧ (∀ n, d n ∈ D) ∧ (∀ n, (P n).IsPath) ∧
      (∀ n, ∀ x ∈ (P n).support, x ∈ Set.range r.1 → x = r.1 (k n)) ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint {x | x ∈ (P i).support} {x | x ∈ (P j).support} := by rfl

/-- Constructor for `SimpleGraph.IsInfComb` normalizing an injective attachment sequence `k` to a
strictly monotone subsequence. -/
theorem IsInfComb.of_injective {G : SimpleGraph V} {r : G.Ray} {D : Set V}
    {d : ℕ → V} {k : ℕ → ℕ} (P : ∀ n, G.Walk (r.1 (k n)) (d n))
    (hd : Function.Injective d) (hk : Function.Injective k)
    (hdD : ∀ n, d n ∈ D) (hP : ∀ n, (P n).IsPath)
    (hspine : ∀ n, ∀ x ∈ (P n).support, x ∈ Set.range r.1 → x = r.1 (k n))
    (hdisj : ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint {x | x ∈ (P i).support} {x | x ∈ (P j).support}) :
    G.IsInfComb r D := by
  have hunb : ∀ M N : ℕ, ∃ n, N < n ∧ M < k n := fun M N ↦ by
    have hfin : (k ⁻¹' Set.Iic M ∪ Set.Iic N).Finite :=
      ((Set.finite_Iic M).preimage hk.injOn).union (Set.finite_Iic N)
    obtain ⟨n, hn⟩ := hfin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, Set.mem_Iic, not_or,
      not_le] at hn
    exact ⟨n, hn.2, hn.1⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hunb (k prev) prev).choose
  have hφ_lt : ∀ m, φ m < φ (m + 1) ∧ k (φ m) < k (φ (m + 1)) :=
    fun m ↦ (hunb (k (φ m)) (φ m)).choose_spec
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ (hφ_lt m).1
  have hkφ : StrictMono (fun m ↦ k (φ m)) := strictMono_nat_of_lt_succ fun m ↦ (hφ_lt m).2
  exact ⟨fun m ↦ d (φ m), fun m ↦ k (φ m), fun m ↦ P (φ m), hd.comp hφ.injective, hkφ,
    fun m ↦ hdD (φ m), fun m ↦ hP (φ m), fun m ↦ hspine (φ m),
    fun i j hij ↦ hdisj (hφ.injective.ne hij)⟩

/-- Subset monotonicity of `SimpleGraph.IsInfComb` in the target set `D`. -/
theorem IsInfComb.mono_set {G : SimpleGraph V} {r : G.Ray} {D D' : Set V}
    (h : G.IsInfComb r D) (hDD' : D ⊆ D') : G.IsInfComb r D' := by
  obtain ⟨d, k, P, hd, hk, hdD, hP, hspine, hdisj⟩ := h
  exact ⟨d, k, P, hd, hk, fun n ↦ hDD' (hdD n), hP, hspine, hdisj⟩

/-- Pushforward of an infinite comb along an injective graph homomorphism. -/
theorem IsInfComb.map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) {r : G.Ray} {D : Set V} (h : G.IsInfComb r D) :
    H.IsInfComb (PaperLib.SimpleGraph.Ray.map f hf r) (f '' D) := by
  obtain ⟨d, k, P, hd, hk, hdD, hP, hspine, hdisj⟩ := h
  refine ⟨fun n ↦ f (d n), k,
    fun n ↦ ((P n).map f).copy (PaperLib.SimpleGraph.Ray.map_apply f hf r (k n)).symm rfl,
    hf.comp hd, hk, fun n ↦ ⟨d n, hdD n, rfl⟩, fun n ↦ ?_, fun n y hy hyr ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
    exact (hP n).support_nodup.map hf
  · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy; obtain ⟨m, hm⟩ := hyr
    rw [PaperLib.SimpleGraph.Ray.map_apply] at hm
    rw [hspine n x hx ⟨m, hf hm⟩, PaperLib.SimpleGraph.Ray.map_apply]
  · rw [Set.disjoint_left]; intro y hyi hyj
    simp only [Set.mem_ofPred_eq, Walk.support_copy, Walk.support_map, List.mem_map] at hyi hyj
    obtain ⟨x₁, hx₁, rfl⟩ := hyi; obtain ⟨x₂, hx₂, hfx⟩ := hyj
    cases hf hfx; exact Set.disjoint_left.mp (hdisj hij) hx₁ hx₂

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsInfComb`. -/
theorem IsInfComb.mono_graph {G G' : SimpleGraph V} {r : G.Ray} {D : Set V}
    (hGG' : G ≤ G') (h : G.IsInfComb r D) :
    G'.IsInfComb (PaperLib.SimpleGraph.Ray.ofLe hGG' r) D :=
  (h.map (Hom.ofLE hGG') Function.injective_id).mono_set (by simp)

/-- Every vertex set `D` admitting an infinite comb is infinite. -/
theorem IsInfComb.infinite {G : SimpleGraph V} {r : G.Ray} {D : Set V}
    (h : G.IsInfComb r D) : D.Infinite := by
  obtain ⟨d, _, _, hd, _, hdD, _, _, _⟩ := h
  exact (Set.infinite_range_of_injective hd).mono (Set.range_subset_iff.mpr hdD)

/-- Passing to any tail `PaperLib.SimpleGraph.Ray.drop r m` of the spine ray preserves
`SimpleGraph.IsInfComb`. -/
theorem IsInfComb.tail {G : SimpleGraph V} {r : G.Ray} {D : Set V}
    (h : G.IsInfComb r D) (m : ℕ) : G.IsInfComb (PaperLib.SimpleGraph.Ray.drop r m) D := by
  obtain ⟨d, k, P, hd, hk, hdD, hP, hspine, hdisj⟩ := h
  have hge : ∀ n, m ≤ k (n + m) := fun n ↦ le_trans (Nat.le_add_left m n) (hk.id_le (n + m))
  have heq : ∀ n, (PaperLib.SimpleGraph.Ray.drop r m).1 (k (n + m) - m) = r.1 (k (n + m)) :=
    fun n ↦ by rw [PaperLib.SimpleGraph.Ray.drop_apply, Nat.sub_add_cancel (hge n)]
  refine ⟨fun n ↦ d (n + m), fun n ↦ k (n + m) - m, fun n ↦ (P (n + m)).copy (heq n).symm rfl,
    hd.comp (add_left_injective m), fun a b hab ↦ ?_, fun n ↦ hdD (n + m),
    fun n ↦ ?_, fun n x hx hxr ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; have hlt : k (a + m) < k (b + m) := hk (by omega); have hma := hge a; omega
  · rw [Walk.isPath_def, Walk.support_copy]; exact (hP (n + m)).support_nodup
  · rw [Walk.support_copy] at hx; obtain ⟨t, rfl⟩ := hxr
    rw [hspine (n + m) _ hx ⟨t + m, by simp [PaperLib.SimpleGraph.Ray.drop_apply]⟩, heq n]
  · simp only [Walk.support_copy]; exact hdisj (fun h' ↦ hij (Nat.add_right_cancel h'))

end InfComb

/-! ### 3. The Star-Comb Lemma -/

section StarCombLemma

variable {V : Type*}

private noncomputable def tPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma tPath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (tPath hT u v).IsPath := (hT.existsUnique_path u v).choose_spec.1

private lemma tPath_eq {T : SimpleGraph V} (hT : T.IsTree) {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) : p = tPath hT u v := (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma tPath_self {T : SimpleGraph V} (hT : T.IsTree) (v : V) : tPath hT v v = .nil :=
  (tPath_eq hT Walk.IsPath.nil).symm

private lemma tPath_takeUntil {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree) {u x v : V}
    (hx : x ∈ (tPath hT u v).support) : (tPath hT u v).takeUntil x hx = tPath hT u x :=
  tPath_eq hT ((tPath_isPath hT u v).takeUntil hx)

private lemma tPath_dropUntil {T : SimpleGraph V} [DecidableEq V] (hT : T.IsTree) {u x v : V}
    (hx : x ∈ (tPath hT u v).support) : (tPath hT u v).dropUntil x hx = tPath hT x v :=
  tPath_eq hT ((tPath_isPath hT u v).dropUntil hx)

private lemma tPath_append_of_mem {T : SimpleGraph V} (hT : T.IsTree) {u x v : V}
    (hx : x ∈ (tPath hT u v).support) : (tPath hT u x).append (tPath hT x v) = tPath hT u v := by
  classical
  rw [← tPath_takeUntil hT hx, ← tPath_dropUntil hT hx, Walk.take_spec]

private lemma eq_mid_of_mem_tPath_append {T : SimpleGraph V} (hT : T.IsTree) {u x v z : V}
    (hx : x ∈ (tPath hT u v).support) (hzu : z ∈ (tPath hT u x).support)
    (hzv : z ∈ (tPath hT x v).support) : z = x := by
  have hnodup : ((tPath hT u x).append (tPath hT x v)).support.Nodup := by
    rw [tPath_append_of_mem hT hx]; exact (tPath_isPath hT u v).support_nodup
  rw [Walk.support_append, List.nodup_append] at hnodup
  rcases hq : tPath hT x v with _ | ⟨_, q⟩
  · rw [hq, Walk.support_nil, List.mem_singleton] at hzv; exact hzv
  · rw [hq, Walk.support_cons, List.mem_cons] at hzv
    rcases hzv with rfl | htail; · rfl
    rw [hq, Walk.support_cons, List.tail_cons] at hnodup
    exact (hnodup.2.2 z hzu z htail rfl).elim

private lemma tPath_not_nil {T : SimpleGraph V} (hT : T.IsTree) {x w : V} (hne : w ≠ x) :
    ¬ (tPath hT x w).Nil := Walk.not_nil_of_ne hne.symm

private lemma tPath_eq_center_of_snd_ne {T : SimpleGraph V} (hT : T.IsTree) {x w₁ w₂ z : V}
    (h₁ : (tPath hT x w₁).snd ≠ (tPath hT x w₂).snd)
    (hz₁ : z ∈ (tPath hT x w₁).support) (hz₂ : z ∈ (tPath hT x w₂).support) : z = x := by
  by_contra hzx
  have hnn : ¬ (tPath hT x z).Nil := tPath_not_nil hT hzx
  have hsnd : ∀ {w : V}, z ∈ (tPath hT x w).support → (tPath hT x w).snd = (tPath hT x z).snd := by
    intro w hz; rw [← tPath_append_of_mem hT hz]
    rcases hp : tPath hT x z with _ | ⟨_, _⟩
    · exact (hnn (by rw [hp]; exact Walk.Nil.nil)).elim
    · simp
  exact h₁ ((hsnd hz₁).trans (hsnd hz₂).symm)

private lemma tPath_snd_step {T : SimpleGraph V} (hT : T.IsTree) {r₀ x w : V}
    (hx : x ∈ (tPath hT r₀ w).support) (hne : w ≠ x) :
    T.Adj x (tPath hT x w).snd ∧ (tPath hT x w).snd ∈ (tPath hT r₀ w).support ∧
      tPath hT r₀ (tPath hT x w).snd =
        (tPath hT r₀ x).concat ((tPath hT x w).adj_snd (tPath_not_nil hT hne)) := by
  have hnn : ¬ (tPath hT x w).Nil := tPath_not_nil hT hne
  have hadj : T.Adj x (tPath hT x w).snd := (tPath hT x w).adj_snd hnn
  have hysupp_xw : (tPath hT x w).snd ∈ (tPath hT x w).support.tail := by
    rcases hp : tPath hT x w with _ | ⟨_, _⟩
    · exact (hnn (by rw [hp]; exact Walk.Nil.nil)).elim
    · simp [Walk.support_cons]
  have hysupp_rw : (tPath hT x w).snd ∈ (tPath hT r₀ w).support := by
    rw [← tPath_append_of_mem hT hx, Walk.support_append]
    exact List.mem_append_right _ hysupp_xw
  have hynot : (tPath hT x w).snd ∉ (tPath hT r₀ x).support := fun hyrx ↦ by
    have hnodup : ((tPath hT r₀ x).append (tPath hT x w)).support.Nodup := by
      rw [tPath_append_of_mem hT hx]; exact (tPath_isPath hT r₀ w).support_nodup
    rw [Walk.support_append, List.nodup_append] at hnodup
    exact hnodup.2.2 _ hyrx _ hysupp_xw rfl
  have hconcat_path : ((tPath hT r₀ x).concat hadj).IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨(tPath_isPath hT r₀ x).support_nodup, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb; exact hynot (hab ▸ ha)
  exact ⟨hadj, hysupp_rw, (tPath_eq hT hconcat_path).symm⟩

private lemma exists_next_branch_of_not_isInfStar {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} {r₀ x : V} (hno : ¬ T.IsInfStar x D) {u : ℕ → V} (hu : Function.Injective u)
    (huD : ∀ n, u n ∈ D) {A : Set ℕ} (hA : A.Infinite)
    (hxA : ∀ a ∈ A, x ∈ (tPath hT r₀ (u a)).support) :
    ∃ (y : V) (hadj : T.Adj x y) (B : Set ℕ),
      tPath hT r₀ y = (tPath hT r₀ x).concat hadj ∧ B.Infinite ∧ B ⊆ A ∧
      ∀ a ∈ B, u a ≠ x ∧ (tPath hT x (u a)).snd = y ∧ y ∈ (tPath hT r₀ (u a)).support := by
  let A' : Set ℕ := {a ∈ A | u a ≠ x}
  have hA' : A'.Infinite :=
    (show A \ {a : ℕ | u a = x} = A' from rfl) ▸
      hA.sdiff (Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ hu (h₁.trans h₂.symm))
  let f : A' → V := fun a ↦ (tPath hT x (u a.1)).snd
  have hfin : (Set.range f).Finite := by
    by_contra hinf; rw [Set.not_finite] at hinf
    let emb := hinf.natEmbedding
    let g : ℕ → A' := fun n ↦ (emb n).2.choose
    have hg : ∀ n, f (g n) = (emb n).1 := fun n ↦ (emb n).2.choose_spec
    have hg_inj : Function.Injective g := fun i j hij ↦
      emb.injective (Subtype.ext (by rw [← hg i, ← hg j, hij]))
    refine hno ⟨fun n ↦ u (g n).1, fun n ↦ tPath hT x (u (g n).1),
      hu.comp (Subtype.val_injective.comp hg_inj), fun n ↦ huD (g n).1,
      fun n ↦ tPath_isPath hT x _, fun i j hij z hzi hzj ↦ ?_⟩
    refine tPath_eq_center_of_snd_ne hT (fun hsnd ↦ hij ?_) hzi hzj
    exact emb.injective (Subtype.ext ((hg i).symm.trans (hsnd.trans (hg j))))
  have : Infinite A' := hA'.to_subtype
  have : Finite (Set.range f) := hfin.to_subtype
  obtain ⟨⟨y, a₀, rfl⟩, hfib⟩ :=
    Finite.exists_infinite_fiber (fun a : A' ↦ (⟨f a, ⟨a, rfl⟩⟩ : Set.range f))
  have hstep₀ := tPath_snd_step hT (hxA a₀.1 a₀.2.1) a₀.2.2
  let B : Set ℕ := {a ∈ A | u a ≠ x ∧ (tPath hT x (u a)).snd = f a₀}
  have hB_inf : B.Infinite := by
    refine ((Set.infinite_coe_iff.mp hfib).image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨⟨a, haA, hax⟩, hfa, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfa
    exact ⟨haA, hax, congrArg Subtype.val hfa⟩
  refine ⟨f a₀, hstep₀.1, B, hstep₀.2.2, hB_inf, fun a ha ↦ ha.1, fun a ha ↦ ?_⟩
  have hstep := tPath_snd_step hT (hxA a ha.1) ha.2.1
  exact ⟨ha.2.1, ha.2.2, ha.2.2 ▸ hstep.2.1⟩

private lemma exists_spine_of_not_isInfStar {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hstar : ∀ c : V, ¬ T.IsInfStar c D) {u : ℕ → V} (hu : Function.Injective u)
    (huD : ∀ n, u n ∈ D) :
    ∃ (r : T.Ray) (A : ℕ → Set ℕ),
      r.1 0 = u 0 ∧ Antitone A ∧ (∀ k, (A k).Infinite) ∧
      (∀ k, (tPath hT (u 0) (r.1 k)).length = k) ∧
      (∀ ⦃i j : ℕ⦄, i ≤ j → r.1 i ∈ (tPath hT (u 0) (r.1 j)).support) ∧
      (∀ k, ∀ a ∈ A k, r.1 k ∈ (tPath hT (u 0) (u a)).support) ∧
      ∀ k, ∀ a ∈ A (k + 1), u a ≠ r.1 k ∧ (tPath hT (r.1 k) (u a)).snd = r.1 (k + 1) := by
  let r₀ : V := u 0
  let State := {p : V × Set ℕ // p.2.Infinite ∧ ∀ a ∈ p.2, p.1 ∈ (tPath hT r₀ (u a)).support}
  let next (s : State) : State := by
    let h := exists_next_branch_of_not_isInfStar hT (hstar s.1.1) hu huD s.2.1 s.2.2
    exact ⟨(h.choose, h.choose_spec.choose_spec.choose),
      h.choose_spec.choose_spec.choose_spec.2.1,
      fun a ha ↦ (h.choose_spec.choose_spec.choose_spec.2.2.2 a ha).2.2⟩
  let state : ℕ → State := Nat.rec ⟨(r₀, Set.univ), Set.infinite_univ,
    fun a _ ↦ Walk.start_mem_support _⟩ (fun _ s ↦ next s)
  let x : ℕ → V := fun k ↦ (state k).1.1
  let A : ℕ → Set ℕ := fun k ↦ (state k).1.2
  have hstep : ∀ k, ∃ hadj : T.Adj (x k) (x (k + 1)),
      tPath hT r₀ (x (k + 1)) = (tPath hT r₀ (x k)).concat hadj ∧ A (k + 1) ⊆ A k ∧
      ∀ a ∈ A (k + 1), u a ≠ x k ∧ (tPath hT (x k) (u a)).snd = x (k + 1) := fun k ↦ by
    let h := exists_next_branch_of_not_isInfStar hT (hstar (state k).1.1)
      hu huD (state k).2.1 (state k).2.2
    exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.choose_spec.2.2.1, fun a ha ↦
        ⟨(h.choose_spec.choose_spec.choose_spec.2.2.2 a ha).1,
         (h.choose_spec.choose_spec.choose_spec.2.2.2 a ha).2.1⟩⟩
  have hadj : ∀ k, T.Adj (x k) (x (k + 1)) := fun k ↦ (hstep k).choose
  have hconcat : ∀ k, tPath hT r₀ (x (k + 1)) = (tPath hT r₀ (x k)).concat (hadj k) :=
    fun k ↦ (hstep k).choose_spec.1
  have hlen : ∀ k, (tPath hT r₀ (x k)).length = k := fun k ↦ by
    induction k with
    | zero => simp [x, state, tPath_self]
    | succ k ih => rw [hconcat k, Walk.length_concat, ih]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have := congrArg (fun v ↦ (tPath hT r₀ v).length) hij; simpa only [hlen] using this
  have hx_pref : ∀ ⦃i j : ℕ⦄, i ≤ j → x i ∈ (tPath hT r₀ (x j)).support := by
    intro i j hij; induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact Walk.end_mem_support _
    | succ j ih =>
      rcases Nat.of_le_succ hij with hle | rfl
      · rw [hconcat j, Walk.support_concat]; exact List.mem_append_left _ (ih hle)
      · exact Walk.end_mem_support _
  exact ⟨⟨x, hx_inj, hadj⟩, A, rfl, antitone_nat_of_succ_le fun k ↦ (hstep k).choose_spec.2.1,
    fun k ↦ (state k).2.1, hlen, hx_pref, fun k ↦ (state k).2.2,
    fun k ↦ (hstep k).choose_spec.2.2⟩

/-- **Star-Comb Lemma for trees**: for every infinite vertex subset `D` of a tree `T`, `T`
contains either an infinite comb with teeth in `D` or an infinite star with tips in `D`. -/
theorem IsTree.exists_isInfComb_or_isInfStar {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hD : D.Infinite) :
    (∃ r : T.Ray, T.IsInfComb r D) ∨ (∃ c : V, T.IsInfStar c D) := by
  classical
  by_cases hstar : ∃ c : V, T.IsInfStar c D
  · exact Or.inr hstar
  push Not at hstar; left
  let emb := hD.natEmbedding
  let u : ℕ → V := fun n ↦ (emb n).1
  have hu : Function.Injective u := Subtype.val_injective.comp emb.injective
  have huD : ∀ n, u n ∈ D := fun n ↦ (emb n).2
  obtain ⟨r, A, hr0, hA_anti, hA_inf, hlen, hx_pref, hA_supp, hA_snd⟩ :=
    exists_spine_of_not_isInfStar hT hstar hu huD
  let S : ℕ → Finset ℕ := fun a ↦
    (Finset.range ((tPath hT (u 0) (u a)).length + 1)).filter
      fun j ↦ r.1 j ∈ (tPath hT (u 0) (u a)).support
  have hS0 : ∀ a, 0 ∈ S a := fun a ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, hr0]
    exact ⟨Nat.zero_lt_succ _, Walk.start_mem_support _⟩
  let m : ℕ → ℕ := fun a ↦ (S a).max' ⟨0, hS0 a⟩
  have hm_supp : ∀ a, r.1 (m a) ∈ (tPath hT (u 0) (u a)).support :=
    fun a ↦ (Finset.mem_filter.mp ((S a).max'_mem ⟨0, hS0 a⟩)).2
  have hm_ge : ∀ {j a : ℕ}, r.1 j ∈ (tPath hT (u 0) (u a)).support → j ≤ m a := by
    intro j a hj; apply (S a).le_max' j
    simp only [S, Finset.mem_filter, Finset.mem_range]; refine ⟨?_, hj⟩
    have hle := Walk.length_takeUntil_le_length (tPath hT (u 0) (u a)) hj
    rw [tPath_takeUntil hT hj, hlen j] at hle; omega
  let Q : ∀ a, T.Walk (r.1 (m a)) (u a) := fun a ↦ tPath hT (r.1 (m a)) (u a)
  have hQ_spine : ∀ a z, z ∈ (Q a).support → z ∈ Set.range r.1 → z = r.1 (m a) := by
    rintro a _ hz ⟨j, rfl⟩
    have hj_ua : r.1 j ∈ (tPath hT (u 0) (u a)).support := by
      rw [← tPath_append_of_mem hT (hm_supp a)]
      exact Walk.support_subset_support_append_right _ _ hz
    exact eq_mid_of_mem_tPath_append hT (hm_supp a) (hx_pref (hm_ge hj_ua)) hz
  have hQ_disj : ∀ {a₁ a₂ : ℕ}, a₂ ∈ A (m a₁ + 1) →
      Disjoint {z | z ∈ (Q a₁).support} {z | z ∈ (Q a₂).support} := by
    intro a₁ a₂ ha₂
    have hm_lt : m a₁ < m a₂ := Nat.lt_of_succ_le (hm_ge (hA_supp (m a₁ + 1) a₂ ha₂))
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    simp only [Set.mem_ofPred_eq] at hz₁ hz₂
    have hzx : z ≠ r.1 (m a₁) := fun h ↦
      hm_lt.ne (r.injective (hQ_spine a₂ _ (h ▸ hz₂) ⟨m a₁, rfl⟩))
    have hua₁_ne : u a₁ ≠ r.1 (m a₁) := fun heq ↦ by
      have hnil : Q a₁ = Walk.nil.copy rfl heq.symm := by
        refine (tPath_eq hT ?_).symm; rw [Walk.isPath_def, Walk.support_copy]
        exact Walk.IsPath.nil.support_nodup
      rw [hnil, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz₁; exact hzx hz₁
    have hsnd₁_ne : (Q a₁).snd ≠ r.1 (m a₁ + 1) := fun hsnd ↦ by
      have hstep₁ := tPath_snd_step hT (hm_supp a₁) hua₁_ne
      change (Q a₁).snd = r.1 (m a₁ + 1) at hsnd
      exact Nat.not_succ_le_self (m a₁) (hm_ge (hsnd ▸ hstep₁.2.1))
    have hz₂_full : z ∈ (tPath hT (r.1 (m a₁)) (u a₂)).support := by
      have happ : (tPath hT (u 0) (r.1 (m a₁))).append
          ((tPath hT (r.1 (m a₁)) (r.1 (m a₂))).append (Q a₂)) = tPath hT (u 0) (u a₂) := by
        rw [Walk.append_assoc, tPath_append_of_mem hT (hx_pref hm_lt.le),
          tPath_append_of_mem hT (hm_supp a₂)]
      rw [← tPath_eq hT ((happ ▸ tPath_isPath hT _ _).of_append_right)]
      exact Walk.support_subset_support_append_right _ _ hz₂
    exact hzx (tPath_eq_center_of_snd_ne hT
      ((hA_snd (m a₁) a₂ ha₂).2.symm ▸ hsnd₁_ne) hz₁ hz₂_full)
  let idx : ℕ → ℕ := Nat.rec (hA_inf 0).nonempty.some
    fun _ prev ↦ (hA_inf (m prev + 1)).nonempty.some
  have hidx_step : ∀ n, idx (n + 1) ∈ A (m (idx n) + 1) :=
    fun n ↦ (hA_inf (m (idx n) + 1)).nonempty.some_mem
  have hk_strict : StrictMono (fun n ↦ m (idx n)) := strictMono_nat_of_lt_succ
    fun n ↦ Nat.lt_of_succ_le (hm_ge (hA_supp _ _ (hidx_step n)))
  have hidx_lt : ∀ {i j : ℕ}, i < j → idx j ∈ A (m (idx i) + 1) := fun hij ↦ by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    exact hA_anti (Nat.add_le_add_right (hk_strict.monotone (Nat.lt_succ_iff.mp hij)) 1)
      (hidx_step j')
  refine ⟨r, ⟨fun n ↦ u (idx n), fun n ↦ m (idx n), fun n ↦ Q (idx n),
    hu.comp fun _ _ h ↦ hk_strict.injective (congrArg m h), hk_strict, fun n ↦ huD (idx n),
    fun _ ↦ tPath_isPath hT _ _, fun n z hz hzr ↦ hQ_spine (idx n) z hz hzr, fun i j hij ↦ ?_⟩⟩
  rcases hij.lt_or_gt with hlt | hgt
  · exact hQ_disj (hidx_lt hlt)
  · exact (hQ_disj (hidx_lt hgt)).symm

/-- **Star-Comb Lemma**: for every infinite vertex subset `D` of a connected graph `G`, `G`
contains either an infinite comb with teeth in `D` or an infinite star with tips in `D`. -/
theorem Connected.exists_isInfComb_or_isInfStar {G : SimpleGraph V} (hG : G.Connected)
    {D : Set V} (hD : D.Infinite) :
    (∃ r : G.Ray, G.IsInfComb r D) ∨ (∃ c : V, G.IsInfStar c D) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  rcases hT.exists_isInfComb_or_isInfStar hD with ⟨r, hr⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨PaperLib.SimpleGraph.Ray.ofLe hTG r, hr.mono_graph hTG⟩
  · exact Or.inr ⟨c, hc.mono_graph hTG⟩

end StarCombLemma

/-! ### 4. Induced Subgraph Star-Comb and Dispersed Vertex Sets -/

section Dispersed

variable {V : Type*}

/-- **Induced-subgraph Star-Comb Lemma**: if `C` induces a connected subgraph of `G` and
contains an infinite subset `D ⊆ C`, then `G` contains either an infinite comb with spine in `C`
and teeth in `D`, or an infinite star centered at a vertex `c ∈ C` with tips in `D`. -/
theorem exists_isInfComb_or_isInfStar_of_connected_induce {G : SimpleGraph V} {C D : Set V}
    (hC : (G.induce C).Connected) (hDC : D ⊆ C) (hD : D.Infinite) :
    (∃ r : G.Ray, Set.range r.1 ⊆ C ∧ G.IsInfComb r D) ∨ (∃ c ∈ C, G.IsInfStar c D) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' D : Set C) = D :=
    Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hDC)
  have hD' : (Subtype.val ⁻¹' D : Set C).Infinite :=
    fun hfin ↦ hD (himg ▸ hfin.image Subtype.val)
  rcases hC.exists_isInfComb_or_isInfStar hD' with ⟨r, hr⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨PaperLib.SimpleGraph.Ray.map (Embedding.induce C).toHom Subtype.val_injective r,
      ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact (r.1 n).2
    · exact (hr.map (Embedding.induce C).toHom Subtype.val_injective).mono_set
        (by rintro _ ⟨_, hx, rfl⟩; exact hx)
  · exact Or.inr ⟨c.1, c.2, (hc.map (Embedding.induce C).toHom Subtype.val_injective).mono_set
      (by rintro _ ⟨_, hx, rfl⟩; exact hx)⟩

/-- A vertex set `U ⊆ V` is *dispersed* (or *comb-free*) in `G` if `G` contains no infinite comb
with teeth in `U`. -/
def IsDispersed (G : SimpleGraph V) (U : Set V) : Prop := ¬ ∃ r : G.Ray, G.IsInfComb r U

theorem isDispersed_def (G : SimpleGraph V) (U : Set V) :
    G.IsDispersed U = ¬ ∃ r : G.Ray, G.IsInfComb r U := by rfl

@[simp, grind =]
theorem isDispersed_iff {G : SimpleGraph V} {U : Set V} :
    G.IsDispersed U ↔ ¬ ∃ r : G.Ray, G.IsInfComb r U := by rfl

/-- Subset antitonicity of `SimpleGraph.IsDispersed`. -/
theorem IsDispersed.anti {G : SimpleGraph V} {U U' : Set V}
    (hUU' : U ⊆ U') (h : G.IsDispersed U') : G.IsDispersed U :=
  fun ⟨r, hr⟩ ↦ h ⟨r, hr.mono_set hUU'⟩

/-- Every finite vertex subset is dispersed in `G`. -/
theorem IsDispersed.of_finite {G : SimpleGraph V} {U : Set V}
    (hU : U.Finite) : G.IsDispersed U := fun ⟨_, hr⟩ ↦ hU.not_infinite hr.infinite

/-- Every vertex subset of a rayless graph is dispersed. -/
theorem IsRayless.isDispersed {G : SimpleGraph V} (hG : G.IsRayless) (U : Set V) :
    G.IsDispersed U := fun ⟨r, _⟩ ↦ (isRayless_iff G).mp hG ⟨r.1, r.2⟩

/-- If `U` is dispersed in `G` and a connected induced subgraph `G[C]` meets `U` in an infinite
set, then `G` contains an infinite star centered in `C` with tips in `C ∩ U`. -/
theorem IsDispersed.exists_isInfStar_of_connected_induce {G : SimpleGraph V} {C U : Set V}
    (hU : G.IsDispersed U) (hC : (G.induce C).Connected) (hInf : (C ∩ U).Infinite) :
    ∃ c ∈ C, G.IsInfStar c (C ∩ U) := by
  rcases exists_isInfComb_or_isInfStar_of_connected_induce hC Set.inter_subset_left hInf with
    ⟨r, _, hr⟩ | hstar
  · exact ((hU.anti Set.inter_subset_right) ⟨r, hr⟩).elim
  · exact hstar

end Dispersed

/-! ### 5. Countably Infinite Two-Color Graph Ramsey and Rayless Anti-Cliques -/

section Ramsey

variable {V : Type*}

/-- **Countably infinite two-color graph Ramsey theorem**: every infinite vertex subset `S` of a
simple graph `G` contains either an infinite clique or an infinite independent set. -/
theorem exists_infinite_isClique_or_isIndepSet (G : SimpleGraph V) {S : Set V}
    (hS : S.Infinite) :
    (∃ C ⊆ S, C.Infinite ∧ G.IsClique C) ∨ (∃ I ⊆ S, I.Infinite ∧ G.IsIndepSet I) := by
  classical
  let emb := hS.natEmbedding
  let e : ℕ → V := fun n ↦ (emb n).1
  have he_inj : Function.Injective e := Subtype.val_injective.comp emb.injective
  have he_mem : ∀ n, e n ∈ S := fun n ↦ (emb n).2
  let Pool := {A : Set ℕ // A.Infinite}
  let headNat (A : Pool) : ℕ := Nat.find A.2.nonempty
  have hhead_mem : ∀ A : Pool, headNat A ∈ A.1 := fun A ↦ Nat.find_spec A.2.nonempty
  have hhead_lt : ∀ (A : Pool) {y : ℕ}, y ∈ A.1 \ {headNat A} → headNat A < y :=
    fun A _ hy ↦ lt_of_le_of_ne (Nat.find_min' A.2.nonempty hy.1) (Ne.symm hy.2)
  have hsplit : ∀ A : Pool,
      {y ∈ A.1 \ {headNat A} | G.Adj (e (headNat A)) (e y)}.Infinite ∨
        {y ∈ A.1 \ {headNat A} | ¬ G.Adj (e (headNat A)) (e y)}.Infinite := fun A ↦ by
    have hdiff : (A.1 \ {headNat A}).Infinite := A.2.sdiff (Set.finite_singleton _)
    have hunion : {y ∈ A.1 \ {headNat A} | G.Adj (e (headNat A)) (e y)} ∪
        {y ∈ A.1 \ {headNat A} | ¬ G.Adj (e (headNat A)) (e y)} = A.1 \ {headNat A} := by
      ext y; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [← hunion] at hdiff; exact Set.infinite_union.mp hdiff
  let step (A : Pool) : Pool × Bool :=
    if h : {y ∈ A.1 \ {headNat A} | G.Adj (e (headNat A)) (e y)}.Infinite then (⟨_, h⟩, true)
    else (⟨_, (hsplit A).resolve_left h⟩, false)
  let pool : ℕ → Pool := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ A ↦ (step A).1
  let x : ℕ → ℕ := fun n ↦ headNat (pool n)
  let col : ℕ → Bool := fun n ↦ (step (pool n)).2
  have hpool_sub : ∀ n, (pool (n + 1)).1 ⊆ (pool n).1 \ {x n} := fun n ↦ by
    change ((step (pool n)).1).1 ⊆ _; dsimp only [step]; split_ifs <;> exact fun _ hy ↦ hy.1
  have hpool_anti : Antitone (fun n ↦ (pool n).1) :=
    antitone_nat_of_succ_le fun n _ hy ↦ (hpool_sub n hy).1
  have hx_mem_succ : ∀ {i j : ℕ}, i < j → x j ∈ (pool (i + 1)).1 :=
    fun hij ↦ hpool_anti (Nat.succ_le_of_lt hij) (hhead_mem _)
  have hx_strict : StrictMono x := fun _ _ hij ↦ hhead_lt _ (hpool_sub _ (hx_mem_succ hij))
  have hx_adj : ∀ {i j : ℕ}, i < j → (G.Adj (e (x i)) (e (x j)) ↔ col i = true) := by
    intro i j hij; have hmem : x j ∈ ((step (pool i)).1).1 := hx_mem_succ hij
    dsimp only [col, step, x] at hmem ⊢
    split_ifs at hmem ⊢ with h
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hmem.2⟩
    · simp only [iff_false]; exact hmem.2
  have hcol_inf : {i : ℕ | col i = true}.Infinite ∨ {i : ℕ | col i = false}.Infinite := by
    have huniv : ({i : ℕ | col i = true} ∪ {i : ℕ | col i = false}) = Set.univ := by
      ext i; cases col i <;> simp
    exact Set.infinite_union.mp (huniv.symm ▸ Set.infinite_univ)
  have hfx_inj : Function.Injective (fun i ↦ e (x i)) := he_inj.comp hx_strict.injective
  rcases hcol_inf with htrue | hfalse
  · refine Or.inl ⟨(fun i ↦ e (x i)) '' {i | col i = true}, ?_, htrue.image hfx_inj.injOn, ?_⟩
    · rintro _ ⟨i, _, rfl⟩; exact he_mem (x i)
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ e (x k)) h)
      rcases hij.lt_or_gt with hlt | hgt
      · exact (hx_adj hlt).mpr hi
      · exact ((hx_adj hgt).mpr hj).symm
  · refine Or.inr ⟨(fun i ↦ e (x i)) '' {i | col i = false}, ?_, hfalse.image hfx_inj.injOn, ?_⟩
    · rintro _ ⟨i, _, rfl⟩; exact he_mem (x i)
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ e (x k)) h)
      change col i = false at hi; change col j = false at hj
      rcases hij.lt_or_gt with hlt | hgt <;> intro hadj
      · have := (hx_adj hlt).mp hadj; rw [hi] at this; cases this
      · have := (hx_adj hgt).mp hadj.symm; rw [hj] at this; cases this

/-- Every infinite vertex subset of a rayless graph contains an infinite independent set. -/
theorem IsRayless.exists_infinite_isIndepSet {G : SimpleGraph V} (hG : G.IsRayless)
    {S : Set V} (hS : S.Infinite) : ∃ I ⊆ S, I.Infinite ∧ G.IsIndepSet I := by
  rcases G.exists_infinite_isClique_or_isIndepSet hS with ⟨C, _, hC_inf, hC_clique⟩ | hindep
  · exfalso
    let emb := hC_inf.natEmbedding
    refine (isRayless_iff G).mp hG ⟨fun n ↦ (emb n).1, Subtype.val_injective.comp emb.injective,
      fun n ↦ hC_clique (emb n).2 (emb (n + 1)).2 fun heq ↦ ?_⟩
    exact Nat.ne_of_lt (Nat.lt_succ_self n) (emb.injective (Subtype.ext heq))
  · exact hindep

end Ramsey

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive comb witness: `SimpleGraph.natRayGraph` contains an infinite comb on `Set.univ`. -/
theorem exists_isInfComb_natRayGraph_univ :
    ∃ r : natRayGraph.Ray, natRayGraph.IsInfComb r Set.univ := by
  let r : natRayGraph.Ray := ⟨id, Function.injective_id, fun _ ↦ Or.inl rfl⟩
  refine ⟨r, id, id, fun _ ↦ .nil, Function.injective_id, strictMono_id,
    fun _ ↦ Set.mem_univ _, fun _ ↦ Walk.IsPath.nil, fun _ _ hx _ ↦ by simpa using hx,
    fun _ _ hij ↦ ?_⟩
  rw [Set.disjoint_left]; intro x hxi hxj
  simp only [Set.mem_ofPred_eq, Walk.support_nil, List.mem_singleton] at hxi hxj
  exact hij (hxi.symm.trans hxj)

/-- Negative dispersed witness: `Set.univ` is not dispersed in `SimpleGraph.natRayGraph`. -/
theorem not_isDispersed_natRayGraph_univ : ¬ natRayGraph.IsDispersed Set.univ :=
  fun h ↦ h exists_isInfComb_natRayGraph_univ

/-- Negative star witness: `SimpleGraph.natRayGraph` admits no infinite star on `Set.univ`. -/
theorem not_exists_isInfStar_natRayGraph_univ :
    ¬ ∃ c : ℕ, natRayGraph.IsInfStar c Set.univ := by
  rintro ⟨c, hc⟩
  obtain ⟨t, P, _, ht, _, _, hdisj, _⟩ := hc.exists_ne_center
  have hnn : ∀ i, ¬ (P i).Nil := fun i ↦ Walk.not_nil_of_ne (ht i).2.symm
  have hadj : ∀ i, natRayGraph.Adj c (P i).snd := fun i ↦ (P i).adj_snd (hnn i)
  have hsnd_mem : ∀ i, (P i).snd ∈ (P i).support := fun i ↦ by
    rcases hp : P i with _ | ⟨_, _⟩
    · exact (hnn i (by rw [hp]; exact Walk.Nil.nil)).elim
    · simp [Walk.support_cons]
  have hsnd_ne : ∀ {i j : ℕ}, i ≠ j → (P i).snd ≠ (P j).snd := fun hij heq ↦
    natRayGraph.ne_of_adj (hadj _) (hdisj hij (hsnd_mem _) (heq ▸ hsnd_mem _)).symm
  have h01 := hsnd_ne (by decide : (0 : ℕ) ≠ 1)
  have h02 := hsnd_ne (by decide : (0 : ℕ) ≠ 2)
  have h12 := hsnd_ne (by decide : (1 : ℕ) ≠ 2)
  have ha0 := (natRayGraph_adj c (P 0).snd).mp (hadj 0)
  have ha1 := (natRayGraph_adj c (P 1).snd).mp (hadj 1)
  have ha2 := (natRayGraph_adj c (P 2).snd).mp (hadj 2)
  omega

/-- Positive star witness: `SimpleGraph.optionStarGraph` has an infinite star centered at `none`
with tips `{x | x ≠ none}`. -/
theorem isInfStar_optionStarGraph_none :
    optionStarGraph.IsInfStar none {x : Option ℕ | x ≠ none} := by
  have hadj : ∀ n : ℕ, optionStarGraph.Adj none (some n) := fun _ ↦ ⟨by simp, Or.inl rfl⟩
  refine ⟨some, fun n ↦ .cons (hadj n) .nil, Option.some_injective ℕ, fun _ ↦ by simp,
    fun _ ↦ by simp [Walk.isPath_def], fun i j hij x hxi hxj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hxi hxj
  rcases hxi with rfl | rfl; · rfl
  rcases hxj with h | h; · exact h
  exact (hij (Option.some_injective ℕ h)).elim

/-- Positive dispersed witness: `Set.univ` is dispersed in `SimpleGraph.optionStarGraph`. -/
theorem isDispersed_optionStarGraph_univ : optionStarGraph.IsDispersed Set.univ :=
  isRayless_optionStarGraph.isDispersed Set.univ

end Witnesses

end SimpleGraph
