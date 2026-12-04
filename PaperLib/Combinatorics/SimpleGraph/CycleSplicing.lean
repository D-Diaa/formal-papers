module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Cycle Splitting, Path-Chain Gluing, and Degree Obstructions for Edge-Disjoint Cycles

This module provides general graph-theoretic combinators for cutting simple cycles into spanning
paths, splicing vertex-disjoint path chains along bridge edges into Hamiltonian cycles, and ruling
out pairs of edge-disjoint Hamiltonian cycles in graphs of minimum degree less than `4`:

* **Single-edge and two-vertex cycle splitting and reconnection**:
  `SimpleGraph.Walk.IsCycle.exists_isPath_of_mem_edges`,
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_isHamiltonian_of_mem_edges`,
  `SimpleGraph.Walk.IsCycle.exists_split_of_notMem_edges`,
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_split_of_notMem_edges`,
  `SimpleGraph.Walk.IsCycle.exists_reconnect_isPath_of_notMem_edges`, and
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_reconnect_isHamiltonian_of_notMem_edges`.
* **Binary and cyclic path-chain splicing**: `SimpleGraph.Walk.isPath_append_cons`,
  `SimpleGraph.Walk.IsPath.isCycle_concat`, `SimpleGraph.Walk.IsPath.isHamiltonianCycle_concat`,
  `SimpleGraph.Walk.chainSegments`, `SimpleGraph.Walk.cycleOfSegments`,
  `SimpleGraph.Walk.mem_support_cycleOfSegments`, `SimpleGraph.Walk.mem_edges_cycleOfSegments`,
  `SimpleGraph.Walk.isCycle_cycleOfSegments`, and
  `SimpleGraph.Walk.isHamiltonianCycle_cycleOfSegments`.
* **Degree obstruction for edge-disjoint cycles**:
  `SimpleGraph.four_le_degree_of_mem_edgeDisjoint_cycles` and
  `SimpleGraph.not_exists_two_edgeDisjoint_hamiltonianCycles_of_exists_degree_lt_four`.

## Main declarations

* `SimpleGraph.Walk.IsCycle.exists_isPath_of_mem_edges`,
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_isHamiltonian_of_mem_edges`,
  `SimpleGraph.Walk.IsCycle.exists_split_of_notMem_edges`,
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_split_of_notMem_edges`,
  `SimpleGraph.Walk.IsCycle.exists_reconnect_isPath_of_notMem_edges`,
  `SimpleGraph.Walk.IsHamiltonianCycle.exists_reconnect_isHamiltonian_of_notMem_edges`.
* `SimpleGraph.Walk.isPath_append_cons`, `SimpleGraph.Walk.support_append_cons`,
  `SimpleGraph.Walk.edges_append_cons`, `SimpleGraph.Walk.length_append_cons`,
  `SimpleGraph.Walk.IsPath.isCycle_concat`, `SimpleGraph.Walk.IsPath.isHamiltonianCycle_concat`,
  `SimpleGraph.Walk.chainSegments`, `SimpleGraph.Walk.cycleOfSegments`,
  `SimpleGraph.Walk.mem_support_cycleOfSegments`, `SimpleGraph.Walk.mem_edges_cycleOfSegments`,
  `SimpleGraph.Walk.isCycle_cycleOfSegments`,
  `SimpleGraph.Walk.isHamiltonianCycle_cycleOfSegments`.
* `SimpleGraph.four_le_degree_of_mem_edgeDisjoint_cycles`,
  `SimpleGraph.not_exists_two_edgeDisjoint_hamiltonianCycles_of_exists_degree_lt_four`.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### Cycle cutting and path-chain splicing utilities -/

section CycleCutAndSplice

private lemma isPath_tail_reverse_of_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v = c.snd) :
    ∃ p : G.Walk u v, p.IsPath ∧ (∀ x, x ∈ p.support ↔ x ∈ c.support) ∧
      p.edges.Nodup ∧ (∀ e, e ∈ p.edges ↔ e ∈ c.edges ∧ e ≠ s(u, v)) := by
  subst hv
  have hnotnil := hc.not_nil
  let q : G.Walk c.snd u := c.tail
  have hcons : Walk.cons (c.adj_snd hnotnil) q = c := c.cons_tail_eq hnotnil
  have hcyc_cons : (Walk.cons (c.adj_snd hnotnil) q).IsCycle := by rwa [hcons]
  obtain ⟨hq_path, hnotmem⟩ := (Walk.cons_isCycle_iff q (c.adj_snd hnotnil)).mp hcyc_cons
  have hc_supp : c.support = u :: q.support := by
    conv_lhs => rw [← hcons, Walk.support_cons]
  have hc_edges : c.edges = s(u, c.snd) :: q.edges := by
    conv_lhs => rw [← hcons, Walk.edges_cons]
  refine ⟨q.reverse, hq_path.reverse, fun x ↦ ?_, hq_path.reverse.isTrail.edges_nodup, fun e ↦ ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse, hc_supp, List.mem_cons]
    exact ⟨fun hx ↦ Or.inr hx, fun hx ↦ hx.elim (fun h ↦ h ▸ q.end_mem_support) id⟩
  · rw [Walk.edges_reverse, List.mem_reverse, hc_edges, List.mem_cons]
    exact ⟨fun he ↦ ⟨Or.inr he, fun heq ↦ hnotmem (heq ▸ he)⟩,
      fun ⟨he, hne⟩ ↦ he.resolve_left hne⟩

/-- Deleting an edge `s(u, v)` from a simple cycle `c` produces a simple path from `u` to `v`
visiting the same vertices and traversing every edge of `c` except `s(u, v)`. -/
theorem Walk.IsCycle.exists_isPath_of_mem_edges {V : Type*} {G : SimpleGraph V} {a u v : V}
    {c : G.Walk a a} (hc : c.IsCycle) (huv : s(u, v) ∈ c.edges) :
    ∃ p : G.Walk u v, p.IsPath ∧ (∀ x, x ∈ p.support ↔ x ∈ c.support) ∧
      p.edges.Nodup ∧ (∀ e, e ∈ p.edges ↔ e ∈ c.edges ∧ e ≠ s(u, v)) := by
  classical
  have hu : u ∈ c.support := c.fst_mem_support_of_mem_edges huv
  let c' : G.Walk u u := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have huv' : s(u, v) ∈ c'.edges := (c.rotate_edges u hu).mem_iff.mpr huv
  have hsupp' : ∀ x, x ∈ c'.support ↔ x ∈ c.support := fun x ↦ Walk.mem_support_rotate_iff c u hu
  have hedge' : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges u hu).mem_iff
  rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges huv' with hsnd | hpen
  · obtain ⟨p, hp, hps, hpn, hpe⟩ := isPath_tail_reverse_of_isCycle hc' hsnd
    exact ⟨p, hp, fun x ↦ (hps x).trans (hsupp' x), hpn, fun e ↦
      (hpe e).trans (and_congr_left fun _ ↦ hedge' e)⟩
  · have hpen' : v = c'.reverse.snd := by rw [Walk.snd_reverse]; exact hpen
    obtain ⟨p, hp, hps, hpn, hpe⟩ := isPath_tail_reverse_of_isCycle hc'.reverse hpen'
    refine ⟨p, hp, fun x ↦ (hps x).trans ?_, hpn, fun e ↦ (hpe e).trans ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse]; exact hsupp' x
    · rw [Walk.edges_reverse, List.mem_reverse]; exact and_congr_left fun _ ↦ hedge' e

/-- Deleting an edge `s(u, v)` from a Hamiltonian cycle `c` produces a Hamiltonian path from `u` to
`v` traversing every edge of `c` except `s(u, v)`. -/
theorem Walk.IsHamiltonianCycle.exists_isHamiltonian_of_mem_edges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a u v : V} {c : G.Walk a a} (hc : c.IsHamiltonianCycle)
    (huv : s(u, v) ∈ c.edges) :
    ∃ p : G.Walk u v, p.IsHamiltonian ∧ p.IsPath ∧ p.support.Nodup ∧
      (∀ x, x ∈ p.support) ∧ p.edges.Nodup ∧
      (∀ e, e ∈ p.edges ↔ e ∈ c.edges ∧ e ≠ s(u, v)) := by
  obtain ⟨p, hp, hsupp, hnodup, hedges⟩ := hc.isCycle.exists_isPath_of_mem_edges huv
  have hcov : ∀ x, x ∈ p.support := fun x ↦ (hsupp x).mpr (hc.mem_support x)
  exact ⟨p, hp.isHamiltonian_of_mem hcov, hp, hp.support_nodup, hcov, hnodup, hedges⟩

/-- Splitting a cycle `c` based at `v₀` at another cycle vertex `v₁ ≠ v₀` whose edge `s(v₀, v₁)`
does not belong to `c` produces distinct vertices `u ≠ v` outside `{v₀, v₁}` with cut edges
`s(v₀, u), s(v₁, v) ∈ c.edges` and two vertex- and edge-disjoint simple paths `p₁ : G.Walk u v₁`
and `p₂ : G.Walk v₀ v` partitioning `c.support` and `c.edges \ {s(v₀, u), s(v₁, v)}`. -/
theorem Walk.IsCycle.exists_split_of_notMem_edges {V : Type*} {G : SimpleGraph V} {v₀ v₁ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hv₁ : v₁ ∈ c.support) (hne : v₁ ≠ v₀)
    (hnot : s(v₀, v₁) ∉ c.edges) :
    ∃ (u v : V) (p₁ : G.Walk u v₁) (p₂ : G.Walk v₀ v),
      u ≠ v₀ ∧ u ≠ v₁ ∧ v ≠ v₀ ∧ v ≠ v₁ ∧ u ≠ v ∧
      s(v₀, u) ∈ c.edges ∧ s(v₁, v) ∈ c.edges ∧
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧ p₁.edges.Disjoint p₂.edges ∧
      (∀ x, x ∈ c.support ↔ x ∈ p₁.support ∨ x ∈ p₂.support) ∧
      (∀ e, e ∈ p₁.edges ∨ e ∈ p₂.edges ↔
        e ∈ c.edges ∧ e ≠ s(v₀, u) ∧ e ≠ s(v₁, v)) := by
  classical
  have hnotnil := hc.not_nil
  let u : V := c.snd
  have hu_adj : G.Adj v₀ u := c.adj_snd hnotnil
  let q : G.Walk u v₀ := c.tail
  have hcons : Walk.cons hu_adj q = c := c.cons_tail_eq hnotnil
  have hq_path : q.IsPath := hc.isPath_tail
  have hv₁_q : v₁ ∈ q.support := by
    rw [← hcons, Walk.support_cons, List.mem_cons] at hv₁
    exact hv₁.resolve_left hne
  let p₁ : G.Walk u v₁ := q.takeUntil v₁ hv₁_q
  let r : G.Walk v₁ v₀ := q.dropUntil v₁ hv₁_q
  have hspec : p₁.append r = q := q.take_spec hv₁_q
  have hr_notnil : ¬r.Nil := Walk.not_nil_of_ne hne
  let v : V := r.snd
  have hv_adj : G.Adj v₁ v := r.adj_snd hr_notnil
  let p₂' : G.Walk v v₀ := r.tail
  have hr_eq : Walk.cons hv_adj p₂' = r := r.cons_tail_eq hr_notnil
  have hq_eq : p₁.append (Walk.cons hv_adj p₂') = q := by rw [hr_eq, hspec]
  have hq_supp : q.support = p₁.support ++ p₂'.support := by
    rw [← hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hq_nodup : (p₁.support ++ p₂'.support).Nodup := hq_supp ▸ hq_path.support_nodup
  rw [List.nodup_append'] at hq_nodup
  have hp₁_path : p₁.IsPath := Walk.IsPath.mk' hq_nodup.1
  have hp₂'_path : p₂'.IsPath := Walk.IsPath.mk' hq_nodup.2.1
  let p₂ : G.Walk v₀ v := p₂'.reverse
  have hp₂_path : p₂.IsPath := hp₂'_path.reverse
  have hdisj : p₁.support.Disjoint p₂.support := by
    intro x hx₁ hx₂
    rw [Walk.support_reverse, List.mem_reverse] at hx₂
    exact hq_nodup.2.2 hx₁ hx₂
  have hc_edges : c.edges = s(v₀, u) :: (p₁.edges ++ s(v₁, v) :: p₂'.edges) := by
    rw [← hcons, Walk.edges_cons, ← hq_eq, Walk.edges_append, Walk.edges_cons]
  have hc_nodup : c.edges.Nodup := hc.isTrail.edges_nodup
  rw [hc_edges, List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or,
    List.nodup_append', List.nodup_cons] at hc_nodup
  have hu_mem : s(v₀, u) ∈ c.edges := by rw [hc_edges]; exact List.mem_cons_self
  have hv_mem : s(v₁, v) ∈ c.edges := by
    rw [hc_edges]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have hu_ne₀ : u ≠ v₀ := hu_adj.ne.symm
  have hu_ne₁ : u ≠ v₁ := fun hu_eq ↦ hnot (by have h := hu_mem; rw [hu_eq] at h; exact h)
  have hv_ne₁ : v ≠ v₁ := hv_adj.ne.symm
  have hv_ne₀ : v ≠ v₀ := fun hv_eq ↦
    hnot (by have h := hv_mem; rw [hv_eq, Sym2.eq_swap] at h; exact h)
  have huv_ne : u ≠ v := fun huv ↦
    hdisj p₁.start_mem_support (by rw [huv]; exact p₂.end_mem_support)
  have he_disj : p₁.edges.Disjoint p₂.edges := by
    intro e he₁ he₂
    rw [Walk.edges_reverse, List.mem_reverse] at he₂
    exact hc_nodup.2.2.2 he₁ (List.mem_cons_of_mem _ he₂)
  refine ⟨u, v, p₁, p₂, hu_ne₀, hu_ne₁, hv_ne₀, hv_ne₁, huv_ne, hu_mem, hv_mem,
    hp₁_path, hp₂_path, hdisj, he_disj, ?_, ?_⟩
  · intro x
    rw [← hcons, Walk.support_cons, hq_supp, List.mem_cons, List.mem_append, Walk.support_reverse,
      List.mem_reverse]
    constructor
    · rintro (rfl | hx₁ | hx₂)
      · exact Or.inr p₂'.end_mem_support
      · exact Or.inl hx₁
      · exact Or.inr hx₂
    · rintro (hx₁ | hx₂)
      · exact Or.inr (Or.inl hx₁)
      · exact Or.inr (Or.inr hx₂)
  · intro e
    rw [hc_edges, Walk.edges_reverse, List.mem_reverse, List.mem_cons, List.mem_append,
      List.mem_cons]
    have hv₁_not_p₁ : s(v₁, v) ∉ p₁.edges := fun h ↦ hc_nodup.2.2.2 h List.mem_cons_self
    constructor
    · rintro (he₁ | he₂)
      · exact ⟨Or.inr (Or.inl he₁), fun h ↦ hc_nodup.1.1 (h ▸ he₁), fun h ↦ hv₁_not_p₁ (h ▸ he₁)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr he₂)), fun h ↦ hc_nodup.1.2.2 (h ▸ he₂),
          fun h ↦ hc_nodup.2.2.1.1 (h ▸ he₂)⟩
    · rintro ⟨rfl | he₁ | rfl | he₂, hne₀, hne₁⟩
      exacts [absurd rfl hne₀, Or.inl he₁, absurd rfl hne₁, Or.inr he₂]

/-- Splitting a simple cycle `c` at two distinct cycle vertices `v₀ ≠ v₁` connected in `G` by a
chord `hab : G.Adj v₀ v₁` not in `c.edges` and reconnecting along `hab` yields a simple path from
`u` to `v` spanning `c.support` with edge set `(c.edges \ {s(v₀, u), s(v₁, v)}) ⊔ {s(v₀, v₁)}`. -/
theorem Walk.IsCycle.exists_reconnect_isPath_of_notMem_edges {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hv₁ : v₁ ∈ c.support) (hne : v₁ ≠ v₀)
    (hnot : s(v₀, v₁) ∉ c.edges) (hab : G.Adj v₀ v₁) :
    ∃ (u v : V) (r : G.Walk u v),
      u ≠ v₀ ∧ u ≠ v₁ ∧ v ≠ v₀ ∧ v ≠ v₁ ∧ u ≠ v ∧
      s(v₀, u) ∈ c.edges ∧ s(v₁, v) ∈ c.edges ∧
      r.IsPath ∧ r.edges.Nodup ∧ (∀ x, x ∈ r.support ↔ x ∈ c.support) ∧
      (∀ e, e ∈ r.edges ↔ (e ∈ c.edges ∧ e ≠ s(v₀, u) ∧ e ≠ s(v₁, v)) ∨ e = s(v₀, v₁)) := by
  obtain ⟨u, v, p₁, p₂, hu₀, hu₁, hv₀, hv₁', huv, hu_e, hv_e, hp₁, hp₂, hdisj, _, hsupp, hedges⟩ :=
    hc.exists_split_of_notMem_edges hv₁ hne hnot
  let r : G.Walk u v := p₁.append (Walk.cons hab.symm p₂)
  have hr_path : r.IsPath := by
    simp [r, Walk.isPath_append, hp₁, hp₂, hdisj]
  refine ⟨u, v, r, hu₀, hu₁, hv₀, hv₁', huv, hu_e, hv_e, hr_path, hr_path.isTrail.edges_nodup,
    fun x ↦ ?_, fun e ↦ ?_⟩
  · rw [show r.support = p₁.support ++ p₂.support by
        rw [Walk.support_append, Walk.support_cons, List.tail_cons],
      List.mem_append, ← hsupp x]
  · rw [show r.edges = p₁.edges ++ s(v₁, v₀) :: p₂.edges by
        rw [Walk.edges_append, Walk.edges_cons],
      List.mem_append, List.mem_cons, Sym2.eq_swap, ← hedges e]
    tauto

/-- Two-vertex splitting and chord reconnection for a Hamiltonian cycle `c`: for any distinct
vertices `a ≠ b` with `s(a, b) ∉ c.edges`, `c` splits into vertex- and edge-disjoint simple paths
`p₁ : G.Walk u b` and `p₂ : G.Walk v a` partitioning `V` and `c.edges \ {s(a, u), s(b, v)}`, and
whenever `hab : G.Adj a b`, `p₁.append (Walk.cons hab.symm p₂.reverse)` is a Hamiltonian path from
`u` to `v` with edge set `(c.edges \ {s(a, u), s(b, v)}) ⊔ {s(a, b)}`. -/
theorem Walk.IsHamiltonianCycle.exists_split_of_notMem_edges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x₀ a b : V} {c : G.Walk x₀ x₀} (hc : c.IsHamiltonianCycle)
    (hne : a ≠ b) (hnot : s(a, b) ∉ c.edges) :
    ∃ (u v : V) (p₁ : G.Walk u b) (p₂ : G.Walk v a),
      u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ u ≠ v ∧
      s(a, u) ∈ c.edges ∧ s(b, v) ∈ c.edges ∧
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support ∧ p₁.edges.Disjoint p₂.edges ∧
      (∀ x : V, x ∈ p₁.support ∨ x ∈ p₂.support) ∧
      (∀ e, e ∈ p₁.edges ∨ e ∈ p₂.edges ↔ e ∈ c.edges ∧ e ≠ s(a, u) ∧ e ≠ s(b, v)) ∧
      (∀ hab : G.Adj a b,
        let r : G.Walk u v := p₁.append (Walk.cons hab.symm p₂.reverse)
        r.IsHamiltonian ∧ r.IsPath ∧ r.edges.Nodup ∧
          (∀ e, e ∈ r.edges ↔ (e ∈ c.edges ∧ e ≠ s(a, u) ∧ e ≠ s(b, v)) ∨ e = s(a, b))) := by
  have ha : a ∈ c.support := hc.mem_support a
  let c' : G.Walk a a := c.rotate a ha
  have hc' : c'.IsCycle := hc.isCycle.rotate ha
  have hsupp' : ∀ x, x ∈ c'.support ↔ x ∈ c.support := fun x ↦ Walk.mem_support_rotate_iff c a ha
  have hedge' : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges a ha).mem_iff
  have hb' : b ∈ c'.support := (hsupp' b).mpr (hc.mem_support b)
  have hnot' : s(a, b) ∉ c'.edges := fun h ↦ hnot ((hedge' _).mp h)
  obtain ⟨u, v, p₁, p₂₀, hu₀, hu₁, hv₀, hv₁, huv, hu_e, hv_e, hp₁, hp₂₀, hdisj, he_disj,
      hcov, hedges⟩ := hc'.exists_split_of_notMem_edges hb' hne.symm hnot'
  let p₂ : G.Walk v a := p₂₀.reverse
  have hp₂ : p₂.IsPath := hp₂₀.reverse
  have hdisj' : p₁.support.Disjoint p₂.support := fun x hx₁ hx₂ ↦
    hdisj hx₁ (by simpa [p₂] using hx₂)
  have he_disj' : p₁.edges.Disjoint p₂.edges := fun e he₁ he₂ ↦
    he_disj he₁ (by simpa [p₂] using he₂)
  have hcov_all : ∀ x : V, x ∈ p₁.support ∨ x ∈ p₂.support := fun x ↦ by
    simpa [p₂] using (hcov x).mp ((hsupp' x).mpr (hc.mem_support x))
  have hedges_all : ∀ e, e ∈ p₁.edges ∨ e ∈ p₂.edges ↔
      e ∈ c.edges ∧ e ≠ s(a, u) ∧ e ≠ s(b, v) := fun e ↦ by
    simpa [p₂, hedge' e] using hedges e
  refine ⟨u, v, p₁, p₂, hu₀, hu₁, hv₀, hv₁, huv, (hedge' _).mp hu_e, (hedge' _).mp hv_e,
    hp₁, hp₂, hdisj', he_disj', hcov_all, hedges_all, fun hab ↦ ?_⟩
  intro r
  have hr_eq : r = p₁.append (Walk.cons hab.symm p₂₀) := by simp [r, p₂]
  have hr_path : r.IsPath := by
    rw [hr_eq]; simp [Walk.isPath_append, hp₁, hp₂₀, hdisj]
  have hr_cov : ∀ x : V, x ∈ r.support := fun x ↦ by
    rw [hr_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append]
    exact (hcov x).mp ((hsupp' x).mpr (hc.mem_support x))
  refine ⟨hr_path.isHamiltonian_of_mem hr_cov, hr_path, hr_path.isTrail.edges_nodup, fun e ↦ ?_⟩
  rw [hr_eq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, Sym2.eq_swap]
  have he_iff := hedges_all e
  simp only [p₂, Walk.edges_reverse, List.mem_reverse] at he_iff
  tauto

/-- Standalone chord-reconnection corollary for a Hamiltonian cycle `c`: if `a ≠ b`,
`s(a, b) ∉ c.edges`, and `G.Adj a b`, reconnecting the two split arcs of `c` along `s(a, b)` yields
a Hamiltonian path `r : G.Walk u v` with edge set `(c.edges \ {s(a, u), s(b, v)}) ⊔ {s(a, b)}`. -/
theorem Walk.IsHamiltonianCycle.exists_reconnect_isHamiltonian_of_notMem_edges {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {x₀ a b : V} {c : G.Walk x₀ x₀}
    (hc : c.IsHamiltonianCycle) (hne : a ≠ b) (hnot : s(a, b) ∉ c.edges) (hab : G.Adj a b) :
    ∃ (u v : V) (r : G.Walk u v),
      u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ u ≠ v ∧
      s(a, u) ∈ c.edges ∧ s(b, v) ∈ c.edges ∧
      r.IsHamiltonian ∧ r.IsPath ∧ r.edges.Nodup ∧
      (∀ e, e ∈ r.edges ↔ (e ∈ c.edges ∧ e ≠ s(a, u) ∧ e ≠ s(b, v)) ∨ e = s(a, b)) := by
  obtain ⟨u, v, p₁, p₂, hu₀, hu₁, hv₀, hv₁, huv, hu_e, hv_e, _, _, _, _, _, _, hrec⟩ :=
    hc.exists_split_of_notMem_edges hne hnot
  obtain ⟨hr_ham, hr_path, hr_nodup, hr_edges⟩ := hrec hab
  exact ⟨u, v, p₁.append (Walk.cons hab.symm p₂.reverse), hu₀, hu₁, hv₀, hv₁, huv, hu_e, hv_e,
    hr_ham, hr_path, hr_nodup, hr_edges⟩

theorem Walk.isPath_append_cons {V : Type*} {G : SimpleGraph V} {u x y v : V}
    {p : G.Walk u x} {q : G.Walk y v} (hxy : G.Adj x y) :
    (p.append (Walk.cons hxy q)).IsPath ↔ p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support := by
  simp [Walk.isPath_append]

theorem Walk.support_append_cons {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (p : G.Walk u x) (hxy : G.Adj x y) (q : G.Walk y v) :
    (p.append (Walk.cons hxy q)).support = p.support ++ q.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons]

theorem Walk.edges_append_cons {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (p : G.Walk u x) (hxy : G.Adj x y) (q : G.Walk y v) :
    (p.append (Walk.cons hxy q)).edges = p.edges ++ s(x, y) :: q.edges := by
  rw [Walk.edges_append, Walk.edges_cons]

theorem Walk.length_append_cons {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (p : G.Walk u x) (hxy : G.Adj x y) (q : G.Walk y v) :
    (p.append (Walk.cons hxy q)).length = p.length + 1 + q.length := by
  rw [Walk.length_append, Walk.length_cons, Nat.add_assoc, Nat.add_comm 1 q.length, ← Nat.add_assoc]

/-- Closing a simple path `p : G.Walk u v` of length at least `2` with an edge `v ~ u` yields a
simple cycle based at `u`. -/
theorem Walk.IsPath.isCycle_concat {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hvu : G.Adj v u) (hlen : 2 ≤ p.length) :
    (p.concat hvu).IsCycle := by
  rw [← Walk.isCycle_reverse, Walk.reverse_concat, Walk.cons_isCycle_iff]
  refine ⟨hp.reverse, fun hmem ↦ ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse] at hmem
  have h1 := hp.length_eq_one_of_mem_edges hmem
  omega

/-- Closing a spanning simple path `p : G.Walk u v` of length at least `2` with an edge `v ~ u`
yields a Hamiltonian cycle based at `u`. -/
theorem Walk.IsPath.isHamiltonianCycle_concat {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hvu : G.Adj v u) (hlen : 2 ≤ p.length)
    (hcov : ∀ x, x ∈ p.support) :
    (p.concat hvu).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨hp.isCycle_concat hvu hlen, fun x ↦ ?_⟩
  rw [Walk.support_concat]
  exact List.mem_append_left _ (hcov x)

private lemma fin_add_one_eq_succ {m k : ℕ} (hk : k + 1 < m + 1) :
    (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (m + 1)) + 1 = ⟨k + 1, hk⟩ := by
  ext
  have hm : 1 < m + 1 := by omega
  simp [Fin.val_add, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk]

private lemma fin_last_add_one {m : ℕ} :
    (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) + 1 = 0 := by
  ext
  rcases m with _ | m
  · decide
  · have hm : 1 < m + 2 := by omega
    simp [Fin.val_add, Nat.mod_eq_of_lt hm]

private def Walk.chainSegmentsAux {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : Fin (m + 1) → V}
    (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    ∀ (k : ℕ) (hk : k < m + 1), G.Walk (u 0) (v ⟨k, hk⟩)
  | 0, _ => p 0
  | k + 1, hk =>
    have hbridge : G.Adj (v ⟨k, Nat.lt_of_succ_lt hk⟩) (u ⟨k + 1, hk⟩) :=
      fin_add_one_eq_succ hk ▸ hadj ⟨k, Nat.lt_of_succ_lt hk⟩
    (Walk.chainSegmentsAux p hadj k (Nat.lt_of_succ_lt hk)).append
      (Walk.cons hbridge (p ⟨k + 1, hk⟩))

/-- Full open walk obtained by chaining all `m + 1` segments `p 0, ..., p m` via the bridge edges
`hadj 0, ..., hadj (m - 1)`. -/
def Walk.chainSegments {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : Fin (m + 1) → V}
    (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    G.Walk (u 0) (v ⟨m, Nat.lt_succ_self m⟩) :=
  Walk.chainSegmentsAux p hadj m (Nat.lt_succ_self m)

/-- Closed walk obtained by chaining all `m + 1` segments `p 0, ..., p m` via the cyclic bridge
edges `hadj : ∀ i, G.Adj (v i) (u (i + 1))`. -/
def Walk.cycleOfSegments {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : Fin (m + 1) → V}
    (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    G.Walk (u 0) (u 0) :=
  (Walk.chainSegments p hadj).concat (fin_last_add_one ▸ hadj ⟨m, Nat.lt_succ_self m⟩)

private lemma Walk.mem_support_chainSegmentsAux {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    ∀ (k : ℕ) (hk : k < m + 1) (x : V),
      x ∈ (Walk.chainSegmentsAux p hadj k hk).support ↔
        ∃ j : Fin (m + 1), j.val ≤ k ∧ x ∈ (p j).support
  | 0, _, x => by
    constructor
    · intro hx; exact ⟨0, Nat.le_refl 0, hx⟩
    · rintro ⟨j, hj0, hx⟩
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj0)
      subst hj
      exact hx
  | k + 1, hk, x => by
    rw [Walk.chainSegmentsAux, Walk.support_append_cons, List.mem_append,
      Walk.mem_support_chainSegmentsAux p hadj k (Nat.lt_of_succ_lt hk) x]
    constructor
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, Nat.le_succ_of_le hj, hx⟩
      · exact ⟨⟨k + 1, hk⟩, Nat.le_refl _, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hx⟩
      · exact Or.inr ((Fin.ext heq : j = ⟨k + 1, hk⟩) ▸ hx)

/-- Prefix chains of pairwise vertex-disjoint simple paths are simple paths. -/
private lemma Walk.isPath_chainSegmentsAux {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1)))
    (hp : ∀ i, (p i).IsPath) (hdisj : Pairwise fun i j ↦ (p i).support.Disjoint (p j).support) :
    ∀ (k : ℕ) (hk : k < m + 1), (Walk.chainSegmentsAux p hadj k hk).IsPath
  | 0, _ => hp 0
  | k + 1, hk => by
    rw [Walk.chainSegmentsAux, Walk.isPath_append_cons]
    refine ⟨Walk.isPath_chainSegmentsAux p hadj hp hdisj k (Nat.lt_of_succ_lt hk),
      hp ⟨k + 1, hk⟩, fun x hx₁ hx₂ ↦ ?_⟩
    rw [Walk.mem_support_chainSegmentsAux] at hx₁
    obtain ⟨j, hj, hxj⟩ := hx₁
    have hne : j ≠ ⟨k + 1, hk⟩ := fun h ↦ by
      have : j.val = k + 1 := congrArg Fin.val h
      omega
    exact hdisj hne hxj hx₂

private lemma Walk.mem_edges_chainSegmentsAux {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    ∀ (k : ℕ) (hk : k < m + 1) (e : Sym2 V),
      e ∈ (Walk.chainSegmentsAux p hadj k hk).edges ↔
        (∃ j : Fin (m + 1), j.val ≤ k ∧ e ∈ (p j).edges) ∨
          (∃ j : Fin (m + 1), j.val < k ∧ e = s(v j, u (j + 1)))
  | 0, _, e => by
    constructor
    · intro he; exact Or.inl ⟨0, Nat.le_refl 0, he⟩
    · rintro (⟨j, hj0, he⟩ | ⟨j, hj0, _⟩)
      · have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj0)
        subst hj
        exact he
      · omega
  | k + 1, hk, e => by
    have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
    have hidx : (⟨k, hk'⟩ : Fin (m + 1)) + 1 = ⟨k + 1, hk⟩ := fin_add_one_eq_succ hk
    rw [Walk.chainSegmentsAux, Walk.edges_append_cons, List.mem_append, List.mem_cons,
      Walk.mem_edges_chainSegmentsAux p hadj k hk' e]
    constructor
    · rintro ((⟨j, hj, he⟩ | ⟨j, hj, he⟩) | rfl | he)
      · exact Or.inl ⟨j, Nat.le_succ_of_le hj, he⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact Or.inr ⟨⟨k, hk'⟩, Nat.lt_succ_self k, by rw [hidx]⟩
      · exact Or.inl ⟨⟨k + 1, hk⟩, Nat.le_refl _, he⟩
    · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl (Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, he⟩)
        · exact Or.inr (Or.inr ((Fin.ext heq : j = ⟨k + 1, hk⟩) ▸ he))
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact Or.inl (Or.inr ⟨j, hlt, he⟩)
        · have hj' : j = ⟨k, hk'⟩ := Fin.ext heq
          subst hj'
          exact Or.inr (Or.inl (by rw [← hidx]; exact he))

/-- Lower bound on the length of `Walk.chainSegmentsAux` in terms of the segment index `k` and any
constituent segment length. -/
private lemma Walk.length_ge_add_length_chainSegmentsAux {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1))) :
    ∀ (k : ℕ) (hk : k < m + 1) (j : Fin (m + 1)),
      j.val ≤ k → k + (p j).length ≤ (Walk.chainSegmentsAux p hadj k hk).length
  | 0, _, j, hj => by
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    simp [Walk.chainSegmentsAux]
  | k + 1, hk, j, hj => by
    have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
    rw [Walk.chainSegmentsAux, Walk.length_append_cons]
    have h0 := Walk.length_ge_add_length_chainSegmentsAux p hadj k hk' 0 (Nat.zero_le k)
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · have hj' := Walk.length_ge_add_length_chainSegmentsAux p hadj k hk' j
        (Nat.lt_succ_iff.mp hlt)
      omega
    · have hj_eq : j = ⟨k + 1, hk⟩ := Fin.ext heq
      subst hj_eq
      omega

/-- Every vertex appearing in `Walk.cycleOfSegments p hadj` belongs to one of the segments `p i`. -/
theorem Walk.mem_support_cycleOfSegments {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1)))
    (x : V) :
    x ∈ (Walk.cycleOfSegments p hadj).support ↔ ∃ i : Fin (m + 1), x ∈ (p i).support := by
  rw [Walk.cycleOfSegments, Walk.support_concat, List.mem_append, List.mem_singleton,
    Walk.chainSegments, Walk.mem_support_chainSegmentsAux]
  constructor
  · rintro (⟨i, _, hx⟩ | rfl)
    · exact ⟨i, hx⟩
    · exact ⟨0, (p 0).start_mem_support⟩
  · rintro ⟨i, hx⟩
    exact Or.inl ⟨i, Nat.le_of_lt_succ i.isLt, hx⟩

/-- The edge set of `Walk.cycleOfSegments p hadj` is the exact union of the segment edge sets and
the bridge edges `s(v i, u (i + 1))`. -/
theorem Walk.mem_edges_cycleOfSegments {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1)))
    (e : Sym2 V) :
    e ∈ (Walk.cycleOfSegments p hadj).edges ↔
      (∃ i : Fin (m + 1), e ∈ (p i).edges) ∨
        (∃ i : Fin (m + 1), e = s(v i, u (i + 1))) := by
  rw [Walk.cycleOfSegments, Walk.edges_concat, List.concat_eq_append, List.mem_append,
    List.mem_singleton, Walk.chainSegments, Walk.mem_edges_chainSegmentsAux]
  constructor
  · rintro ((⟨i, _, he⟩ | ⟨i, _, he⟩) | rfl)
    · exact Or.inl ⟨i, he⟩
    · exact Or.inr ⟨i, he⟩
    · exact Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, by rw [fin_last_add_one]⟩
  · rintro (⟨i, he⟩ | ⟨i, he⟩)
    · exact Or.inl (Or.inl ⟨i, Nat.le_of_lt_succ i.isLt, he⟩)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
      · exact Or.inl (Or.inr ⟨i, hlt, he⟩)
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
        subst hi
        exact Or.inr (by rw [← fin_last_add_one]; exact he)

/-- Gluing pairwise vertex-disjoint simple paths via bridge edges produces a simple cycle provided
the open chain has length at least `2` (in particular whenever `2 ≤ m`, or `1 ≤ m` with a
non-trivial segment). -/
theorem Walk.isCycle_cycleOfSegments {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i)) (hadj : ∀ i, G.Adj (v i) (u (i + 1)))
    (hp : ∀ i, (p i).IsPath) (hdisj : Pairwise fun i j ↦ (p i).support.Disjoint (p j).support)
    (hlen : 2 ≤ m ∨ ∃ i : Fin (m + 1), 2 ≤ m + (p i).length) :
    (Walk.cycleOfSegments p hadj).IsCycle := by
  have hpath := Walk.isPath_chainSegmentsAux p hadj hp hdisj m (Nat.lt_succ_self m)
  have hlen' : 2 ≤ (Walk.chainSegments p hadj).length := by
    change 2 ≤ (Walk.chainSegmentsAux p hadj m (Nat.lt_succ_self m)).length
    rcases hlen with hm | ⟨i, hi⟩
    · have h0 := Walk.length_ge_add_length_chainSegmentsAux p hadj m (Nat.lt_succ_self m)
        0 (Nat.zero_le m)
      omega
    · have h1 := Walk.length_ge_add_length_chainSegmentsAux p hadj m (Nat.lt_succ_self m)
        i (Nat.le_of_lt_succ i.isLt)
      omega
  exact hpath.isCycle_concat (fin_last_add_one ▸ hadj ⟨m, Nat.lt_succ_self m⟩) hlen'

/-- Gluing pairwise vertex-disjoint simple paths that cover all vertices via bridge edges produces
a Hamiltonian cycle provided the open chain has length at least `2`. -/
theorem Walk.isHamiltonianCycle_cycleOfSegments {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {u v : Fin (m + 1) → V} (p : ∀ i, G.Walk (u i) (v i))
    (hadj : ∀ i, G.Adj (v i) (u (i + 1))) (hp : ∀ i, (p i).IsPath)
    (hdisj : Pairwise fun i j ↦ (p i).support.Disjoint (p j).support)
    (hcov : ∀ x : V, ∃ i : Fin (m + 1), x ∈ (p i).support)
    (hlen : 2 ≤ m ∨ ∃ i : Fin (m + 1), 2 ≤ m + (p i).length) :
    (Walk.cycleOfSegments p hadj).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨Walk.isCycle_cycleOfSegments p hadj hp hdisj hlen, fun x ↦ ?_⟩
  rw [Walk.mem_support_cycleOfSegments]
  exact hcov x

end CycleCutAndSplice

/-! ### Degree obstruction for edge-disjoint cycles -/

section DegreeObstruction

/-- Any vertex lying on two edge-disjoint simple cycles has degree at least `4`. -/
theorem four_le_degree_of_mem_edgeDisjoint_cycles {V : Type*} {G : SimpleGraph V}
    {a b v : V} [Fintype (G.neighborSet v)]
    {c₁ : G.Walk a a} {c₂ : G.Walk b b}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hdisj : c₁.edges.Disjoint c₂.edges)
    (hv₁ : v ∈ c₁.support) (hv₂ : v ∈ c₂.support) :
    4 ≤ G.degree v := by
  classical
  let c₁' := c₁.rotate v hv₁
  let c₂' := c₂.rotate v hv₂
  have hc₁' : c₁'.IsCycle := hc₁.rotate hv₁
  have hc₂' : c₂'.IsCycle := hc₂.rotate hv₂
  let x₁ := c₁'.snd
  let y₁ := c₁'.penultimate
  let x₂ := c₂'.snd
  let y₂ := c₂'.penultimate
  have hx₁_edge : s(v, x₁) ∈ c₁.edges := (c₁.rotate_edges v hv₁).mem_iff.mp
    (Walk.mk_start_snd_mem_edges hc₁'.not_nil)
  have hy₁_edge : s(v, y₁) ∈ c₁.edges := by
    have hpen : s(y₁, v) ∈ c₁'.edges := by
      rw [← c₁'.concat_dropLast (c₁'.adj_penultimate hc₁'.not_nil), Walk.edges_concat]
      simp [y₁]
    rw [Sym2.eq_swap] at hpen
    exact (c₁.rotate_edges v hv₁).mem_iff.mp hpen
  have hx₂_edge : s(v, x₂) ∈ c₂.edges := (c₂.rotate_edges v hv₂).mem_iff.mp
    (Walk.mk_start_snd_mem_edges hc₂'.not_nil)
  have hy₂_edge : s(v, y₂) ∈ c₂.edges := by
    have hpen : s(y₂, v) ∈ c₂'.edges := by
      rw [← c₂'.concat_dropLast (c₂'.adj_penultimate hc₂'.not_nil), Walk.edges_concat]
      simp [y₂]
    rw [Sym2.eq_swap] at hpen
    exact (c₂.rotate_edges v hv₂).mem_iff.mp hpen
  have hxy₁ : x₁ ≠ y₁ := hc₁'.snd_ne_penultimate
  have hxy₂ : x₂ ≠ y₂ := hc₂'.snd_ne_penultimate
  have hx₁x₂ : x₁ ≠ x₂ := fun h ↦ hdisj hx₁_edge (h ▸ hx₂_edge)
  have hx₁y₂ : x₁ ≠ y₂ := fun h ↦ hdisj hx₁_edge (h ▸ hy₂_edge)
  have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hdisj hy₁_edge (h ▸ hx₂_edge)
  have hy₁y₂ : y₁ ≠ y₂ := fun h ↦ hdisj hy₁_edge (h ▸ hy₂_edge)
  have hsub : ({x₁, y₁, x₂, y₂} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl | rfl
    · exact c₁'.adj_snd hc₁'.not_nil
    · exact (c₁'.adj_penultimate hc₁'.not_nil).symm
    · exact c₂'.adj_snd hc₂'.not_nil
    · exact (c₂'.adj_penultimate hc₂'.not_nil).symm
  have hcard : ({x₁, y₁, x₂, y₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy₂]
    · simp [hy₁x₂, hy₁y₂]
    · simp [hxy₁, hx₁x₂, hx₁y₂]
  rw [← card_neighborFinset_eq_degree, ← hcard]
  exact Finset.card_le_card hsub

/-- If some vertex of a locally finite graph has degree strictly less than `4`, then the graph
cannot admit two edge-disjoint Hamiltonian cycles. -/
theorem not_exists_two_edgeDisjoint_hamiltonianCycles_of_exists_degree_lt_four
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hv : ∃ v : V, G.degree v < 4) :
    ¬ ∃ (a b : V) (c₁ : G.Walk a a) (c₂ : G.Walk b b),
      c₁.IsHamiltonianCycle ∧ c₂.IsHamiltonianCycle ∧ c₁.edges.Disjoint c₂.edges := by
  obtain ⟨v, hvlt⟩ := hv
  rintro ⟨a, b, c₁, c₂, hc₁, hc₂, hdisj⟩
  have h4 := four_le_degree_of_mem_edgeDisjoint_cycles hc₁.isCycle hc₂.isCycle hdisj
    (hc₁.mem_support v) (hc₂.mem_support v)
  omega

end DegreeObstruction

end SimpleGraph
