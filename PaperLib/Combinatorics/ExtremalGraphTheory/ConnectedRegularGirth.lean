module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Regular Graphs of High Girth (Erdős–Sachs Theorem)

This module strengthens the finite regular high-girth existence theorem from
`PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth` to produce **connected** `r`-regular
simple graphs of arbitrarily large order `n ≥ N` and girth at least `k` for all integers
`r ≥ 2` and `k ≥ 3`.

Starting from a (possibly disconnected) `r`-regular graph `G₀` on
`2 * max N (erdosSachsBound r k + 1)` vertices with extended girth at least `k`, we take a graph
`G` minimizing the number of connected components. If `G` is disconnected, a finite `r`-regular
component (`r ≥ 2`) cannot be acyclic and therefore contains a non-bridge edge `{x₁, y₁}`.
Replacing `{x₁, y₁}` and any edge `{w, y₂}` in another component by `{x₁, w}` and `{y₁, y₂}`
preserves `r`-regularity and extended girth at least `k` while strictly reducing the number of
connected components, yielding a contradiction.

## Main declarations

- `SimpleGraph.exists_connected_isRegularOfDegree_and_le_egirth`: connected Erdős–Sachs theorem
  in `ℕ∞`-valued `SimpleGraph.egirth` form.
- `SimpleGraph.exists_connected_isRegularOfDegree_and_le_girth`: connected Erdős–Sachs theorem
  in `ℕ`-valued `SimpleGraph.girth` form.
- `SimpleGraph.connected_cycleGraph_four_isRegularOfDegree_and_four_le_girth`: concrete `2`-regular
  connected witness (`cycleGraph 4`).

## References

- P. Erdős and H. Sachs, *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*,
  Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe **12** (1963), 251–257.
-/

public section

open Finset

namespace SimpleGraph

section Helpers

/-- Deleting the single edge `s(x, y)` from `G`. -/
private def deleteEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ s(x, y)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Inserting the single edge `s(x, y)` (when `x ≠ y`) into `G`. -/
private def insertEdge {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (x ≠ y ∧ s(u, v) = s(x, y))
  symm := ⟨fun _ _ h ↦
    h.elim (fun h ↦ Or.inl h.symm) (fun ⟨hne, heq⟩ ↦ Or.inr ⟨hne, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨hne, heq⟩
    · exact G.loopless.irrefl u h
    · simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)⟩

private lemma deleteEdge_le {V : Type*} (G : SimpleGraph V) (x y : V) :
    deleteEdge G x y ≤ G := fun _ _ h ↦ h.1

private lemma mem_neighborFinset_deleteEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x y u w : V) [DecidableRel (deleteEdge G x y).Adj] :
    w ∈ (deleteEdge G x y).neighborFinset u ↔ G.Adj u w ∧ s(u, w) ≠ s(x, y) :=
  mem_neighborFinset _ u w

private lemma mem_neighborFinset_insertEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x y u w : V) [DecidableRel (insertEdge G x y).Adj] :
    w ∈ (insertEdge G x y).neighborFinset u ↔ G.Adj u w ∨ (x ≠ y ∧ s(u, w) = s(x, y)) :=
  mem_neighborFinset _ u w

private lemma degree_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y u : V)
    [DecidableRel (deleteEdge G x y).Adj] :
    (deleteEdge G x y).degree u = G.degree u - if G.Adj x y ∧ (u = x ∨ u = y) then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hadj : G.Adj x y
  · by_cases hux : u = x
    · subst hux
      have heq : (deleteEdge G u y).neighborFinset u = G.neighborFinset u \ {y} := by
        ext w
        rw [mem_neighborFinset_deleteEdge, Finset.mem_sdiff, Finset.mem_singleton,
          mem_neighborFinset]
        refine ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun hwy ↦ hne (by rw [hwy])⟩,
          fun ⟨h, hwy⟩ ↦ ⟨h, fun c ↦ ?_⟩⟩
        rw [Sym2.eq_iff] at c
        rcases c with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwy h2
        · exact hadj.ne h1
      rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset u y).mpr hadj)), Finset.card_singleton]
      simp [hadj]
    · by_cases huy : u = y
      · subst huy
        have heq : (deleteEdge G x u).neighborFinset u = G.neighborFinset u \ {x} := by
          ext w
          rw [mem_neighborFinset_deleteEdge, Finset.mem_sdiff, Finset.mem_singleton,
            mem_neighborFinset]
          refine ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun hwx ↦ hne (by rw [hwx, Sym2.eq_swap])⟩,
            fun ⟨h, hwx⟩ ↦ ⟨h, fun c ↦ ?_⟩⟩
          rw [Sym2.eq_iff] at c
          rcases c with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hadj.ne h1.symm
          · exact hwx h2
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((G.mem_neighborFinset u x).mpr hadj.symm)), Finset.card_singleton]
        simp [hadj, hux]
      · have heq : (deleteEdge G x y).neighborFinset u = G.neighborFinset u := by
          ext w
          rw [mem_neighborFinset_deleteEdge, mem_neighborFinset]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun c ↦ ?_⟩⟩
          rw [Sym2.eq_iff] at c
          rcases c with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hux h1
          · exact huy h1
        simp [heq, hux, huy]
  · have heq : (deleteEdge G x y).neighborFinset u = G.neighborFinset u := by
      ext w
      rw [mem_neighborFinset_deleteEdge, mem_neighborFinset]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun c ↦ ?_⟩⟩
      rw [Sym2.eq_iff] at c
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj h
      · exact hadj h.symm
    simp [heq, hadj]

private lemma degree_insertEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y u : V)
    [DecidableRel (insertEdge G x y).Adj] (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (insertEdge G x y).degree u = G.degree u + if u = x ∨ u = y then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hux : u = x
  · subst hux
    have heq : (insertEdge G u y).neighborFinset u = insert y (G.neighborFinset u) := by
      ext w
      rw [mem_neighborFinset_insertEdge, Finset.mem_insert, mem_neighborFinset]
      refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, c⟩ ↦ ?_,
        fun h ↦ h.elim (fun h ↦ Or.inr ⟨hxy, by rw [h]⟩) Or.inl⟩
      rw [Sym2.eq_iff] at c
      rcases c with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h2
      · exact False.elim (hxy h1)
    rw [heq, Finset.card_insert_of_notMem (by simpa [mem_neighborFinset] using hnadj)]
    simp
  · by_cases huy : u = y
    · subst huy
      have heq : (insertEdge G x u).neighborFinset u = insert x (G.neighborFinset u) := by
        ext w
        rw [mem_neighborFinset_insertEdge, Finset.mem_insert, mem_neighborFinset]
        refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, c⟩ ↦ ?_,
          fun h ↦ h.elim (fun h ↦ Or.inr ⟨hxy, by rw [h, Sym2.eq_swap]⟩) Or.inl⟩
        rw [Sym2.eq_iff] at c
        rcases c with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hxy h1.symm)
        · exact Or.inl h2
      rw [heq, Finset.card_insert_of_notMem (by
        simpa [mem_neighborFinset] using fun h ↦ hnadj h.symm)]
      simp [hux]
    · have heq : (insertEdge G x y).neighborFinset u = G.neighborFinset u := by
        ext w
        rw [mem_neighborFinset_insertEdge, mem_neighborFinset]
        refine ⟨fun h ↦ h.elim id fun ⟨_, c⟩ ↦ ?_, Or.inl⟩
        rw [Sym2.eq_iff] at c
        rcases c with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hux h1)
        · exact False.elim (huy h1)
      simp [heq, hux, huy]

private lemma walk_insertEdge_split {V : Type*} (G : SimpleGraph V) (x y : V) {u v : V}
    (p : (insertEdge G x y).Walk u v) (hp : p.edges.Nodup) :
    (∃ q : G.Walk u v, q.length = p.length ∧ q.edges = p.edges) ∨
      (∃ (q₁ : G.Walk u x) (q₂ : G.Walk y v), q₁.length + q₂.length + 1 = p.length) ∨
      (∃ (q₁ : G.Walk u y) (q₂ : G.Walk x v), q₁.length + q₂.length + 1 = p.length) := by
  induction p with
  | nil => exact Or.inl ⟨.nil, rfl, rfl⟩
  | @cons a b c hab r ih =>
    simp only [Walk.edges_cons, List.nodup_cons] at hp
    rcases hp with ⟨hnotmem, hnodup⟩
    by_cases heq : s(a, b) = s(x, y)
    · have hab_not_r : s(x, y) ∉ r.edges := heq ▸ hnotmem
      have hr_avoid : ∀ e ∈ r.edges, e ≠ s(x, y) := fun e he h ↦ hab_not_r (h ▸ he)
      have hwalk_G : ∀ {w₁ w₂ : V} (s : (insertEdge G x y).Walk w₁ w₂),
          (∀ e ∈ s.edges, e ≠ s(x, y)) → ∃ q : G.Walk w₁ w₂, q.length = s.length := by
        intro w₁ w₂ s hs
        induction s with
        | nil => exact ⟨.nil, rfl⟩
        | @cons u₁ u₂ u₃ hu s' ihs =>
          simp only [Walk.edges_cons, List.mem_cons, forall_eq_or_imp] at hs
          have huG : G.Adj u₁ u₂ := by
            rcases hu with h | ⟨_, h⟩
            · exact h
            · exact False.elim (hs.1 h)
          obtain ⟨q', hq'⟩ := ihs hs.2
          exact ⟨.cons huG q', by simp [hq']⟩
      obtain ⟨q, hq⟩ := hwalk_G r hr_avoid
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨.nil, q, by simp [hq]⟩)
      · exact Or.inr (Or.inr ⟨.nil, q, by simp [hq]⟩)
    · have habG : G.Adj a b := by
        rcases hab with h | ⟨_, h⟩
        · exact h
        · exact False.elim (heq h)
      rcases ih hnodup with ⟨q, hq, hq_edges⟩ | ⟨q₁, q₂, hlen⟩ | ⟨q₁, q₂, hlen⟩
      · exact Or.inl ⟨.cons habG q, by simp [hq], by simp [Walk.edges_cons, hq_edges]⟩
      · exact Or.inr (Or.inl ⟨.cons habG q₁, q₂, by simp; omega⟩)
      · exact Or.inr (Or.inr ⟨.cons habG q₁, q₂, by simp; omega⟩)

private lemma le_egirth_insertEdge {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (heg : (k : ℕ∞) ≤ G.egirth) {x y : V} (hdist : ((k - 1 : ℕ) : ℕ∞) ≤ G.edist x y) :
    (k : ℕ∞) ≤ (insertEdge G x y).egirth := by
  rw [le_egirth] at heg ⊢
  intro a c hc
  rcases walk_insertEdge_split G x y c hc.edges_nodup with
    ⟨q, hq, hq_edges⟩ | ⟨q₁, q₂, hlen⟩ | ⟨q₁, q₂, hlen⟩
  · have hq_ne : q ≠ Walk.nil := by
      cases q with
      | nil =>
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ _ => simp at hq
      | cons _ _ => exact fun h ↦ by cases h
    have hq_nodup : q.edges.Nodup := by rw [hq_edges]; exact hc.edges_nodup
    have hcirc : q.IsCircuit := ⟨⟨hq_nodup⟩, hq_ne⟩
    have hle := le_trans (le_egirth.mpr heg) hcirc.egirth_le_length
    norm_cast at hle ⊢
    omega
  · have hd : G.edist x y ≤ (q₂.append q₁).length := by
      rw [edist_comm]; exact (q₂.append q₁).edist_le
    have h1 := le_trans hdist hd
    rw [Walk.length_append] at h1
    norm_cast at h1 ⊢
    omega
  · have hd : G.edist x y ≤ (q₂.append q₁).length := (q₂.append q₁).edist_le
    have h1 := le_trans hdist hd
    rw [Walk.length_append] at h1
    norm_cast at h1 ⊢
    omega

private lemma mapLe_edges_eq {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {u v : V} (w : H₁.Walk u v) : (w.mapLe hle).edges = w.edges := by
  induction w with
  | nil => rfl
  | @cons a b d hab r ihr => simp [Walk.edges_cons, ihr]

private lemma le_edist_deleteEdge {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (heg : (k : ℕ∞) ≤ G.egirth) {y z : V} (hyz : G.Adj y z) :
    ((k - 1 : ℕ) : ℕ∞) ≤ (deleteEdge G y z).edist y z := by
  classical
  rw [edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨p, rfl⟩
  let q := p.bypass
  let qG : G.Walk y z := q.mapLe (deleteEdge_le G y z)
  have hnotmem : s(z, y) ∉ qG.edges := by
    have hnotmem_del : s(z, y) ∉ q.edges := by
      have hbyp : ∀ {u v : V} (w : (deleteEdge G y z).Walk u v),
          s(z, y) ∉ w.bypass.edges := by
        intro u v w
        induction w with
        | nil => simp [Walk.bypass]
        | @cons a b d hab r ihr =>
          rw [Walk.bypass]
          split_ifs with hs
          · intro hmem
            exact ihr ((Walk.edges_dropUntil_subset_edges r.bypass hs) hmem)
          · simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
            refine ⟨⟨fun ⟨h1, h2⟩ ↦ hab.2 (by rw [← h1, ← h2]; exact Sym2.eq_swap),
              fun ⟨h1, h2⟩ ↦ hab.2 (by rw [← h1, ← h2])⟩, ihr⟩
      exact hbyp p
    intro hmem
    dsimp only [qG] at hmem
    rw [mapLe_edges_eq] at hmem
    exact hnotmem_del hmem
  let c : G.Walk z z := Walk.cons hyz.symm qG
  have hc : c.IsCircuit :=
    ⟨⟨by
      simp only [c, Walk.edges_cons, List.nodup_cons]
      refine ⟨hnotmem, ?_⟩
      dsimp only [qG, q]
      rw [mapLe_edges_eq]
      exact p.bypass_isPath.isTrail.edges_nodup⟩, by simp [c]⟩
  have hle := le_trans heg hc.egirth_le_length
  have hlen_byp : q.length ≤ p.length := p.length_bypass_le_length
  simp only [c, qG, Walk.length_cons, Walk.length_mapLe] at hle
  have hle' : k ≤ q.length + 1 := Nat.cast_le.mp hle
  exact Nat.cast_le.mpr (by omega)

private lemma append_single_penultimate {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hvw : G.Adj v w) :
    (p.append (Walk.cons hvw Walk.nil)).penultimate = v := by
  revert hvw
  induction p with
  | nil => intro _; rfl
  | cons _ s ih =>
    intro hvw
    cases s with
    | nil => rfl
    | cons _ _ => exact ih hvw

end Helpers

section MainTheorems

/-- **Connected Erdős–Sachs Theorem (extended girth form)**: for all integers `r ≥ 2`, `k ≥ 3`,
and `N : ℕ`, there exist `n ≥ N` and a connected `r`-regular simple graph `G` on `Fin n` with
`(k : ℕ∞) ≤ G.egirth`. -/
theorem exists_connected_isRegularOfDegree_and_le_egirth
    (r k N : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ (k : ℕ∞) ≤ G.egirth := by
  classical
  let m := max N (erdosSachsBound r k + 1)
  have heven : Even (r * (2 * m)) := ⟨r * m, by ring⟩
  have hm_bound : erdosSachsBound r k ≤ 2 * m := by
    have : erdosSachsBound r k + 1 ≤ m := le_max_right _ _
    omega
  obtain ⟨G₀, hdec₀, hreg₀, heg₀⟩ :=
    exists_isRegularOfDegree_and_le_egirth (k := r) (ℓ := k) (n := 2 * m) hr hk heven hm_bound
  let V := Fin (2 * m)
  have hneV : Nonempty V := ⟨⟨0, by have := erdosSachsBound_pos hr hk; omega⟩⟩
  let P : SimpleGraph V → Prop := fun G ↦ G.IsRegularOfDegree r ∧ (k : ℕ∞) ≤ G.egirth
  let S : Finset (SimpleGraph V) := Finset.univ.filter P
  have hG₀S : G₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    refine ⟨fun v ↦ ?_, heg₀⟩
    convert hreg₀ v⟩
  obtain ⟨G, hGS, hmin⟩ := Finset.exists_min_image S
    (fun G ↦ @Fintype.card G.ConnectedComponent (Fintype.ofFinite _)) ⟨G₀, hG₀S⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hGS hmin
  rcases hGS with ⟨hreg, heg⟩
  refine ⟨2 * m, by omega, G, inferInstance, ?_, fun v ↦ by convert hreg v, heg⟩
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨v₀⟩ := hneV
  refine ⟨v₀, fun w ↦ ?_⟩
  by_contra hnot_reach
  have hex_nonbridge : ∃ x₁ y₁ : V, G.Reachable v₀ x₁ ∧ G.Adj x₁ y₁ ∧
      (deleteEdge G x₁ y₁).Reachable x₁ y₁ := by
    by_contra hno_nb; push Not at hno_nb
    let C₀ : Finset V := Finset.univ.filter fun u ↦ G.Reachable v₀ u
    have hv₀C : v₀ ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl v₀⟩
    have hacyc : ∀ (a : V) (c : G.Walk a a), a ∈ C₀ → ¬ c.IsCycle := by
      intro a c ha hc
      have hlen3 := hc.three_le_length
      cases c with
      | nil => simp at hlen3
      | @cons _ b _ hab r =>
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons] at hnd
        have hr_del : ∀ {u₁ u₂ : V} (s : G.Walk u₁ u₂), s(a, b) ∉ s.edges →
            (deleteEdge G a b).Walk u₁ u₂ := by
          intro u₁ u₂ s
          induction s with
          | nil => intro _; exact .nil
          | @cons x₁ x₂ x₃ hx s' ihs =>
            simp only [Walk.edges_cons, List.mem_cons, not_or]
            rintro ⟨hnot1, hnot2⟩
            exact .cons ⟨hx, Ne.symm hnot1⟩ (ihs hnot2)
        have ha_reach : G.Reachable v₀ a := (Finset.mem_filter.mp ha).2
        exact hno_nb a b ha_reach hab (hr_del r hnd.1).reverse.reachable
    have hex_leaf : ∃ u ∈ C₀, G.degree u ≤ 1 := by
      let Lset : Finset ℕ := (Finset.range (2 * m + 1)).filter fun L ↦
        ∃ (a b : V) (p : G.Walk a b), a ∈ C₀ ∧ p.IsPath ∧ p.length = L
      have hLne : Lset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        v₀, v₀, .nil, hv₀C, Walk.IsPath.nil, rfl⟩⟩
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Lset id hLne
      rcases (Finset.mem_filter.mp hM_mem).2 with ⟨a, b, p, haC, hp, rfl⟩
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp haC).2.trans p.reachable⟩, ?_⟩
      rw [← card_neighborFinset_eq_degree]
      by_contra hgt; push Not at hgt
      have hgt' : 1 < (G.neighborFinset b).card := by omega
      obtain ⟨z, hz, hz_ne_pen⟩ : ∃ z ∈ G.neighborFinset b, z ≠ p.penultimate := by
        obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hgt'
        by_cases h1 : z₁ = p.penultimate
        · exact ⟨z₂, hz₂, fun h2 ↦ hne12 (h1.trans h2.symm)⟩
        · exact ⟨z₁, hz₁, h1⟩
      have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hz
      by_cases hz_supp : z ∈ p.support
      · exfalso
        have hq_path : (p.dropUntil z hz_supp).IsPath := hp.dropUntil hz_supp
        have hspec := p.take_spec hz_supp
        have hq_len2 : 2 ≤ (p.dropUntil z hz_supp).length := by
          have hzb_ne : z ≠ b := G.ne_of_adj hbz.symm
          generalize hq_def : p.dropUntil z hz_supp = q at hspec ⊢
          rcases q with _ | ⟨hzw', _ | ⟨hw'z', q''⟩⟩
          · exact False.elim (hzb_ne rfl)
          · have hpen_eq := append_single_penultimate (p.takeUntil z hz_supp) hzw'
            rw [hspec] at hpen_eq
            exact False.elim (hz_ne_pen hpen_eq.symm)
          · simp
        let c : G.Walk b b := Walk.cons hbz (p.dropUntil z hz_supp)
        have hnot_in : ∀ {u₁ u₂ : V} (r : G.Walk u₁ u₂), r.IsPath → 2 ≤ r.length →
            s(u₂, u₁) ∉ r.edges := by
          intro u₁ u₂ r hr hlen2 hmem_r
          rcases r with _ | ⟨hxy, _ | ⟨hyz, r''⟩⟩
          · simp at hlen2
          · simp at hlen2
          · rename_i y d
            simp only [Walk.edges_cons, List.mem_cons] at hmem_r
            let r' : G.Walk y u₂ := Walk.cons hyz r''
            have hsupp_nd : (u₁ :: r'.support).Nodup := hr.support_nodup
            have hu₁_not : u₁ ∉ r'.support := (List.nodup_cons.mp hsupp_nd).1
            have hr'_nd : r'.support.Nodup := (List.nodup_cons.mp hsupp_nd).2
            rcases hmem_r with hhead | hsecond | hmem_r''
            · simp only [Sym2.eq_iff] at hhead
              rcases hhead with ⟨_, hyu⟩ | ⟨hu₂y, _⟩
              · exact hu₁_not (hyu ▸ Walk.start_mem_support r')
              · exact (List.nodup_cons.mp hr'_nd).1 (hu₂y ▸ Walk.end_mem_support r'')
            · simp only [Sym2.eq_iff] at hsecond
              rcases hsecond with ⟨_, hu₁d⟩ | ⟨_, hu₁y⟩
              · exact hu₁_not (by simp [r', hu₁d])
              · exact hu₁_not (hu₁y ▸ Walk.start_mem_support r')
            · exact hu₁_not (by simp [r', Walk.snd_mem_support_of_mem_edges r'' hmem_r''])
        have hc_cyc : c.IsCycle :=
          { edges_nodup := List.nodup_cons.mpr ⟨hnot_in _ hq_path hq_len2, hq_path.edges_nodup⟩
            ne_nil := by simp [c]
            support_nodup := hq_path.support_nodup }
        exact hacyc b c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp haC).2.trans p.reachable⟩) hc_cyc
      · let p' : G.Walk a z := p.append (Walk.cons hbz Walk.nil)
        have hp' : p'.IsPath :=
          { support_nodup := by
              rw [Walk.support_append]
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_append,
                List.nodup_singleton, List.mem_singleton, true_and]
              exact ⟨hp.support_nodup, fun u hu v hv heq ↦ by subst hv; exact hz_supp (heq ▸ hu)⟩
            edges_nodup := by
              rw [Walk.edges_append]
              simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_append, List.nodup_cons,
                List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton,
                true_and]
              refine ⟨hp.edges_nodup, fun e he e₂ he₂ heq ↦ ?_⟩
              subst he₂
              rw [heq] at he
              exact hz_supp (Walk.snd_mem_support_of_mem_edges p he) }
        have hp'_len : p'.length < 2 * m + 1 := by
          have hle_card : p'.length < Fintype.card V := hp'.length_lt
          rw [Fintype.card_fin] at hle_card; omega
        have hmem' : p'.length ∈ Lset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hp'_len, a, z, p', haC, hp', rfl⟩
        have hle' := hM_max p'.length hmem'
        simp [p'] at hle'
    obtain ⟨u, huC, hu_deg⟩ := hex_leaf
    have := hreg u; omega
  obtain ⟨x₁, y₁, hx₁_reach, hx₁y₁, hdetour₁⟩ := hex_nonbridge
  obtain ⟨y₂, hwy₂⟩ := (G.degree_pos_iff_exists_adj w).mp (by rw [hreg w]; omega)
  have hdisj_comp : ∀ a b : V, G.Reachable v₀ a → G.Reachable w b → a ≠ b := by
    rintro a b ha hb rfl
    exact hnot_reach (ha.trans hb.symm)
  have hx₁w : x₁ ≠ w := hdisj_comp x₁ w hx₁_reach (Reachable.refl w)
  have hy₁y₂ : y₁ ≠ y₂ := hdisj_comp y₁ y₂ (hx₁_reach.trans hx₁y₁.reachable) hwy₂.reachable
  have hx₁y₂ : x₁ ≠ y₂ := hdisj_comp x₁ y₂ hx₁_reach hwy₂.reachable
  have hy₁w : y₁ ≠ w := hdisj_comp y₁ w (hx₁_reach.trans hx₁y₁.reachable) (Reachable.refl w)
  let G₀' := deleteEdge G x₁ y₁
  let G₁ := deleteEdge G₀' w y₂
  let G₂ := insertEdge G₁ x₁ w
  let G' := insertEdge G₂ y₁ y₂
  have hG₁_le_G : G₁ ≤ G := (deleteEdge_le _ _ _).trans (deleteEdge_le _ _ _)
  have hG₁_eg : (k : ℕ∞) ≤ G₁.egirth := le_trans heg (egirth_anti hG₁_le_G)
  have hdist_x₁w_G₁ : ((k - 1 : ℕ) : ℕ∞) ≤ G₁.edist x₁ w := by
    rw [edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨p, rfl⟩
    exfalso
    exact hnot_reach (hx₁_reach.trans (p.mapLe hG₁_le_G).reachable)
  have hG₂_eg : (k : ℕ∞) ≤ G₂.egirth := le_egirth_insertEdge G₁ hk hG₁_eg hdist_x₁w_G₁
  have hdist_y₁y₂_G₂ : ((k - 1 : ℕ) : ℕ∞) ≤ G₂.edist y₁ y₂ := by
    rw [edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨p, rfl⟩
    dsimp only
    have hpb : p.bypass.length ≤ p.length := by convert p.length_bypass_le_length
    rcases walk_insertEdge_split G₁ x₁ w p.bypass p.bypass_isPath.isTrail.edges_nodup with
      ⟨q, _, _⟩ | ⟨q₁, q₂, hlen⟩ | ⟨q₁, q₂, hlen⟩
    · exfalso
      exact hdisj_comp y₁ y₁ (hx₁_reach.trans hx₁y₁.reachable)
        (hwy₂.reachable.trans (q.mapLe hG₁_le_G).reachable.symm) rfl
    · have hq₁_ge : ((k - 1 : ℕ) : ℕ∞) ≤ G₁.edist y₁ x₁ := by
        have hdel := le_edist_deleteEdge G hk heg hx₁y₁
        rw [edist_comm] at hdel
        exact le_trans hdel (edist_anti fun _ _ h ↦ h.1)
      have hq₂_ge : ((k - 1 : ℕ) : ℕ∞) ≤ G₁.edist w y₂ :=
        le_trans (le_edist_deleteEdge G hk heg hwy₂)
          (edist_anti fun _ _ h ↦ ⟨h.1.1, h.2⟩)
      have h1 : k - 1 ≤ q₁.length := by exact_mod_cast le_trans hq₁_ge q₁.edist_le
      have h2 : k - 1 ≤ q₂.length := by exact_mod_cast le_trans hq₂_ge q₂.edist_le
      exact_mod_cast (show k - 1 ≤ p.length by omega)
    · exfalso
      exact hnot_reach (hx₁_reach.trans (hx₁y₁.reachable.trans (q₁.mapLe hG₁_le_G).reachable))
  have hG'_eg : (k : ℕ∞) ≤ G'.egirth := le_egirth_insertEdge G₂ hk hG₂_eg hdist_y₁y₂_G₂
  have hwy₂_G₀' : G₀'.Adj w y₂ := ⟨hwy₂, by
    simp only [ne_eq, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hx₁w rfl
    · exact hy₁w rfl⟩
  have hnot_x₁w₁ : ¬ G₁.Adj x₁ w := fun h ↦ hx₁w (by
    exfalso; exact hnot_reach (hx₁_reach.trans (hG₁_le_G h).reachable))
  have hnot_y₁y₂₂ : ¬ G₂.Adj y₁ y₂ := fun h ↦ by
    have h1 := le_trans hdist_y₁y₂_G₂ (by rw [edist_eq_one_iff_adj.mpr h])
    norm_cast at h1; omega
  have hG'_reg : G'.IsRegularOfDegree r := by
    intro u
    rw [degree_insertEdge G₂ y₁ y₂ u hy₁y₂ hnot_y₁y₂₂,
      degree_insertEdge G₁ x₁ w u hx₁w hnot_x₁w₁,
      degree_deleteEdge G₀' w y₂ u,
      degree_deleteEdge G x₁ y₁ u]
    simp only [hx₁y₁, hwy₂_G₀', true_and]
    rw [hreg u]
    by_cases hux₁ : u = x₁
    · simp [hux₁, hx₁w, hx₁y₂, hx₁y₁.ne]; omega
    · by_cases huy₁ : u = y₁
      · simp [huy₁, hy₁w, hy₁y₂, hx₁y₁.ne.symm]; omega
      · by_cases huw : u = w
        · simp [huw, hx₁w.symm, hy₁w.symm, hwy₂.ne]; omega
        · by_cases huy₂ : u = y₂
          · simp [huy₂, hx₁y₂.symm, hy₁y₂.symm, hwy₂.ne.symm]; omega
          · simp [hux₁, huy₁, huw, huy₂]
  have hadj_G' : ∀ a b : V, G.Adj a b → G'.Reachable a b := by
    intro a b hab
    have h1 : G'.Reachable x₁ y₁ := by
      obtain ⟨p⟩ := hdetour₁
      have hwalk_G' : ∀ {u₁ u₂ : V} (q : G₀'.Walk u₁ u₂), G.Reachable v₀ u₁ →
          G'.Reachable u₁ u₂ := by
        intro u₁ u₂ q
        induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons b₁ b₂ b₃ hb r ih =>
          intro hb1
          have hb1_G : G.Adj b₁ b₂ := hb.1
          have hnot_wy₂ : s(b₁, b₂) ≠ s(w, y₂) := by
            intro hew
            simp only [Sym2.eq_iff] at hew
            rcases hew with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hnot_reach hb1
            · exact hnot_reach (hb1.trans hwy₂.reachable.symm)
          exact (Adj.reachable (Or.inl (Or.inl ⟨hb, hnot_wy₂⟩))).trans
            (ih (hb1.trans hb1_G.reachable))
      exact hwalk_G' p hx₁_reach
    by_cases he1 : s(a, b) = s(x₁, y₁)
    · simp only [Sym2.eq_iff] at he1
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h1.symm
    · by_cases he2 : s(a, b) = s(w, y₂)
      · simp only [Sym2.eq_iff] at he2
        have hwx₁ : G'.Adj w x₁ := Or.inl (Or.inr ⟨hx₁w, Sym2.eq_swap⟩)
        have hy₁y₂' : G'.Adj y₁ y₂ := Or.inr ⟨hy₁y₂, rfl⟩
        have hwy₂' : G'.Reachable w y₂ := hwx₁.reachable.trans (h1.trans hy₁y₂'.reachable)
        rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwy₂'
        · exact hwy₂'.symm
      · exact Adj.reachable (Or.inl (Or.inl ⟨⟨hab, he1⟩, he2⟩))
  have hreach_G' : ∀ {a b : V}, G.Reachable a b → G'.Reachable a b := fun ⟨p⟩ ↦
    p.rec (Reachable.refl _) fun hu _ ih ↦ (hadj_G' _ _ hu).trans ih
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  let φ : G.ConnectedComponent → G'.ConnectedComponent :=
    Quot.lift G'.connectedComponentMk fun _ _ hab ↦ ConnectedComponent.eq.mpr (hreach_G' hab)
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨G.connectedComponentMk c.out, Quotient.out_eq (show Quotient G'.reachableSetoid from c)⟩
  have hφ_not_inj : ¬ Function.Injective φ := by
    intro hinj
    have hsame : φ (G.connectedComponentMk v₀) = φ (G.connectedComponentMk w) := by
      change G'.connectedComponentMk v₀ = G'.connectedComponentMk w
      rw [ConnectedComponent.eq]
      have h2 : G'.Adj x₁ w := Or.inl (Or.inr ⟨hx₁w, rfl⟩)
      exact (hreach_G' hx₁_reach).trans h2.reachable
    exact hnot_reach (ConnectedComponent.eq.mp (hinj hsame))
  have hcard_lt : Fintype.card G'.ConnectedComponent < Fintype.card G.ConnectedComponent :=
    Fintype.card_lt_of_surjective_not_injective φ hφ_surj hφ_not_inj
  exact Nat.not_lt_of_ge (hmin G' ⟨hG'_reg, hG'_eg⟩) hcard_lt

/-- **Connected Erdős–Sachs Theorem (`ℕ`-valued `girth` form)**: for all integers `r ≥ 2`,
`k ≥ 3`, and `N : ℕ`, there exist `n ≥ N` and a connected `r`-regular simple graph `G` on `Fin n`
with `k ≤ G.girth`. -/
theorem exists_connected_isRegularOfDegree_and_le_girth
    (r k N : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ k ≤ G.girth := by
  classical
  obtain ⟨n, hn, G, hdec, hconn, hreg, heg⟩ :=
    exists_connected_isRegularOfDegree_and_le_egirth r k N hr hk
  refine ⟨n, hn, G, hdec, hconn, hreg, ?_⟩
  have hne_top : G.egirth ≠ ⊤ := by
    intro htop
    have hacyc : G.IsAcyclic := egirth_eq_top.mp htop
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    have hedges := htree.card_edgeFinset
    rw [Fintype.card_fin] at hedges
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : Fin n, G.degree v = n * r := by
      calc ∑ v : Fin n, G.degree v = ∑ _v : Fin n, r :=
            Finset.sum_congr rfl fun v _ ↦ by convert hreg v
        _ = n * r := by simp
    have hpos_n : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact Fin.elim0 hconn.nonempty.some
    nlinarith
  have h1 : ((k : ℕ∞).toNat) ≤ G.egirth.toNat := ENat.toNat_le_toNat heg hne_top
  simpa [girth] using h1

/-- Concrete witness: `cycleGraph 4` is connected, `2`-regular, and has extended girth at least
`4` and finite girth at least `4`. -/
theorem connected_cycleGraph_four_isRegularOfDegree_and_four_le_girth :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsRegularOfDegree 2 ∧
      (4 : ℕ∞) ≤ (cycleGraph 4).egirth ∧ 4 ≤ (cycleGraph 4).girth := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hreg := cycleGraph_four_isRegularOfDegree_and_four_le_egirth.1
  have heg := cycleGraph_four_isRegularOfDegree_and_four_le_egirth.2
  have hne_top : (cycleGraph 4).egirth ≠ ⊤ := by
    intro htop
    have htree : (cycleGraph 4).IsTree := ⟨hconn, egirth_eq_top.mp htop⟩
    have hedges := htree.card_edgeFinset
    rw [Fintype.card_fin] at hedges
    have hsum := (cycleGraph 4).sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : Fin 4, (cycleGraph 4).degree v = 8 := by
      calc ∑ v : Fin 4, (cycleGraph 4).degree v = ∑ _v : Fin 4, 2 :=
            Finset.sum_congr rfl fun v _ ↦ by convert hreg v
        _ = 8 := by decide
    omega
  refine ⟨hconn, hreg, heg, ?_⟩
  have h1 : ((4 : ℕ∞).toNat) ≤ (cycleGraph 4).egirth.toNat := ENat.toNat_le_toNat heg hne_top
  simpa [girth] using h1

end MainTheorems

end SimpleGraph
