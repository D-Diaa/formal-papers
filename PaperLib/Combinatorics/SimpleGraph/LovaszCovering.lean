module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Sym.Sym2
import PaperLib.Combinatorics.SimpleGraph.LovaszCovering.PathCycleLists
import PaperLib.Combinatorics.SimpleGraph.LovaszCovering.HalfFlip

/-!
# Lovász's Path-Cycle Covering Theorem

This module proves **Lovász's (1968) Path-Cycle Decomposition Theorem** under standard Lean axioms:
every finite simple graph `G` on `V` decomposes into at most `⌊|V| / 2⌋` pairwise edge-disjoint
nonempty simple paths and simple cycles.

The proof combines:
1. **Even-neighbor star absorption** (`PaperLib.pathCycleDecomposition_of_delete_even_neighbors`
   from `PaperLib.Combinatorics.SimpleGraph.LovaszCovering.HalfFlip`), proved via simultaneous
   half-flipping along disjoint orbits of a partial injection.
2. **All-odd path decomposition** (`PaperLib.exists_pathDecomposition_of_odd_degree`): every finite
   simple graph in which every vertex has odd degree decomposes into `|V| / 2` pairwise
   edge-disjoint nonempty simple paths (proved via path peeling, Pósa rotation, and single-edge
   half-flipping).
3. **Lovász's covering theorem** (`PaperLib.exists_pathCycleDecomposition_half_card`): strong
   induction on `|E(G)|` combining (1) and (2).

## References

- L. Lovász, *On covering of graphs*, in *Theory of Graphs (Proc. Colloq., Tihany, 1966)*,
  Academic Press, New York, 1968, pp. 231–236 (Theorem 1).
-/

public section

namespace PaperLib

open SimpleGraph LovaszCovering

section AllOddPathDecomposition

variable {V : Type*}

/-- If every vertex of a finite simple graph has odd degree, the number of vertices is even. -/
private lemma card_even_of_all_odd [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  choose k hk using hodd
  have h1 : ∑ v : V, G.degree v = 2 * (∑ v : V, k v) + Fintype.card V := by
    calc ∑ v : V, G.degree v
        = ∑ v : V, (2 * k v + 1) := Finset.sum_congr rfl (fun v _ ↦ hk v)
      _ = (∑ v : V, 2 * k v) + ∑ _v : V, 1 := Finset.sum_add_distrib
      _ = 2 * (∑ v : V, k v) + Fintype.card V := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  refine ⟨G.edgeFinset.card - ∑ v : V, k v, ?_⟩
  omega

/-- Handshaking on a connected component: if `u` has odd degree in a finite simple graph `H`, then
there exists another vertex `v ≠ u` reachable from `u` in `H` that also has odd degree. -/
private lemma exists_distinct_odd_reachable [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {u : V} (hu : Odd (H.degree u)) :
    ∃ v : V, v ≠ u ∧ H.Reachable u v ∧ Odd (H.degree v) := by
  classical
  let C : Set V := {w : V | H.Reachable u w}
  let HC : SimpleGraph C := H.induce C
  have hdeg_eq : ∀ w : C, HC.degree w = H.degree w.1 := by
    intro w
    rw [← HC.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (z : C) _ ↦ z.1) ?_ ?_ ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ h
      exact Subtype.ext h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      have hzC : z ∈ C := w.2.trans hz.reachable
      exact ⟨⟨z, hzC⟩, (SimpleGraph.mem_neighborFinset HC w ⟨z, hzC⟩).mpr hz, rfl⟩
  have hsum := HC.sum_degrees_eq_twice_card_edges
  by_contra hall
  push Not at hall
  have hev_other : ∀ w : C, w ≠ ⟨u, SimpleGraph.Reachable.refl u⟩ → Even (HC.degree w) := by
    intro w hne
    rw [hdeg_eq w]
    have hne' : w.1 ≠ u := fun h ↦ hne (Subtype.ext h)
    exact hall w.1 hne' w.2
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset C) (fun w ↦ HC.degree w)
    (Finset.mem_univ ⟨u, SimpleGraph.Reachable.refl u⟩)
  have hev_rest : Even (∑ w ∈ (Finset.univ : Finset C).erase ⟨u, SimpleGraph.Reachable.refl u⟩,
      HC.degree w) := by
    have h1 : ∀ w ∈ (Finset.univ : Finset C).erase ⟨u, SimpleGraph.Reachable.refl u⟩,
        ∃ t, HC.degree w = t + t := by
      intro w hw
      exact hev_other w (Finset.ne_of_mem_erase hw)
    choose t ht using fun w
      (hw : w ∈ (Finset.univ : Finset C).erase ⟨u, SimpleGraph.Reachable.refl u⟩) ↦ h1 w hw
    refine ⟨∑ w ∈ (Finset.univ : Finset C).erase ⟨u, SimpleGraph.Reachable.refl u⟩,
      if hw : w ∈ (Finset.univ : Finset C).erase ⟨u, SimpleGraph.Reachable.refl u⟩ then
        t w hw else 0, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [hw, ↓reduceDIte]
    exact ht w hw
  have huC : Odd (HC.degree ⟨u, SimpleGraph.Reachable.refl u⟩) := by
    rw [hdeg_eq]; exact hu
  obtain ⟨a, ha⟩ := huC
  obtain ⟨b, hb⟩ := hev_rest
  omega

/-- Extract a nonempty `ListPath H` with endpoints `u` and `v` from `H.Reachable u v` (`u ≠ v`). -/
private lemma exists_listPath_of_reachable {H : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hr : H.Reachable u v) :
    ∃ p : ListPath H, p.head = u ∧ p.last = v := by
  classical
  obtain ⟨w⟩ := hr
  let q := w.toPath
  have hne_edges : (q.1 : H.Walk u v).edgeSet.Nonempty := by
    cases hq : (q.1 : H.Walk u v) with
    | nil => exact absurd rfl hne
    | @cons _ b _ hadj rest =>
      exact ⟨s(u, b), by simp [Walk.edgeSet]⟩
  exact ⟨ofPathWalk q.1 q.2 hne_edges, ofPathWalk_head q.1 q.2 hne_edges,
    ofPathWalk_last q.1 q.2 hne_edges⟩

/-- Path peeling in an all-odd graph: there exist `Fintype.card V / 2` pairwise edge-disjoint
nonempty simple paths whose endpoints partition `V` (every vertex has endpoint multiplicity `1`). -/
private lemma exists_initial_type0 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ P : Fin (Fintype.card V / 2) → ListPath G,
      Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) ∧
      ∀ v : V, ∑ i : Fin (Fintype.card V / 2), ListPart.endAt (.inl (P i)) v = 1 := by
  classical
  let m := Fintype.card V / 2
  have hcard : 2 * m = Fintype.card V := by
    obtain ⟨t, ht⟩ := card_even_of_all_odd G hodd
    omega
  have hpeel : ∀ r : ℕ, r ≤ m →
      ∃ P : Fin r → ListPath G,
        Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) ∧
        (∀ v : V, ∑ i : Fin r, ListPart.endAt (.inl (P i)) v ≤ 1) ∧
        ∑ v : V, ∑ i : Fin r, ListPart.endAt (.inl (P i)) v = 2 * r := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨P, hdisj, hle1, hsum⟩ := ih (by omega)
      -- Since ∑ v, endAt v = 2 * r < 2 * m = |V|, some vertex u has endAt u = 0.
      have hex_u : ∃ u : V, ∑ i : Fin r, ListPart.endAt (.inl (P i)) u = 0 := by
        by_contra hall
        push Not at hall
        have hge : Fintype.card V ≤ ∑ v : V, ∑ i : Fin r, ListPart.endAt (.inl (P i)) v := by
          calc Fintype.card V = ∑ _v : V, 1 := by simp
            _ ≤ ∑ v : V, ∑ i : Fin r, ListPart.endAt (.inl (P i)) v :=
              Finset.sum_le_sum fun v _ ↦ Nat.pos_of_ne_zero (hall v)
        omega
      obtain ⟨u, hu0⟩ := hex_u
      let parts : Fin r → ListPart G := fun i ↦ .inl (P i)
      let H := G.deleteEdges (⋃ i : Fin r, (parts i).edgeSet)
      have hodd_H : ∀ v : V, (∑ i : Fin r, (parts i).endAt v = 0) ↔ Odd (H.degree v) := by
        intro v
        have hpar := degree_add_endCount G parts hdisj v
        dsimp only at hpar
        have hdeg_eq : ∀ (inst₁ : Fintype (H.neighborSet v))
            (inst₂ : Fintype ((G.deleteEdges (⋃ i, (parts i).edgeSet)).neighborSet v)),
            @SimpleGraph.degree V H v inst₁ =
              @SimpleGraph.degree V (G.deleteEdges (⋃ i, (parts i).edgeSet)) v inst₂ := by
          intro _ _; congr 1; exact Subsingleton.elim _ _
        rw [← hdeg_eq inferInstance _] at hpar
        have hv_odd := hodd v
        have hv_le1 : ∑ i : Fin r, (parts i).endAt v ≤ 1 := hle1 v
        constructor
        · intro h0
          rw [h0, add_zero] at hpar
          obtain ⟨a, ha⟩ := hv_odd
          exact ⟨a - ∑ i, (if v ∈ (parts i).verts then 1 else 0), by omega⟩
        · intro hHodd
          obtain ⟨a, ha⟩ := hv_odd
          obtain ⟨b, hb⟩ := hHodd
          omega
      have hu_odd : Odd (H.degree u) := (hodd_H u).mp hu0
      obtain ⟨v, hvu, hreach, hv_odd⟩ := exists_distinct_odd_reachable H hu_odd
      have hv0 : ∑ i : Fin r, (parts i).endAt v = 0 := (hodd_H v).mpr hv_odd
      obtain ⟨qH, hqH_head, hqH_last⟩ := exists_listPath_of_reachable hvu.symm hreach
      let q : ListPath G := qH.mapLe (SimpleGraph.deleteEdges_le _)
      have hq_head : q.head = u := hqH_head
      have hq_last : q.last = v := hqH_last
      have hq_disj : ∀ i : Fin r, Disjoint (P i).edgeSet q.edgeSet := by
        intro i
        rw [Set.disjoint_left]
        intro e hei heq
        have heH : e ∈ H.edgeSet := pathEdges_subset_edgeSet qH.chain heq
        rw [SimpleGraph.edgeSet_deleteEdges] at heH
        exact heH.2 (Set.mem_iUnion.mpr ⟨i, hei⟩)
      let P' : Fin (r + 1) → ListPath G := Fin.snoc P q
      refine ⟨P', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          simpa [P', Fin.snoc_last, Fin.snoc_castSucc] using (hq_disj j').symm
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
          · simpa [P', Fin.snoc_last, Fin.snoc_castSucc] using hq_disj i'
          · have hij'' : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
            simpa [P', Fin.snoc_castSucc] using hdisj hij''
      · intro w
        rw [Fin.sum_univ_castSucc]
        simp only [P', Fin.snoc_castSucc, Fin.snoc_last]
        have hq_end : ListPart.endAt (.inl q) w =
            (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
          simp [ListPart.endAt, hq_head, hq_last]
        rw [hq_end]
        by_cases hwu : w = u
        · subst hwu
          have h0 : ∑ i : Fin r, ListPart.endAt (.inl (P i)) w = 0 := hu0
          simp only [h0, hvu.symm, ↓reduceIte]; omega
        · by_cases hwv : w = v
          · subst hwv
            have h0 : ∑ i : Fin r, ListPart.endAt (.inl (P i)) w = 0 := hv0
            simp only [h0, hvu, ↓reduceIte]; omega
          · have h1 := hle1 w
            simp only [hwu, hwv, ↓reduceIte]; omega
      · have hsplit : ∀ w : V,
            ∑ i : Fin (r + 1), ListPart.endAt (.inl (P' i)) w =
              (∑ i : Fin r, ListPart.endAt (.inl (P i)) w) +
                ((if w = u then 1 else 0) + (if w = v then 1 else 0)) := by
          intro w
          rw [Fin.sum_univ_castSucc]
          simp [P', Fin.snoc_castSucc, Fin.snoc_last, ListPart.endAt, hq_head, hq_last]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, hsum, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        omega
  obtain ⟨P, hdisj, hle1, hsum⟩ := hpeel m le_rfl
  refine ⟨P, hdisj, ?_⟩
  intro v
  change ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 1
  by_contra hne1
  have hlt : ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 0 := by
    have := hle1 v; omega
  have htot : ∑ w : V, ∑ i : Fin m, ListPart.endAt (.inl (P i)) w < Fintype.card V := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset V)
      (fun w ↦ ∑ i : Fin m, ListPart.endAt (.inl (P i)) w) (Finset.mem_univ v)
    have hrest : ∑ w ∈ (Finset.univ : Finset V).erase v,
        ∑ i : Fin m, ListPart.endAt (.inl (P i)) w ≤ Fintype.card V - 1 := by
      calc ∑ w ∈ (Finset.univ : Finset V).erase v,
            ∑ i : Fin m, ListPart.endAt (.inl (P i)) w
          ≤ ∑ _w ∈ (Finset.univ : Finset V).erase v, 1 := Finset.sum_le_sum fun w _ ↦ hle1 w
        _ = ((Finset.univ : Finset V).erase v).card := by simp
        _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  omega

/-- Pósa rotation of a simple path `p` with `p.head = x`, given a vertex `y ∈ p.verts` adjacent to
`x` in `G` with `s(x, y) ∉ p.edges`: reversing the prefix of `p` before `y` replaces an edge
`s(z, y) ∈ p.edges` by `s(x, y)` and moves the head endpoint from `x` to `z ≠ x, p.last`. -/
private lemma posa_rotate {G : SimpleGraph V} (p : ListPath G) {y : V}
    (hy_mem : y ∈ p.verts) (hadj : G.Adj p.head y) (hnot : s(p.head, y) ∉ p.edges) :
    ∃ (p' : ListPath G) (z : V),
      z ≠ p.head ∧ z ≠ p.last ∧ s(z, y) ∈ p.edgeSet ∧ s(z, y) ≠ s(p.head, y) ∧
      p'.head = z ∧ p'.last = p.last ∧
      p'.edgeSet = insert s(p.head, y) (p.edgeSet \ {s(z, y)}) := by
  classical
  have hy_ne_head : y ≠ p.head := (G.ne_of_adj hadj).symm
  obtain ⟨a, b, hab⟩ := List.append_of_mem hy_mem
  have ha_ne : a ≠ [] := by
    intro h0
    have hhd : p.head = y := by
      simp [ListPath.head, hab, h0]
    exact hy_ne_head hhd.symm
  have ha_head : a.head ha_ne = p.head := by
    have h1 : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := by rintro _ _ _ _ rfl; rfl
    rw [ListPath.head, h1 p.ne_nil (List.append_ne_nil_of_left_ne_nil ha_ne _) hab,
      List.head_append_of_ne_nil ha_ne]
  let z : V := a.getLast ha_ne
  have hnd_p : (a ++ y :: b).Nodup := hab ▸ p.nodup
  have hnd_a : a.Nodup := (List.nodup_append.mp hnd_p).1
  have hnd_yb : (y :: b).Nodup := (List.nodup_append.mp hnd_p).2.1
  have hdisj_ayb : ∀ u ∈ a, ∀ w ∈ y :: b, u ≠ w := (List.nodup_append.mp hnd_p).2.2
  have hch_p : (a ++ y :: b).IsChain G.Adj := hab ▸ p.chain
  have hch_ay : (a ++ [y]).IsChain G.Adj := (isChain_append_cons.mp hch_p).1
  have hch_yb : (y :: b).IsChain G.Adj := (isChain_append_cons.mp hch_p).2
  have hch_a : a.IsChain G.Adj := ((isChain_append_singleton ha_ne).mp hch_ay).1
  have hzy_in_p : s(z, y) ∈ p.edgeSet := by
    change s(z, y) ∈ pathEdges p.verts
    rw [hab, pathEdges_append_cons, pathEdges_append_singleton a ha_ne y]
    simp [z]
  have hz_ne_head : z ≠ p.head := by
    intro hzh
    have ha_len1 : a.length = 1 := by
      cases ha' : a with
      | nil => exact absurd ha' ha_ne
      | cons c t =>
        cases t with
        | nil => rfl
        | cons d r =>
          exfalso
          have hnd_ct : (c :: d :: r).Nodup := ha' ▸ hnd_a
          have hc : c = p.head := by simpa [ha'] using ha_head
          have hz_mem : z ∈ d :: r := by
            have : z = (d :: r).getLast (List.cons_ne_nil d r) := by
              simp [z, ha', List.getLast_cons]
            rw [this]
            exact List.getLast_mem _
          exact (List.nodup_cons.mp hnd_ct).1 (hc.trans hzh.symm ▸ hz_mem)
    exact hnot (hzh ▸ hzy_in_p)
  have hz_ne_last : z ≠ p.last := by
    have hlast_eq : p.last = (y :: b).getLast (List.cons_ne_nil y b) := by
      have h1 : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
          l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by rintro _ _ _ _ rfl; rfl
      rw [ListPath.last, h1 p.ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y b)) hab,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil y b)]
    rw [hlast_eq]
    exact hdisj_ayb z (List.getLast_mem ha_ne) _ (List.getLast_mem _)
  have hzy_ne_xy : s(z, y) ≠ s(p.head, y) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hz_ne_head h1
    · exact hdisj_ayb z (List.getLast_mem ha_ne) y (List.mem_cons_self ..) h1
  have harev_ne : a.reverse ≠ [] := by simpa using ha_ne
  let p' : ListPath G :=
    { verts := a.reverse ++ y :: b
      nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_reverse.mpr hnd_a, hnd_yb, fun u hu w hw ↦ ?_⟩
        exact hdisj_ayb u (List.mem_reverse.mp hu) w hw
      two_le_length := by
        have hlen := p.two_le_length
        rw [hab] at hlen
        simp only [List.length_append, List.length_reverse] at hlen ⊢
        exact hlen
      chain := by
        rw [isChain_append_cons]
        refine ⟨(isChain_append_singleton harev_ne).mpr ?_, hch_yb⟩
        refine ⟨isChain_reverse_symm (fun _ _ h ↦ h.symm) hch_a, ?_⟩
        have hlast_rev : a.reverse.getLast harev_ne = p.head := by
          simpa using ha_head
        rwa [hlast_rev] }
  refine ⟨p', z, hz_ne_head, hz_ne_last, hzy_in_p, hzy_ne_xy, ?_, ?_, ?_⟩
  · change (a.reverse ++ y :: b).head _ = z
    rw [List.head_append_of_ne_nil harev_ne]
    simp [z]
  · have h1 : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by rintro _ _ _ _ rfl; rfl
    change (a.reverse ++ y :: b).getLast _ = p.verts.getLast p.ne_nil
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y b),
      h1 p.ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y b)) hab,
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil y b)]
  · ext e
    have hp_e : e ∈ p.edgeSet ↔
        e ∈ pathEdges a ∨ e = s(z, y) ∨ e ∈ pathEdges (y :: b) := by
      change e ∈ pathEdges p.verts ↔ _
      rw [hab, pathEdges_append_cons, pathEdges_append_singleton a ha_ne y]
      simp [z]
    have hp'_e : e ∈ p'.edgeSet ↔
        e ∈ pathEdges a ∨ e = s(p.head, y) ∨ e ∈ pathEdges (y :: b) := by
      change e ∈ pathEdges (a.reverse ++ y :: b) ↔ _
      rw [pathEdges_append_cons, pathEdges_append_singleton a.reverse harev_ne y]
      have hlast_rev : a.reverse.getLast harev_ne = p.head := by simpa using ha_head
      rw [hlast_rev, pathEdges_reverse]
      simp
    have hzy_not_a : s(z, y) ∉ pathEdges a := by
      intro hm
      exact hdisj_ayb y (mem_of_mem_pathEdges hm (Sym2.mem_iff.mpr (Or.inr rfl))) y
        (List.mem_cons_self ..) rfl
    have hzy_not_yb : s(z, y) ∉ pathEdges (y :: b) := by
      intro hm
      exact hdisj_ayb z (List.getLast_mem ha_ne) z
        (mem_of_mem_pathEdges hm (Sym2.mem_iff.mpr (Or.inl rfl))) rfl
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hp_e, hp'_e]
    constructor
    · rintro (ha | rfl | hyb)
      · exact Or.inr ⟨Or.inl ha, fun h ↦ hzy_not_a (h ▸ ha)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr hyb), fun h ↦ hzy_not_yb (h ▸ hyb)⟩
    · rintro (rfl | ⟨ha | hzy | hyb, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ha
      · exact absurd hzy hne
      · exact Or.inr (Or.inr hyb)

/-- **All-odd path decomposition (Lovász 1968)**: every finite simple graph `G` in which every
vertex has odd degree decomposes into `Fintype.card V / 2` pairwise edge-disjoint nonempty simple
paths. -/
theorem exists_pathDecomposition_of_odd_degree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ S : Fin (Fintype.card V / 2) → Set (Sym2 V),
      (∀ i, (S i).Nonempty ∧ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S i) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ i, S i) = G.edgeSet := by
  classical
  let m := Fintype.card V / 2
  -- A valid state (Type 0 or Type 1) of m pairwise edge-disjoint paths in G.
  let isType0 (P : Fin m → ListPath G) : Prop :=
    ∀ v : V, ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 1
  let isType1 (P : Fin m → ListPath G) : Prop :=
    ∃ x z : V, x ≠ z ∧
      ∑ i : Fin m, ListPart.endAt (.inl (P i)) x = 0 ∧
      ∑ i : Fin m, ListPart.endAt (.inl (P i)) z = 2 ∧
      ∀ v : V, v ≠ x → v ≠ z → ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 1
  let uncov (P : Fin m → ListPath G) : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e ↦ ∀ i : Fin m, e ∉ (P i).edgeSet)
  let valid (n : ℕ) : Prop :=
    ∃ P : Fin m → ListPath G,
      Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (isType0 P ∨ isType1 P) ∧
      (uncov P).card = n
  -- Step 1: Type 1 state always drops (uncov P).card by 1 via single-edge simultaneous half-flip!
  have htype1_drop : ∀ (P : Fin m → ListPath G),
      Pairwise (fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) →
      isType1 P →
      ∃ P' : Fin m → ListPath G,
        Pairwise (fun i j ↦ Disjoint (P' i).edgeSet (P' j).edgeSet) ∧
        (isType0 P' ∨ isType1 P') ∧
        (uncov P').card < (uncov P).card := by
    intro P hdisj ⟨x, z, hxz, hx0, hz2, hother⟩
    let parts : Fin m → ListPart G := fun i ↦ .inl (P i)
    -- Uncovered degree at x is odd, hence ≥ 1.
    have hex_y : ∃ y : V, G.Adj x y ∧ ∀ i : Fin m, s(x, y) ∉ (P i).edgeSet := by
      have hpar := degree_add_endCount G parts hdisj x
      dsimp only at hpar
      have hx0' : ∑ i : Fin m, (parts i).endAt x = 0 := hx0
      rw [hx0', add_zero] at hpar
      have hdeg_eq : ∀ (inst₁ inst₂ :
          Fintype ((G.deleteEdges (⋃ i, (parts i).edgeSet)).neighborSet x)),
          @SimpleGraph.degree V (G.deleteEdges (⋃ i, (parts i).edgeSet)) x inst₁ =
            @SimpleGraph.degree V (G.deleteEdges (⋃ i, (parts i).edgeSet)) x inst₂ := by
        intro _ _; congr 1; exact Subsingleton.elim _ _
      rw [hdeg_eq _ (Fintype.ofFinite _)] at hpar
      have hH_pos : 0 < @SimpleGraph.degree V (G.deleteEdges (⋃ i, (parts i).edgeSet)) x
          (Fintype.ofFinite _) := by
        obtain ⟨a, ha⟩ := hodd x
        omega
      rw [← @SimpleGraph.card_neighborFinset_eq_degree V _ x (Fintype.ofFinite _),
        Finset.card_pos] at hH_pos
      obtain ⟨y, hy⟩ := hH_pos
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hy
      refine ⟨y, hy.1, fun i hi ↦ hy.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
    obtain ⟨y, hxy, hy_uncov⟩ := hex_y
    have hyx : y ≠ x := (G.ne_of_adj hxy).symm
    -- Apply single-edge simultaneous_half_flip at x with A = {y}.
    obtain ⟨flipped, term, inSrc, inTgt, hflip_disj, hflip_untouched, hflip_paths, hterm_prop, _,
      hterm_not_int, hnonx, hx_cov, hA_disj_tgt, hterm_disj_src, htele, hend_flip⟩ :=
      simultaneous_half_flip (le_rfl : G ≤ G) x parts hdisj (A := {y})
        (fun u hu ↦ by rw [Set.mem_singleton_iff] at hu; exact hu ▸ hxy)
        (fun u hu i ↦ by rw [Set.mem_singleton_iff] at hu; exact hu ▸ hy_uncov i)
    let w : V := term y (Set.mem_singleton y)
    have hw_ne_x : w ≠ x := (hterm_prop y (Set.mem_singleton y)).1
    have hxw_adj : G.Adj x w := (hterm_prop y (Set.mem_singleton y)).2.1
    -- Since w ≠ x, endAt_P w ≥ 1, so w is an endpoint of some path P i₀ (which cannot contain x
    -- internally by hterm_not_int, and cannot have x as an endpoint by hx0, so x ∉ (P i₀).verts!).
    have hw_pos : 0 < ∑ i : Fin m, (parts i).endAt w := by
      by_cases hwz : w = z
      · rw [hwz, hz2]; omega
      · rw [hother w hw_ne_x hwz]; omega
    obtain ⟨i₀, _, hi₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hw_pos)
    have hni₀ : ¬isInternal (P i₀) x := by
      intro hint
      have ⟨h1, h2⟩ := hterm_not_int y (Set.mem_singleton y) i₀ (P i₀) rfl hint
      have h1' : w ≠ (P i₀).head := h1
      have h2' : w ≠ (P i₀).last := h2
      simp [parts, ListPart.endAt, h1', h2'] at hi₀_pos
    have hx_not_mem : x ∉ (P i₀).verts := by
      have hx_end0 : (parts i₀).endAt x = 0 := by
        have hx0' : ∑ i : Fin m, (parts i).endAt x = 0 := hx0
        have hle := Finset.single_le_sum (f := fun i : Fin m ↦ (parts i).endAt x)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hxH : x ≠ (P i₀).head := by
        intro h; simp [parts, ListPart.endAt, h] at hx_end0
      have hxL : x ≠ (P i₀).last := by
        intro h; simp [parts, ListPart.endAt, h] at hx_end0
      intro hmem
      exact hni₀ ⟨hmem, hxH, hxL⟩
    have hw_end : w = (P i₀).head ∨ w = (P i₀).last := by
      by_contra hne
      push Not at hne
      simp [parts, ListPart.endAt, hne.1, hne.2] at hi₀_pos
    have hfl_i₀ : flipped i₀ = .inl (P i₀) := by
      have := hflip_untouched i₀ (fun p hp ↦ (Sum.inl.inj hp) ▸ hni₀)
      rw [this]
      rfl
    -- Extract ListPath for every flipped i and attach s(x, w) to flipped i₀.
    choose flP hflP using fun i : Fin m ↦ hflip_paths i (P i) rfl
    have hflP_i₀ : flP i₀ = P i₀ := Sum.inl.inj ((hflP i₀).symm.trans hfl_i₀)
    have hq₀_ex : ∃ q₀ : ListPath G,
        q₀.edgeSet = insert s(x, w) (P i₀).edgeSet ∧
        ∀ v : V, ListPart.endAt (.inl q₀) v + (if v = w then 1 else 0) =
          ListPart.endAt (.inl (P i₀)) v + (if v = x then 1 else 0) := by
      rcases hw_end with hwh | hwl
      · let q₀ := (P i₀).prepend x hx_not_mem (hwh ▸ hxw_adj)
        refine ⟨q₀, by rw [ListPath.prepend_edgeSet, hwh], fun v ↦ ?_⟩
        simp only [ListPart.endAt, q₀, ListPath.prepend_head, ListPath.prepend_last, ← hwh]
        by_cases h1 : v = x <;> by_cases h2 : v = w <;> simp [h1, h2] <;> omega
      · let q₀ := (P i₀).appendVert x hx_not_mem (hwl ▸ hxw_adj.symm)
        refine ⟨q₀, by rw [ListPath.appendVert_edgeSet, hwl], fun v ↦ ?_⟩
        simp only [ListPart.endAt, q₀, ListPath.appendVert_head, ListPath.appendVert_last, ← hwl]
        by_cases h1 : v = x <;> by_cases h2 : v = w <;> simp [h1, h2] <;> omega
    obtain ⟨q₀, hq₀_edges, hq₀_end⟩ := hq₀_ex
    let P' : Fin m → ListPath G := Function.update flP i₀ q₀
    have hP'_edges : ∀ i : Fin m,
        (P' i).edgeSet = if i = i₀ then insert s(x, w) (flipped i₀).edgeSet
          else (flipped i).edgeSet := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [P', Function.update_self, ↓reduceIte, hq₀_edges, hfl_i₀]
        rfl
      · simp only [P', Function.update_of_ne hi, hi, ↓reduceIte]
        have := hflP i
        rw [this]; rfl
    have hP'_disj : Pairwise (fun i j ↦ Disjoint (P' i).edgeSet (P' j).edgeSet) := by
      intro i j hij
      rw [hP'_edges i, hP'_edges j, Set.disjoint_left]
      have hxw_not_fl : ∀ a : Fin m, s(x, w) ∉ (flipped a).edgeSet := by
        intro a ha
        exact ((hx_cov w).mp ⟨a, ha⟩).2 ⟨y, Set.mem_singleton y, rfl⟩
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · subst hi
        simp only [↓reduceIte, hj]
        rintro e (rfl | hei) hej
        · exact hxw_not_fl j hej
        · exact Set.disjoint_left.mp (hflip_disj hij) hei hej
      · subst hj
        simp only [hi, ↓reduceIte]
        rintro e hei (rfl | hej)
        · exact hxw_not_fl i hei
        · exact Set.disjoint_left.mp (hflip_disj hij) hei hej
      · simp only [hi, hj, ↓reduceIte]
        exact Set.disjoint_left.mp (hflip_disj hij)
    -- Endpoint accounting: endAt_P'(v) + [v = y] = endAt_P(v) + [v = x]
    have hP'_end : ∀ v : V,
        (∑ i : Fin m, ListPart.endAt (.inl (P' i)) v) + (if v = y then 1 else 0) =
          (∑ i : Fin m, (parts i).endAt v) + (if v = x then 1 else 0) := by
      intro v
      have htele_eq : (if v = y then 1 else 0) + (if v ∈ inTgt then 1 else 0) =
          (if v = w then 1 else 0) + (if v ∈ inSrc then 1 else 0) := by
        have h1 : v ∈ ({y} : Set V) ↔ v = y := Set.mem_singleton_iff
        have h2 : (∃ u, ∃ (_ : u ∈ ({y} : Set V)), v = term u ‹_›) ↔ v = w :=
          ⟨fun ⟨u, hu, hv⟩ ↦ by cases Set.mem_singleton_iff.mp hu; exact hv,
           fun hv ↦ ⟨y, Set.mem_singleton y, hv⟩⟩
        have hnot1 : v = y → v ∉ inTgt := fun hv ↦ hA_disj_tgt v (h1.mpr hv)
        have hnot2 : v = w → v ∉ inSrc := fun hv ↦ hterm_disj_src v (h2.mpr hv)
        have hiff := htele v
        rw [h1, h2] at hiff
        by_cases hvy : v = y <;> by_cases hvw : v = w
        · have h1' := hnot1 hvy; have h2' := hnot2 hvw; have hyw : y = w := hvy.symm.trans hvw
          simp only [h1', h2', ↓reduceIte]; simp [hvy, hyw]
        · have h1' := hnot1 hvy
          have h2' : v ∈ inSrc := (hiff.mp (Or.inl hvy)).resolve_left hvw
          have hyw : y ≠ w := fun h ↦ hvw (hvy.trans h)
          simp only [h1', h2', ↓reduceIte]; simp [hvy, hyw]
        · have h2' := hnot2 hvw
          have h1' : v ∈ inTgt := (hiff.mpr (Or.inl hvw)).resolve_left hvy
          have hwy : w ≠ y := fun h ↦ hvy (hvw.trans h)
          simp only [h1', h2', ↓reduceIte]; simp [hvw, hwy]
        · have hst : v ∈ inTgt ↔ v ∈ inSrc :=
            ⟨fun ht ↦ (hiff.mp (Or.inr ht)).resolve_left hvw,
             fun hs ↦ (hiff.mpr (Or.inr hs)).resolve_left hvy⟩
          simp [hvy, hvw, hst]
      have hfl_sum : ∑ i : Fin m, ListPart.endAt (.inl (flP i)) v =
          ∑ i : Fin m, (flipped i).endAt v :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hflP i]
      have hupd : (∑ i : Fin m, ListPart.endAt (.inl (P' i)) v) + (if v = w then 1 else 0) =
          (∑ i : Fin m, (flipped i).endAt v) + (if v = x then 1 else 0) := by
        rw [← hfl_sum]
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun i ↦ ListPart.endAt (.inl (P' i)) v) (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun i ↦ ListPart.endAt (.inl (flP i)) v) (Finset.mem_univ i₀)
        have hrest : ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
              ListPart.endAt (.inl (P' i)) v =
            ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
              ListPart.endAt (.inl (flP i)) v :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [P', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hself : ListPart.endAt (.inl (P' i₀)) v = ListPart.endAt (.inl q₀) v := by
          simp [P']
        have hq := hq₀_end v
        rw [← hflP_i₀] at hq
        omega
      have hfl_eq := hend_flip v
      omega
    -- P' is Type 0 (if y = z) or Type 1 (if y ≠ z, with x' = y and z' = z).
    have hP'_type : isType0 P' ∨ isType1 P' := by
      by_cases hyz : y = z
      · left
        intro v
        have h := hP'_end v
        by_cases hvx : v = x
        · subst hvx; rw [hx0] at h; simp only [hyx.symm, ↓reduceIte] at h; omega
        · by_cases hvz : v = z
          · subst hvz; rw [hz2] at h; simp only [hyz, hxz.symm, ↓reduceIte] at h; omega
          · rw [hother v hvx hvz] at h; simp only [hvx, hyz ▸ hvz, ↓reduceIte] at h; omega
      · right
        refine ⟨y, z, hyz, ?_, ?_, ?_⟩
        · have h := hP'_end y
          rw [hother y hyx hyz] at h; simp only [hyx, ↓reduceIte] at h; omega
        · have h := hP'_end z
          rw [hz2] at h; simp only [hxz.symm, Ne.symm hyz, ↓reduceIte] at h; omega
        · intro v hvy hvz
          have h := hP'_end v
          by_cases hvx : v = x
          · subst hvx; rw [hx0] at h; simp only [hvy, ↓reduceIte] at h; omega
          · rw [hother v hvx hvz] at h; simp only [hvx, hvy, ↓reduceIte] at h; omega
    -- Uncovered edge set shrinks by deleting s(x, y): uncov P' = (uncov P).erase s(x, y).
    have huncov_eq : uncov P' = (uncov P).erase s(x, y) := by
      ext e
      simp only [uncov, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      have hcov_iff : (∃ i : Fin m, e ∈ (P' i).edgeSet) ↔
          e = s(x, y) ∨ ∃ i : Fin m, e ∈ (P i).edgeSet := by
        by_cases hxe : x ∈ e
        · obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hxe
          constructor
          · rintro ⟨i, hi⟩
            rw [hP'_edges i] at hi
            by_cases hii₀ : i = i₀
            · subst hii₀
              simp only [↓reduceIte] at hi
              rcases hi with heq | hi
              · have hvw : v = w := Sym2.congr_right.mp heq
                subst hvw
                rcases (hterm_prop y (Set.mem_singleton y)).2.2 with hwA | ⟨j, hj⟩
                · left; exact congrArg (s(x, ·)) (Set.mem_singleton_iff.mp hwA)
                · exact Or.inr ⟨j, hj⟩
              · obtain ⟨h1 | h2, _⟩ := (hx_cov v).mp ⟨i, hi⟩
                · exact Or.inr h1
                · left; rw [Set.mem_singleton_iff.mp h2]
            · simp only [hii₀, ↓reduceIte] at hi
              obtain ⟨h1 | h2, _⟩ := (hx_cov v).mp ⟨i, hi⟩
              · exact Or.inr h1
              · left; rw [Set.mem_singleton_iff.mp h2]
          · rintro (heq | ⟨i, hi⟩)
            · have hvy : v = y := Sym2.congr_right.mp heq
              subst v
              by_cases hwy : y = w
              · refine ⟨i₀, ?_⟩
                rw [hP'_edges i₀, hwy]
                simp only [↓reduceIte, Set.mem_insert_iff, true_or]
              · have hnt : ¬∃ u, ∃ (_ : u ∈ ({y} : Set V)), y = term u ‹_› := by
                  rintro ⟨u, hu, heq'⟩
                  cases Set.mem_singleton_iff.mp hu
                  exact hwy heq'
                obtain ⟨j, hj⟩ := (hx_cov y).mpr ⟨Or.inr (Set.mem_singleton y), hnt⟩
                refine ⟨j, ?_⟩
                rw [hP'_edges j]
                by_cases hji₀ : j = i₀
                · subst hji₀; simp only [↓reduceIte]; exact Or.inr hj
                · simp only [hji₀, ↓reduceIte]; exact hj
            · by_cases hvw : v = w
              · refine ⟨i₀, ?_⟩
                rw [hP'_edges i₀, hvw]
                simp only [↓reduceIte, Set.mem_insert_iff, true_or]
              · have hnt : ¬∃ u, ∃ (_ : u ∈ ({y} : Set V)), v = term u ‹_› := by
                  rintro ⟨u, hu, heq'⟩
                  cases Set.mem_singleton_iff.mp hu
                  exact hvw heq'
                obtain ⟨j, hj⟩ := (hx_cov v).mpr ⟨Or.inl ⟨i, hi⟩, hnt⟩
                refine ⟨j, ?_⟩
                rw [hP'_edges j]
                by_cases hji₀ : j = i₀
                · subst hji₀; simp only [↓reduceIte]; exact Or.inr hj
                · simp only [hji₀, ↓reduceIte]; exact hj
        · have hne_xy : e ≠ s(x, y) := fun h ↦ hxe (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))
          have hne_xw : e ≠ s(x, w) := fun h ↦ hxe (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))
          simp only [hne_xy, false_or]
          constructor
          · rintro ⟨i, hi⟩
            rw [hP'_edges i] at hi
            have hfl_i : e ∈ (flipped i).edgeSet := by
              by_cases hii₀ : i = i₀
              · subst hii₀
                simp only [↓reduceIte] at hi
                rcases hi with rfl | hi
                · exact absurd rfl hne_xw
                · exact hi
              · simpa only [hii₀, ↓reduceIte] using hi
            exact ⟨i, (hnonx i e hxe).mp hfl_i⟩
          · rintro ⟨i, hi⟩
            have hfl_i : e ∈ (flipped i).edgeSet := (hnonx i e hxe).mpr hi
            refine ⟨i, ?_⟩
            rw [hP'_edges i]
            by_cases hii₀ : i = i₀
            · subst hii₀; simp only [↓reduceIte]; exact Or.inr hfl_i
            · simp only [hii₀, ↓reduceIte]; exact hfl_i
      constructor
      · intro ⟨heG, hnot⟩
        have hnot' : ¬(e = s(x, y) ∨ ∃ i : Fin m, e ∈ (P i).edgeSet) := by
          rw [← hcov_iff]; push Not; exact hnot
        exact ⟨fun h ↦ hnot' (Or.inl h), heG, fun i hi ↦ hnot' (Or.inr ⟨i, hi⟩)⟩
      · intro ⟨hne, heG, hnot⟩
        refine ⟨heG, fun i hi ↦ ?_⟩
        rcases hcov_iff.mp ⟨i, hi⟩ with rfl | ⟨j, hj⟩
        · exact hne rfl
        · exact hnot j hj
    have hxy_mem : s(x, y) ∈ uncov P := by
      simp [uncov, SimpleGraph.mem_edgeFinset, hxy, hy_uncov]
    refine ⟨P', hP'_disj, hP'_type, ?_⟩
    rw [huncov_eq]
    exact Finset.card_erase_lt_of_mem hxy_mem
  -- Step 2: Minimize (uncov P).card over valid states (nonempty by exists_initial_type0).
  have hex_valid : ∃ n : ℕ, valid n := by
    obtain ⟨P₀, hdisj₀, ht0⟩ := exists_initial_type0 G hodd
    exact ⟨(uncov P₀).card, P₀, hdisj₀, Or.inl ht0, rfl⟩
  let n₀ := Nat.find hex_valid
  obtain ⟨P, hdisj, htype, hcard_uncov⟩ := Nat.find_spec hex_valid
  -- P cannot be Type 1 (would contradict minimality of n₀).
  have ht0 : isType0 P := by
    rcases htype with ht0 | ht1
    · exact ht0
    · obtain ⟨P', hdisj', htype', hlt⟩ := htype1_drop P hdisj ht1
      exact absurd ⟨P', hdisj', htype', rfl⟩ (Nat.find_min hex_valid (hcard_uncov ▸ hlt))
  -- Step 3: Prove n₀ = 0; otherwise an uncovered edge s(x, y) yields a Type 1 state with ≤ n₀
  -- uncovered edges, contradicting minimality via htype1_drop!
  have hn0 : n₀ = 0 := by
    by_contra hne0
    have hpos : 0 < (uncov P).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with
    | _ x y =>
      simp only [uncov, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨hxy, hxy_uncov⟩ := he
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      -- Let P i₀ be the unique path ending at x; orient it as p with p.head = x.
      have hx1 : ∑ i : Fin m, ListPart.endAt (.inl (P i)) x = 1 := ht0 x
      obtain ⟨i₀, _, hi₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
        ∑ i : Fin m, ListPart.endAt (.inl (P i)) x ≠ 0)
      have hx_end : x = (P i₀).head ∨ x = (P i₀).last := by
        by_contra hne; push Not at hne
        simp [ListPart.endAt, hne.1, hne.2] at hi₀_pos
      have hp_ex : ∃ p : ListPath G,
          p.head = x ∧ p.edgeSet = (P i₀).edgeSet ∧
          (∀ v, ListPart.endAt (.inl p) v = ListPart.endAt (.inl (P i₀)) v) := by
        rcases hx_end with hxh | hxl
        · exact ⟨P i₀, hxh.symm, rfl, fun _ ↦ rfl⟩
        · refine ⟨(P i₀).reverse, by rw [ListPath.reverse_head, hxl], (P i₀).reverse_edgeSet,
            fun v ↦ ?_⟩
          simp [ListPart.endAt, ListPath.reverse_head, ListPath.reverse_last, add_comm]
      obtain ⟨p, hp_head, hp_edges, hp_end⟩ := hp_ex
      -- Build a Type 1 state P₁ with (uncov P₁).card ≤ n₀ (either prepend or Pósa rotation).
      have hP1_ex : ∃ P₁ : Fin m → ListPath G,
          Pairwise (fun i j ↦ Disjoint (P₁ i).edgeSet (P₁ j).edgeSet) ∧
          isType1 P₁ ∧ (uncov P₁).card ≤ n₀ := by
        by_cases hy_mem : y ∈ p.verts
        · -- Case 2b: Pósa rotation on p at y!
          have hnot_p : s(p.head, y) ∉ p.edges := by
            rw [hp_head]; intro hm; exact hxy_uncov i₀ (hp_edges ▸ hm)
          obtain ⟨p', z, hzx, _, hzy_in, hzy_ne, hp'_head, hp'_last, hp'_edges⟩ :=
            posa_rotate p hy_mem (hp_head ▸ hxy) hnot_p
          rw [hp_head] at hzx hzy_ne hp'_edges
          let P₁ : Fin m → ListPath G := Function.update P i₀ p'
          refine ⟨P₁, ?_, ?_, ?_⟩
          · intro i j hij
            by_cases hi : i = i₀
            · subst i
              have hj : j ≠ i₀ := hij.symm
              simp only [P₁, Function.update_self, Function.update_of_ne hj, hp'_edges,
                Set.disjoint_left]
              rintro e (rfl | ⟨hep, _⟩) hej
              · exact hxy_uncov j hej
              · exact Set.disjoint_left.mp (hdisj hij) (hp_edges ▸ hep) hej
            · by_cases hj : j = i₀
              · subst j
                simp only [P₁, Function.update_self, Function.update_of_ne hi, hp'_edges,
                  Set.disjoint_left]
                rintro e hei (rfl | ⟨hep, _⟩)
                · exact hxy_uncov i hei
                · exact Set.disjoint_left.mp (hdisj hij) hei (hp_edges ▸ hep)
              · simp only [P₁, Function.update_of_ne hi, Function.update_of_ne hj]
                exact hdisj hij
          · -- Endpoint counts: x goes 1 → 0, z goes 1 → 2, others stay 1.
            have hP1_end : ∀ v : V,
                (∑ i : Fin m, ListPart.endAt (.inl (P₁ i)) v) + (if v = x then 1 else 0) =
                  1 + (if v = z then 1 else 0) := by
              intro v
              have ht0v : ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 1 := ht0 v
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                (fun i ↦ ListPart.endAt (.inl (P₁ i)) v) (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                (fun i ↦ ListPart.endAt (.inl (P i)) v) (Finset.mem_univ i₀)
              have hrest : ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
                    ListPart.endAt (.inl (P₁ i)) v =
                  ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
                    ListPart.endAt (.inl (P i)) v :=
                Finset.sum_congr rfl fun i hi ↦ by
                  simp [P₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              have hdiff : ListPart.endAt (.inl p') v + (if v = x then 1 else 0) =
                  ListPart.endAt (.inl p) v + (if v = z then 1 else 0) := by
                simp only [ListPart.endAt, hp'_head, hp'_last, hp_head]
                omega
              have hself : ListPart.endAt (.inl (P₁ i₀)) v = ListPart.endAt (.inl p') v := by
                simp [P₁]
              have hpe := hp_end v
              omega
            refine ⟨x, z, hzx.symm, ?_, ?_, ?_⟩
            · have h := hP1_end x; simp only [hzx.symm, ↓reduceIte] at h; omega
            · have h := hP1_end z; simp only [hzx, ↓reduceIte] at h; omega
            · intro v hvx hvz; have h := hP1_end v; simp only [hvx, hvz, ↓reduceIte] at h; omega
          · -- Uncovered edges: uncov P₁ = insert s(z, y) ((uncov P).erase s(x, y))
            have hsub : uncov P₁ ⊆ insert s(z, y) ((uncov P).erase s(x, y)) := by
              intro e' he'
              simp only [uncov, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
              simp only [Finset.mem_insert, Finset.mem_erase, uncov, Finset.mem_filter,
                SimpleGraph.mem_edgeFinset]
              by_cases hzy' : e' = s(z, y)
              · exact Or.inl hzy'
              · right
                refine ⟨?_, he'.1, ?_⟩
                · intro hxy'
                  apply he'.2 i₀
                  simp only [P₁, Function.update_self, hp'_edges, Set.mem_insert_iff]
                  exact Or.inl hxy'
                · intro i hi
                  by_cases hii₀ : i = i₀
                  · subst i
                    apply he'.2 i₀
                    simp only [P₁, Function.update_self, hp'_edges, Set.mem_insert_iff,
                      Set.mem_sdiff, Set.mem_singleton_iff]
                    exact Or.inr ⟨hp_edges.symm ▸ hi, hzy'⟩
                  · exact he'.2 i (by simpa [P₁, Function.update_of_ne hii₀] using hi)
            have hxy_in : s(x, y) ∈ uncov P := by
              simp [uncov, SimpleGraph.mem_edgeFinset, hxy, hxy_uncov]
            calc (uncov P₁).card
                ≤ (insert s(z, y) ((uncov P).erase s(x, y))).card := Finset.card_le_card hsub
              _ ≤ ((uncov P).erase s(x, y)).card + 1 := Finset.card_insert_le _ _
              _ = (uncov P).card := Finset.card_erase_add_one hxy_in
              _ = n₀ := hcard_uncov
        · -- Case 2a: y ∉ p.verts; prepend y to p!
          let p' := p.prepend y hy_mem (hp_head ▸ hxy.symm)
          let P₁ : Fin m → ListPath G := Function.update P i₀ p'
          refine ⟨P₁, ?_, ?_, ?_⟩
          · intro i j hij
            have hp'_e : p'.edgeSet = insert s(x, y) (P i₀).edgeSet := by
              rw [ListPath.prepend_edgeSet, hp_head, hp_edges, Sym2.eq_swap]
            by_cases hi : i = i₀
            · subst i
              have hj : j ≠ i₀ := hij.symm
              simp only [P₁, Function.update_self, Function.update_of_ne hj, hp'_e,
                Set.disjoint_left]
              rintro e (rfl | hei) hej
              · exact hxy_uncov j hej
              · exact Set.disjoint_left.mp (hdisj hij) hei hej
            · by_cases hj : j = i₀
              · subst j
                simp only [P₁, Function.update_self, Function.update_of_ne hi, hp'_e,
                  Set.disjoint_left]
                rintro e hei (rfl | hej)
                · exact hxy_uncov i hei
                · exact Set.disjoint_left.mp (hdisj hij) hei hej
              · simp only [P₁, Function.update_of_ne hi, Function.update_of_ne hj]
                exact hdisj hij
          · have hP1_end : ∀ v : V,
                (∑ i : Fin m, ListPart.endAt (.inl (P₁ i)) v) + (if v = x then 1 else 0) =
                  1 + (if v = y then 1 else 0) := by
              intro v
              have ht0v : ∑ i : Fin m, ListPart.endAt (.inl (P i)) v = 1 := ht0 v
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                (fun i ↦ ListPart.endAt (.inl (P₁ i)) v) (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                (fun i ↦ ListPart.endAt (.inl (P i)) v) (Finset.mem_univ i₀)
              have hrest : ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
                    ListPart.endAt (.inl (P₁ i)) v =
                  ∑ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
                    ListPart.endAt (.inl (P i)) v :=
                Finset.sum_congr rfl fun i hi ↦ by
                  simp [P₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              have hdiff : ListPart.endAt (.inl p') v + (if v = x then 1 else 0) =
                  ListPart.endAt (.inl p) v + (if v = y then 1 else 0) := by
                simp only [ListPart.endAt, p', ListPath.prepend_head, ListPath.prepend_last,
                  hp_head]
                omega
              have hself : ListPart.endAt (.inl (P₁ i₀)) v = ListPart.endAt (.inl p') v := by
                simp [P₁]
              have hpe := hp_end v
              omega
            refine ⟨x, y, hxy_ne, ?_, ?_, ?_⟩
            · have h := hP1_end x; simp only [hxy_ne, ↓reduceIte] at h; omega
            · have h := hP1_end y; simp only [hxy_ne.symm, ↓reduceIte] at h; omega
            · intro v hvx hvy; have h := hP1_end v; simp only [hvx, hvy, ↓reduceIte] at h; omega
          · have hsub : uncov P₁ ⊆ uncov P := by
              intro e' he'
              simp only [uncov, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he' ⊢
              refine ⟨he'.1, fun i hi ↦ ?_⟩
              by_cases hii₀ : i = i₀
              · subst i
                apply he'.2 i₀
                simp only [P₁, Function.update_self, p', ListPath.prepend_edgeSet, hp_edges,
                  Set.mem_insert_iff]
                exact Or.inr hi
              · exact he'.2 i (by simpa [P₁, Function.update_of_ne hii₀] using hi)
            exact (Finset.card_le_card hsub).trans_eq hcard_uncov
      obtain ⟨P₁, hdisj₁, ht1, hle_n0⟩ := hP1_ex
      obtain ⟨P₂, hdisj₂, htype₂, hlt⟩ := htype1_drop P₁ hdisj₁ ht1
      exact absurd ⟨P₂, hdisj₂, htype₂, rfl⟩ (Nat.find_min hex_valid (lt_of_lt_of_le hlt hle_n0))
  -- Since (uncov P).card = 0, the paths P cover G.edgeSet!
  refine ⟨fun i ↦ (P i).edgeSet, fun i ↦ ⟨(P i).edgeSet_nonempty, (P i).toWalk⟩, hdisj, ?_⟩
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ListPart.edges_subset_edgeSet (.inl (P i)) hi
  · intro heG
    by_contra hnot
    push Not at hnot
    have he_mem : e ∈ uncov P := by
      simp [uncov, SimpleGraph.mem_edgeFinset, heG, hnot]
    have hpos : 0 < (uncov P).card := Finset.card_pos.mpr ⟨e, he_mem⟩
    omega

end AllOddPathDecomposition

section LovaszCoveringTheorem

private lemma pathEdges_map {α β : Type*} (f : α → β) :
    ∀ l : List α, pathEdges (l.map f) = (pathEdges l).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    change s(f a, f b) :: pathEdges ((b :: t).map f) =
      s(f a, f b) :: (pathEdges (b :: t)).map (Sym2.map f)
    exact congrArg (s(f a, f b) :: ·) (pathEdges_map f (b :: t))

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ u v, R u v → S (f u) (f v)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hf a b h.1, isChain_map f hf h.2⟩

/-- **Lovász's Path-Cycle Covering Theorem (1968)**: every finite simple graph `G` on `V`
decomposes into at most `Nat.card V / 2` pairwise edge-disjoint nonempty simple paths and simple
cycles. -/
theorem exists_pathCycleDecomposition_half_card
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (S : Fin k → Set (Sym2 V)),
      k ≤ Nat.card V / 2 ∧
      (∀ i, (S i).Nonempty ∧
        ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S i) ∨
         (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S i))) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ i, S i) = G.edgeSet := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  suffices h : ∀ (n : ℕ) (G : SimpleGraph V),
      G.edgeFinset.card = n →
      ∃ (k : ℕ) (S : Fin k → Set (Sym2 V)),
        k ≤ Fintype.card V / 2 ∧
        (∀ i, (S i).Nonempty ∧
          ((∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = S i) ∨
           (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = S i))) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = G.edgeSet from
    h G.edgeFinset.card G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hcard
    by_cases hev : ∃ x y : V, G.Adj x y ∧ Even (G.degree y)
    · -- Inductive step: delete all edges from x to its even-degree neighbors and lift.
      obtain ⟨x, y, hxy, hy_ev⟩ := hev
      let G' := G.deleteEdges {e | ∃ w, G.Adj x w ∧ Even (G.degree w) ∧ e = s(x, w)}
      have hss : G'.edgeFinset ⊂ G.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
        · have hmemG : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
          rw [← heq, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmemG
          exact hmemG.2 ⟨y, hxy, hy_ev, rfl⟩
      have hlt : G'.edgeFinset.card < n := hcard ▸ Finset.card_lt_card hss
      obtain ⟨k, S', hk, hS'_pc, hS'_disj, hS'_cov⟩ :=
        ih G'.edgeFinset.card hlt G' (by congr 1; ext e; simp [SimpleGraph.mem_edgeFinset])
      obtain ⟨S, hS_pc, hS_disj, hS_cov⟩ :=
        pathCycleDecomposition_of_delete_even_neighbors G x k ⟨S', hS'_pc, hS'_disj, hS'_cov⟩
      exact ⟨k, S, hk, hS_pc, hS_disj, hS_cov⟩
    · -- Base case: every non-isolated vertex has odd degree; restrict to the odd-degree vertices.
      push Not at hev
      let O : Set V := {v : V | Odd (G.degree v)}
      let GO : SimpleGraph O := G.induce O
      have hdeg_O : ∀ v : O, GO.degree v = G.degree v.1 := by
        intro v
        rw [← GO.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun (w : O) _ ↦ w.1) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w₁ _ w₂ _ h
          exact Subtype.ext h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          have hwO : w ∈ O := hev v.1 w hw
          exact ⟨⟨w, hwO⟩, (SimpleGraph.mem_neighborFinset GO v ⟨w, hwO⟩).mpr hw, rfl⟩
      have hGO_odd : ∀ v : O, Odd (GO.degree v) := fun v ↦ (hdeg_O v) ▸ v.2
      obtain ⟨SO, hSO_pc, hSO_disj, hSO_cov⟩ := exists_pathDecomposition_of_odd_degree GO hGO_odd
      have hpO_ex : ∀ i : Fin (Fintype.card O / 2), ∃ p : ListPath GO, p.edgeSet = SO i := by
        intro i
        obtain ⟨hne, u, v, w, hw, hweq⟩ := hSO_pc i
        exact ⟨ofPathWalk w hw (hweq ▸ hne), (ofPathWalk_edgeSet w hw (hweq ▸ hne)).trans hweq⟩
      choose pO hpO_eq using hpO_ex
      let liftPath (p : ListPath GO) : ListPath G :=
        { verts := p.verts.map Subtype.val
          nodup := p.nodup.map Subtype.val_injective
          two_le_length := by simpa using p.two_le_length
          chain := isChain_map Subtype.val (fun _ _ h ↦ h) p.chain }
      have hlift_edges : ∀ p : ListPath GO,
          (liftPath p).edgeSet = Sym2.map Subtype.val '' p.edgeSet := by
        intro p
        ext e
        simp only [ListPath.edgeSet, ListPath.edges, liftPath, pathEdges_map, Set.mem_image,
          Set.mem_ofPred_eq, List.mem_map]
      let S : Fin (Fintype.card O / 2) → Set (Sym2 V) := fun i ↦ (liftPath (pO i)).edgeSet
      refine ⟨Fintype.card O / 2, S, ?_, ?_, ?_, ?_⟩
      · exact Nat.div_le_div_right (Fintype.card_subtype_le _)
      · intro i
        exact ⟨(liftPath (pO i)).edgeSet_nonempty, Or.inl (liftPath (pO i)).toWalk⟩
      · intro i j hij
        simp only [S, hlift_edges]
        rw [Set.disjoint_left]
        rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
        have h12 : e₁ = e₂ := Sym2.map.injective Subtype.val_injective heq.symm
        subst h12
        exact Set.disjoint_left.mp (hSO_disj hij) (hpO_eq i ▸ he₁) (hpO_eq j ▸ he₂)
      · ext e
        simp only [S, hlift_edges, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨i, e', he', rfl⟩
          have he'GO : e' ∈ GO.edgeSet := hSO_cov ▸ Set.mem_iUnion.mpr ⟨i, hpO_eq i ▸ he'⟩
          induction e' using Sym2.ind with
          | _ a b => exact he'GO
        · intro heG
          induction e using Sym2.ind with
          | _ u v =>
            have huO : u ∈ O := hev v u heG.symm
            have hvO : v ∈ O := hev u v heG
            have heGO : s(⟨u, huO⟩, ⟨v, hvO⟩) ∈ GO.edgeSet := heG
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hSO_cov.symm ▸ heGO)
            exact ⟨i, s(⟨u, huO⟩, ⟨v, hvO⟩), hpO_eq i ▸ hi, rfl⟩

end LovaszCoveringTheorem

end PaperLib
