module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Tree Peeling, Acyclic Extension, and Penultimate Two-Vertex Removal

Combinatorial structure theorems for finite acyclic graphs and trees on canonical
`SimpleGraph` carriers:

1. **Acyclic extension (`PaperLib.SimpleGraph.exists_isTree_ge_of_isAcyclic`)**: every acyclic
   simple graph on a finite nonempty vertex type extends to a spanning tree.
2. **Leaf-peeling orderings (`PaperLib.SimpleGraph.IsTree.exists_leaf_ordering`)**: every finite
   tree admits a vertex enumeration in which every vertex after the first has a unique
   earlier neighbor.
3. **Penultimate two-vertex removal
   (`PaperLib.SimpleGraph.IsTree.exists_penultimate_two_removal`)**:
   every finite tree on `k + 2` vertices (`1 ≤ k`) admits a `k`-vertex leaf-ordered
   subtree together with two remaining vertices that are either twin leaves attached to a
   common vertex of the subtree or a pendant path of length two attached to the subtree.
4. **Concrete witnesses**: non-vacuity witnesses on `Fin 3` and `pathGraph 4`.

## Main results

* `PaperLib.SimpleGraph.exists_isTree_ge_of_isAcyclic`
* `PaperLib.SimpleGraph.IsTree.exists_leaf_ordering`
* `PaperLib.SimpleGraph.IsTree.exists_penultimate_two_removal`
* `PaperLib.SimpleGraph.exists_isTree_ge_bot_fin_three`
* `PaperLib.SimpleGraph.penultimate_two_removal_pathGraph_four`

## References

* Reinhard Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, 2017.
* Daniel Bienstock, Neil Robertson, Paul D. Seymour, and Robin Thomas,
  *Quickly excluding a forest*, *J. Combin. Theory Ser. B* **52** (1991), no. 2, 274–283.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

section AcyclicExtension

private theorem deleteEdges_sup_fromEdgeSet_singleton {W : Type u} {T : SimpleGraph W}
    {u v : W} (huv : ¬ T.Adj u v) :
    (T ⊔ fromEdgeSet {s(u, v)}).deleteEdges {s(u, v)} = T := by
  ext x y
  simp only [deleteEdges_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hne⟩ ↦ h.elim id fun ⟨heq, _⟩ ↦ (hne heq).elim, fun hT ↦ ⟨Or.inl hT, ?_⟩⟩
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv hT
  · exact huv hT.symm

private theorem isAcyclic_sup_fromEdgeSet_singleton {W : Type u} {T : SimpleGraph W}
    (hT : T.IsAcyclic) {u v : W} (hnot : ¬ T.Reachable u v) :
    (T ⊔ fromEdgeSet {s(u, v)}).IsAcyclic := by
  have huv_ne : u ≠ v := fun h ↦ hnot (h ▸ Reachable.refl u)
  have huv_nadj : ¬ T.Adj u v := fun h ↦ hnot h.reachable
  set T' : SimpleGraph W := T ⊔ fromEdgeSet {s(u, v)}
  have hdel : T'.deleteEdges {s(u, v)} = T := deleteEdges_sup_fromEdgeSet_singleton huv_nadj
  have hadj' : T'.Adj u v := Or.inr ⟨Set.mem_singleton _, huv_ne⟩
  have hbr : T'.IsBridge s(u, v) := by rw [isBridge_iff, hdel]; exact hnot
  intro w c hc
  have hnotMem : s(u, v) ∉ c.edges :=
    (isBridge_iff_forall_cycle_notMem (T'.mem_edgeSet.mpr hadj')).mp hbr c hc
  have hsub : ∀ e ∈ c.edges, e ∈ T.edgeSet := fun e he ↦ by
    rw [← hdel]
    exact (T'.edgeSet_deleteEdges {s(u, v)}).symm ▸
      ⟨Walk.edges_subset_edgeSet c he, fun h ↦ hnotMem (h ▸ he)⟩
  exact hT (c.transfer T hsub) (hc.transfer hsub)

/-- Every acyclic simple graph on a finite nonempty vertex type is contained in a
spanning tree on the same vertex type. -/
theorem exists_isTree_ge_of_isAcyclic {W : Type u} [Finite W] [Nonempty W]
    {F : SimpleGraph W} (hF : F.IsAcyclic) :
    ∃ T : SimpleGraph W, F ≤ T ∧ T.IsTree := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let edgeFin : SimpleGraph W → Finset (Sym2 W) :=
    fun G ↦ @Finset.filter (Sym2 W) (· ∈ G.edgeSet) (Classical.decPred _) Finset.univ
  have hmem_edgeFin : ∀ (G : SimpleGraph W) (e : Sym2 W), e ∈ edgeFin G ↔ e ∈ G.edgeSet :=
    fun G e ↦ by simp [edgeFin]
  let S : Finset (SimpleGraph W) := Finset.univ.filter fun T ↦ F ≤ T ∧ T.IsAcyclic
  have hF_mem : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hF⟩
  obtain ⟨T, hT_mem, hT_max⟩ := S.exists_max_image (fun G ↦ (edgeFin G).card) ⟨F, hF_mem⟩
  obtain ⟨hFT, hT_acyc⟩ := (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, hFT, ⟨⟨fun u v ↦ ?_⟩, hT_acyc⟩⟩
  by_contra hnot
  have huv_ne : u ≠ v := fun h ↦ hnot (h ▸ Reachable.refl u)
  have huv_nadj : ¬ T.Adj u v := fun h ↦ hnot h.reachable
  let T' : SimpleGraph W := T ⊔ fromEdgeSet {s(u, v)}
  have hT'_mem : T' ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_trans hFT le_sup_left, isAcyclic_sup_fromEdgeSet_singleton hT_acyc hnot⟩
  have hsub : edgeFin T ⊆ edgeFin T' := fun e he ↦
    (hmem_edgeFin T' e).mpr (edgeSet_mono (le_sup_left : T ≤ T') ((hmem_edgeFin T e).mp he))
  have hmem' : s(u, v) ∈ edgeFin T' :=
    (hmem_edgeFin T' _).mpr (T'.mem_edgeSet.mpr (Or.inr ⟨Set.mem_singleton _, huv_ne⟩))
  have hnotMem : s(u, v) ∉ edgeFin T := by rw [hmem_edgeFin, mem_edgeSet]; exact huv_nadj
  have hlt : (edgeFin T).card < (edgeFin T').card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨s(u, v), hmem', hnotMem⟩)
  exact not_lt_of_ge (hT_max T' hT'_mem) hlt

end AcyclicExtension

section LeafOrdering

private theorem exists_leaf_ordering_aux : ∀ (n : ℕ) {W : Type u} [Fintype W],
    Fintype.card W = n → ∀ {T : SimpleGraph W}, T.IsTree →
    ∃ e : Fin n ≃ W,
      ∀ i : Fin n, 0 < i.val →
        ∃ j : Fin n, j.val < i.val ∧ T.Adj (e j) (e i) ∧
          ∀ l : Fin n, l.val < i.val → T.Adj (e l) (e i) → l = j
  | 0, W, _, hcard, _, hT => by
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | 1, W, _, hcard, _, _ => ⟨(Fintype.equivFinOfCardEq hcard).symm, fun i hi ↦ by omega⟩
  | n + 2, W, _, hcard, T, hT => by
    classical
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r⟩ := hT.connected.nonempty
    obtain ⟨u, v, huv, _, hsing⟩ := hT.exists_oriented_bridge_posComp_singleton r
    set S : Set W := T.bridgeReachSet u v
    have hcut : T.IsTreeCut S u v := hT.isTreeCut_bridgeReachSet huv
    have hS_tree : (T.induce S).IsTree := hcut.isTree_left hT
    have hS_compl : Sᶜ = {v} := by
      rw [← hcut.bridgeReachSet_swap_eq_of_preconnected hT.connected.preconnected]; exact hsing
    have hmem_S : ∀ x : W, x ∈ S ↔ x ≠ v := fun x ↦ by
      have hx : x ∈ Sᶜ ↔ x = v := by rw [hS_compl, Set.mem_singleton_iff]
      simpa [Set.mem_compl_iff] using not_iff_not.mpr hx
    have hv_uniq : ∀ w : W, T.Adj w v → w = u := fun w hwv ↦
      (hcut.unique_crossing hwv ((hmem_S w).mpr hwv.ne) hcut.v_notMem).1
    have hS_card : Fintype.card S = n + 1 := by
      have h1 := hT.card_negComp_add_card_posComp huv
      have hv_card : Fintype.card ({v} : Set W) = 1 := Fintype.card_unique
      rw [hsing, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hv_card, hcard] at h1
      change Fintype.card S + 1 = n + 2 at h1; omega
    obtain ⟨e', he'⟩ := exists_leaf_ordering_aux (n + 1) hS_card hS_tree
    let e : Fin (n + 2) ≃ W :=
      { toFun := fun i ↦ if h : i.val < n + 1 then (e' ⟨i.val, h⟩).1 else v
        invFun := fun w ↦ if hw : w ∈ S then (e'.symm ⟨w, hw⟩).castSucc else Fin.last (n + 1)
        left_inv := fun i ↦ by
          dsimp only; split_ifs with h1 h2 h3
          · have heq : (⟨(e' ⟨i.val, h1⟩).1, h2⟩ : S) = e' ⟨i.val, h1⟩ := rfl
            rw [heq, Equiv.symm_apply_apply]; exact Fin.ext rfl
          · exact (h2 (e' ⟨i.val, h1⟩).2).elim
          · exact (hcut.v_notMem h3).elim
          · exact Fin.ext (by simp only [Fin.val_last]; omega)
        right_inv := fun w ↦ by
          dsimp only; split_ifs with h1 h2 h3
          · change (e' (e'.symm ⟨w, h1⟩)).1 = w; simp
          · exact (h2 (e'.symm ⟨w, h1⟩).isLt).elim
          · simp only [Fin.val_last, lt_self_iff_false] at h3
          · by_contra hne; exact h1 ((hmem_S w).mpr (Ne.symm hne)) }
    have he_lt : ∀ (i : Fin (n + 2)) (h : i.val < n + 1), e i = (e' ⟨i.val, h⟩).1 :=
      fun i h ↦ by dsimp only [e, Equiv.coe_fn_mk]; split_ifs; rfl
    have he_last : ∀ (i : Fin (n + 2)), ¬ i.val < n + 1 → e i = v :=
      fun i h ↦ by dsimp only [e, Equiv.coe_fn_mk]; split_ifs; rfl
    refine ⟨e, fun i hi ↦ ?_⟩
    by_cases h : i.val < n + 1
    · obtain ⟨j', hj'lt, hj'adj, hj'uniq⟩ := he' ⟨i.val, h⟩ hi
      refine ⟨j'.castSucc, hj'lt, by rw [he_lt j'.castSucc j'.isLt, he_lt i h]; exact hj'adj,
        fun l hl hadj ↦ ?_⟩
      have hlt : l.val < n + 1 := lt_trans hl h
      rw [he_lt l hlt, he_lt i h] at hadj
      exact Fin.ext (by simpa using congrArg Fin.val (hj'uniq ⟨l.val, hlt⟩ hl hadj))
    · let j' : Fin (n + 1) := e'.symm ⟨u, hcut.u_mem⟩
      have hej : e j'.castSucc = u := by
        rw [he_lt j'.castSucc j'.isLt]; change (e' (e'.symm ⟨u, hcut.u_mem⟩)).1 = u; simp
      have hei : e i = v := he_last i h
      have hj'lt : j'.castSucc.val < n + 1 := j'.isLt
      refine ⟨j'.castSucc, by omega, by rw [hej, hei]; exact huv, fun l _ hadj ↦ ?_⟩
      rw [hei] at hadj
      exact e.injective ((hv_uniq (e l) hadj).trans hej.symm)

/-- Every finite tree admits a vertex enumeration in which every vertex after the first
is adjacent to a unique earlier vertex. -/
theorem IsTree.exists_leaf_ordering {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ e : Fin (Fintype.card W) ≃ W,
      ∀ i : Fin (Fintype.card W), 0 < i.val →
        ∃ j : Fin (Fintype.card W), j.val < i.val ∧ T.Adj (e j) (e i) ∧
          ∀ l : Fin (Fintype.card W), l.val < i.val → T.Adj (e l) (e i) → l = j :=
  exists_leaf_ordering_aux (Fintype.card W) rfl hT

end LeafOrdering

section PenultimateRemoval

private theorem isTree_of_iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (h₁ : G₁.IsTree) : G₂.IsTree := by
  refine ⟨?_, fun u c hc ↦ h₁.isAcyclic (c.map e.symm.toHom)
    (hc.map (f := e.symm.toHom) e.symm.injective)⟩
  have : Nonempty V₂ := ⟨e h₁.connected.nonempty.some⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := h₁.connected (e.symm u) (e.symm v)
  simpa using (p.map e.toHom).reachable

private theorem isTree_induce_of_remove_leaf {W : Type u} {T : SimpleGraph W}
    {S : Set W} (hS : (T.induce S).IsTree) {u v : W}
    (hu : u ∈ S) (hv : v ∈ S) (huv : T.Adj u v)
    (huniq : ∀ w ∈ S, T.Adj w v → w = u) :
    (T.induce (S \ {v})).IsTree := by
  let S' : Set S := {x : S | x.1 ≠ v}
  have hcut : (T.induce S).IsTreeCut S' ⟨u, hu⟩ ⟨v, hv⟩ := by
    refine ⟨huv.ne, by simp [S'], huv, fun x y hxy _ hy ↦ ?_⟩
    simp only [S', Set.mem_ofPred_eq, not_not] at hy
    exact ⟨Subtype.ext (huniq x.1 x.2 (hy ▸ hxy)), Subtype.ext hy⟩
  let iso : (T.induce S).induce S' ≃g T.induce (S \ {v}) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact isTree_of_iso iso (hcut.isTree_left hS)

private theorem adj_of_walk_length_lt_two {W : Type u} {T : SimpleGraph W} {x y : W}
    (q : T.Walk x y) (hne : x ≠ y) (hlen : ¬ 2 ≤ q.length) : T.Adj x y := by
  cases q with
  | nil => exact (hne rfl).elim
  | cons ha r =>
    cases r with
    | nil => exact ha
    | cons _ _ => exact (hlen (by simp)).elim

private theorem exists_path_length_ge_two {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card W) :
    ∃ (u v : W) (p : T.Walk u v), p.IsPath ∧ 2 ≤ p.length := by
  classical
  obtain ⟨x₀⟩ := hT.connected.nonempty
  have hcard_ne : 2 ≤ Fintype.card {w : W // w ≠ x₀} := by
    have hx₀_card : Fintype.card {x : W // x = x₀} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hx₀_card]; omega
  have : Nontrivial {w : W // w ≠ x₀} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, hne⟩ := exists_pair_ne {w : W // w ≠ x₀}
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hne (Subtype.ext h)
  let q₁ := (hT.connected x₀ y₁).some.toPath
  let q₂ := (hT.connected x₀ y₂).some.toPath
  by_cases h1 : 2 ≤ q₁.1.length
  · exact ⟨x₀, y₁, q₁.1, q₁.2, h1⟩
  · by_cases h2 : 2 ≤ q₂.1.length
    · exact ⟨x₀, y₂, q₂.1, q₂.2, h2⟩
    · have hadj₁ : T.Adj x₀ y₁ := adj_of_walk_length_lt_two q₁.1 hy₁.symm h1
      have hadj₂ : T.Adj x₀ y₂ := adj_of_walk_length_lt_two q₂.1 hy₂.symm h2
      let p : T.Walk y₁ y₂ := Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)
      have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, hy₁, hy₂.symm, hy₁₂]
      exact ⟨y₁, y₂, p, hp, by simp [p]⟩

private theorem leaf_neighbor_of_max_path {W : Type u} {T : SimpleGraph W}
    (hT : T.IsTree) {y p₀ q x : W} {p_rest : T.Walk q x}
    (h_yp : T.Adj y p₀) (h_pq : T.Adj p₀ q)
    (hp : (Walk.cons h_yp (Walk.cons h_pq p_rest)).IsPath)
    (hmax : ∀ (u v : W) (r : T.Walk u v), r.IsPath → r.length ≤ p_rest.length + 2)
    {z : W} (hz : T.Adj p₀ z) (hzq : z ≠ q) :
    ∀ w : W, T.Adj w z → w = p₀ := by
  classical
  have hnodup₁ : (p₀ :: p_rest.support).Nodup :=
    (by simpa [Walk.isPath_def] using hp : (y :: p₀ :: p_rest.support).Nodup).of_cons
  have hp₀_notMem : p₀ ∉ p_rest.support := (List.nodup_cons.mp hnodup₁).1
  have hp_rest : p_rest.IsPath := by rw [Walk.isPath_def]; exact (List.nodup_cons.mp hnodup₁).2
  have hz_notMem : z ∉ p_rest.support := fun hz_mem ↦ by
    let r : T.Walk q z := p_rest.takeUntil z hz_mem
    have hpath₁ : (Walk.cons h_pq r).IsPath := (hp_rest.takeUntil hz_mem).cons
      fun hm ↦ hp₀_notMem (Walk.support_takeUntil_subset_support p_rest hz_mem hm)
    have hpath₂ : (Walk.cons hz Walk.nil).IsPath := Walk.IsPath.nil.cons (by simp [hz.ne])
    have heq : (⟨Walk.cons h_pq r, hpath₁⟩ : T.Path p₀ z) = ⟨Walk.cons hz Walk.nil, hpath₂⟩ :=
      (hT.isAcyclic.subsingleton_path p₀ z).elim _ _
    have hlen := congrArg (fun a : T.Path p₀ z ↦ a.1.length) heq
    simp only [Walk.length_cons, Walk.length_nil] at hlen
    exact hzq (Walk.eq_of_length_eq_zero (by omega : r.length = 0)).symm
  intro w hwz
  by_contra hwp₀
  have hw_notMem : w ∉ p_rest.support := fun hw_mem ↦ by
    let r : T.Walk q w := p_rest.takeUntil w hw_mem
    have hpath₁ : (Walk.cons h_pq r).IsPath := (hp_rest.takeUntil hw_mem).cons
      fun hm ↦ hp₀_notMem (Walk.support_takeUntil_subset_support p_rest hw_mem hm)
    have hpath₂ : (Walk.cons hz (Walk.cons hwz.symm Walk.nil)).IsPath := by
      rw [Walk.isPath_def]; simp [hz.ne, hwz.ne.symm, Ne.symm hwp₀]
    have heq : (⟨Walk.cons h_pq r, hpath₁⟩ : T.Path p₀ w) =
        ⟨Walk.cons hz (Walk.cons hwz.symm Walk.nil), hpath₂⟩ :=
      (hT.isAcyclic.subsingleton_path p₀ w).elim _ _
    have hsupp := congrArg (fun a : T.Path p₀ w ↦ a.1.support) heq
    simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsupp
    have hr_supp : (p_rest.takeUntil w hw_mem).support = [z, w] := hsupp.2
    have hq_eq_z : q = z := by
      generalize p_rest.takeUntil w hw_mem = r' at hr_supp
      cases r' with
      | nil => simp only [Walk.support_nil, List.cons.injEq] at hr_supp; exact hr_supp.1
      | cons _ _ => simp only [Walk.support_cons, List.cons.injEq] at hr_supp; exact hr_supp.1
    exact hzq hq_eq_z.symm
  let p' : T.Walk w x := Walk.cons hwz (Walk.cons hz.symm (Walk.cons h_pq p_rest))
  have hp' : p'.IsPath := by
    rw [Walk.isPath_def]
    simp only [p', Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hwz.ne, hwp₀, hw_notMem⟩, ⟨hz.ne.symm, hz_notMem⟩, hp₀_notMem,
      hp_rest.support_nodup⟩
  have hle := hmax w x p' hp'
  simp only [p', Walk.length_cons] at hle; omega

private theorem leaf_ordering_of_induce_diff_two {W : Type u} [Fintype W]
    {k : ℕ} (hcard : Fintype.card W = k + 2) {T : SimpleGraph W} {a b r₀ : W}
    (hab : a ≠ b) (hr₀ : r₀ ∈ ((Set.univ \ {b}) \ {a} : Set W))
    (hU_tree : (T.induce ((Set.univ \ {b}) \ {a})).IsTree) :
    ∃ (e : Fin k ↪ W) (j₀ : Fin k),
      a ∉ Set.range e ∧ b ∉ Set.range e ∧ e j₀ = r₀ ∧
      (∀ i : Fin k, 0 < i.val →
        ∃ j : Fin k, j.val < i.val ∧ T.Adj (e j) (e i) ∧
          ∀ l : Fin k, l.val < i.val → T.Adj (e l) (e i) → l = j) := by
  classical
  set U : Set W := (Set.univ \ {b}) \ {a}
  have hU_card : Fintype.card U = k := by
    have hsub : Fintype.card U = ((Finset.univ.erase b).erase a).card := by
      apply Fintype.card_of_subtype; intro x; simp [U, and_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hcard]; omega
  obtain ⟨eU, heU⟩ := IsTree.exists_leaf_ordering hU_tree
  let eFin : Fin k ≃ U := (finCongr hU_card.symm).trans eU
  let e : Fin k ↪ W := eFin.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have he_apply : ∀ i : Fin k, e i = (eFin i).1 := fun _ ↦ rfl
  refine ⟨e, eFin.symm ⟨r₀, hr₀⟩,
    fun ⟨i, hi⟩ ↦ (hi ▸ (eFin i).2 : a ∈ U).2 rfl,
    fun ⟨i, hi⟩ ↦ (hi ▸ (eFin i).2 : b ∈ U).1.2 rfl, by simp [he_apply], fun i hi ↦ ?_⟩
  obtain ⟨j', hj'lt, hj'adj, hj'uniq⟩ := heU (finCongr hU_card.symm i) hi
  let j : Fin k := finCongr hU_card j'
  refine ⟨j, hj'lt, ?_, fun l hl hadj ↦ ?_⟩
  · have hj_eq : finCongr hU_card.symm j = j' := by simp [j]
    simpa [he_apply, eFin, hj_eq] using hj'adj
  · have hl_eq := hj'uniq (finCongr hU_card.symm l) hl hadj
    exact Fin.ext (by simpa [j] using congrArg Fin.val hl_eq)

/-- Every finite tree on `k + 2` vertices (`1 ≤ k`) contains a leaf-ordered `k`-vertex
subtree whose two complement vertices are either twin leaves attached to a common
vertex of the subtree, or a two-vertex pendant path attached to the subtree. -/
theorem IsTree.exists_penultimate_two_removal {W : Type u} [Fintype W] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card W = k + 2) {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ (e : Fin k ↪ W) (a b : W) (j₀ : Fin k),
      a ∉ Set.range e ∧ b ∉ Set.range e ∧ a ≠ b ∧
      (∀ i : Fin k, 0 < i.val →
        ∃ j : Fin k, j.val < i.val ∧ T.Adj (e j) (e i) ∧
          ∀ l : Fin k, l.val < i.val → T.Adj (e l) (e i) → l = j) ∧
      ((∀ w : W, (T.Adj w a ↔ w = e j₀) ∧ (T.Adj w b ↔ w = e j₀)) ∨
       ((∀ w : W, T.Adj w a ↔ w = e j₀ ∨ w = b) ∧ ∀ w : W, T.Adj w b ↔ w = a)) := by
  classical
  have hge3 : 3 ≤ Fintype.card W := by omega
  let L : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter fun n ↦
    ∃ (u v : W) (p : T.Walk u v), p.IsPath ∧ p.length = n
  obtain ⟨u₀, v₀, p₀_walk, hp₀_path, hp₀_ge2⟩ := exists_path_length_ge_two hT hge3
  have hlen_le : ∀ (u v : W) (p : T.Walk u v), p.IsPath → p.length ≤ Fintype.card W :=
    fun u v p hp ↦ by
      have hle := hp.support_nodup.length_le_card; rw [Walk.length_support] at hle; omega
  have hp₀_mem : p₀_walk.length ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le u₀ v₀ p₀_walk hp₀_path)),
      u₀, v₀, p₀_walk, hp₀_path, rfl⟩
  let m : ℕ := L.max' ⟨p₀_walk.length, hp₀_mem⟩
  have hm_mem : m ∈ L := Finset.max'_mem L ⟨p₀_walk.length, hp₀_mem⟩
  have hm_ge2 : 2 ≤ m := le_trans hp₀_ge2 (Finset.le_max' L _ hp₀_mem)
  have hm_max : ∀ (u v : W) (r : T.Walk u v), r.IsPath → r.length ≤ m := fun u v r hr ↦
    Finset.le_max' L r.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le u v r hr)), u, v, r, hr, rfl⟩)
  obtain ⟨y, x, p, hp, hp_len⟩ := (Finset.mem_filter.mp hm_mem).2
  cases p with
  | nil => simp at hp_len; omega
  | cons h_yp p₁ =>
    cases p₁ with
    | nil => simp at hp_len; omega
    | cons h_pq p_rest =>
      rename_i p₀ q
      have hm_eq : p_rest.length + 2 = m := by simpa [Walk.length_cons] using hp_len
      have hmax_rest : ∀ (u v : W) (r : T.Walk u v), r.IsPath → r.length ≤ p_rest.length + 2 :=
        fun u v r hr ↦ hm_eq ▸ hm_max u v r hr
      have hy_notMem_rest : y ∉ p_rest.support := fun h ↦
        (List.nodup_cons.mp (by simpa [Walk.isPath_def] using hp)).1 (List.mem_cons_of_mem p₀ h)
      have hyq : y ≠ q := fun h ↦ hy_notMem_rest (h ▸ Walk.start_mem_support p_rest)
      have hy_leaf : ∀ w : W, T.Adj w y → w = p₀ :=
        leaf_neighbor_of_max_path hT h_yp h_pq hp hmax_rest h_yp.symm hyq
      have hT_univ : (T.induce Set.univ).IsTree := isTree_of_iso (T.induceUnivIso).symm hT
      have hT_minus_y : (T.induce (Set.univ \ {y})).IsTree :=
        isTree_induce_of_remove_leaf hT_univ trivial trivial h_yp.symm fun w _ hw ↦ hy_leaf w hw
      by_cases htwin : ∃ z : W, T.Adj p₀ z ∧ z ≠ q ∧ z ≠ y
      · obtain ⟨z, hpz, hzq, hzy⟩ := htwin
        have hz_leaf : ∀ w : W, T.Adj w z → w = p₀ :=
          leaf_neighbor_of_max_path hT h_yp h_pq hp hmax_rest hpz hzq
        have hT_U : (T.induce ((Set.univ \ {y}) \ {z})).IsTree :=
          isTree_induce_of_remove_leaf hT_minus_y
            ⟨trivial, h_yp.ne.symm⟩ ⟨trivial, hzy⟩ hpz fun w _ hw ↦ hz_leaf w hw
        obtain ⟨e, j₀, hz_not, hy_not, hej₀, hord⟩ :=
          leaf_ordering_of_induce_diff_two hcard hzy ⟨⟨trivial, h_yp.ne.symm⟩, hpz.ne⟩ hT_U
        refine ⟨e, z, y, j₀, hz_not, hy_not, hzy, hord, Or.inl fun w ↦ ?_⟩
        rw [hej₀]
        exact ⟨⟨hz_leaf w, fun h ↦ h ▸ hpz⟩, ⟨hy_leaf w, fun h ↦ h ▸ h_yp.symm⟩⟩
      · have hp₀_adj : ∀ w : W, T.Adj w p₀ → w = q ∨ w = y := fun w hw ↦ by
          by_contra hne; push Not at hne; exact htwin ⟨w, hw.symm, hne.1, hne.2⟩
        have hT_U : (T.induce ((Set.univ \ {y}) \ {p₀})).IsTree :=
          isTree_induce_of_remove_leaf hT_minus_y
            ⟨trivial, hyq.symm⟩ ⟨trivial, h_yp.ne.symm⟩ h_pq.symm fun w hwU hw ↦
              (hp₀_adj w hw).resolve_right hwU.2
        obtain ⟨e, j₀, hp₀_not, hy_not, hej₀, hord⟩ :=
          leaf_ordering_of_induce_diff_two hcard h_yp.ne.symm ⟨⟨trivial, hyq.symm⟩, h_pq.ne.symm⟩
            hT_U
        refine ⟨e, p₀, y, j₀, hp₀_not, hy_not, h_yp.ne.symm, hord, Or.inr ⟨fun w ↦ ?_,
          fun w ↦ ⟨hy_leaf w, fun h ↦ h ▸ h_yp.symm⟩⟩⟩
        rw [hej₀]
        exact ⟨hp₀_adj w, fun h ↦ h.elim (fun hq ↦ hq ▸ h_pq.symm) (fun hy ↦ hy ▸ h_yp)⟩

end PenultimateRemoval

section Witnesses

/-- Non-vacuity witness: the edgeless graph on `Fin 3` extends to a spanning tree. -/
theorem exists_isTree_ge_bot_fin_three :
    ∃ T : SimpleGraph (Fin 3), (⊥ : SimpleGraph (Fin 3)) ≤ T ∧ T.IsTree :=
  exists_isTree_ge_of_isAcyclic isAcyclic_bot

/-- Non-vacuity witness: `pathGraph 4` satisfies the penultimate two-vertex removal
decomposition with `k = 2`. -/
theorem penultimate_two_removal_pathGraph_four :
    ∃ (e : Fin 2 ↪ Fin 4) (a b : Fin 4) (j₀ : Fin 2),
      a ∉ Set.range e ∧ b ∉ Set.range e ∧ a ≠ b ∧
      (∀ i : Fin 2, 0 < i.val →
        ∃ j : Fin 2, j.val < i.val ∧ (pathGraph 4).Adj (e j) (e i) ∧
          ∀ l : Fin 2, l.val < i.val → (pathGraph 4).Adj (e l) (e i) → l = j) ∧
      ((∀ w : Fin 4, ((pathGraph 4).Adj w a ↔ w = e j₀) ∧
          ((pathGraph 4).Adj w b ↔ w = e j₀)) ∨
       ((∀ w : Fin 4, (pathGraph 4).Adj w a ↔ w = e j₀ ∨ w = b) ∧
        ∀ w : Fin 4, (pathGraph 4).Adj w b ↔ w = a)) :=
  IsTree.exists_penultimate_two_removal (k := 2) (by omega)
    (Fintype.card_fin 4) (isTree_pathGraph_add_one 3)

end Witnesses

end PaperLib.SimpleGraph
