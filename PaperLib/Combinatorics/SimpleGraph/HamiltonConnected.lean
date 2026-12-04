module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonianConnected
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Chvátal–Erdős Hamiltonian-Connectedness, Shortest-Path, and Vertex-Cut Bounds

Formalizes the Chvátal–Erdős sufficient condition for `SimpleGraph.IsHamiltonianConnected`
(defined in `PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs` and extended in
`PaperLib.Combinatorics.SimpleGraph.HamiltonianConnected`), along with shortest-path and
vertex-cut/deletion connectivity bounds under standard Lean axioms.

## Main declarations

- **Chvátal–Erdős Hamiltonian-connectedness theorem**:
  `SimpleGraph.isHamiltonianConnected_of_indepNum_add_one_le_vertexConnectivity`.
- **Independence-number shortest-path bound**:
  `SimpleGraph.exists_path_support_length_le_two_mul_indepNum`.
- **Vertex-cut and vertex-deletion connectivity bounds**:
  `SimpleGraph.exists_vertexCut_of_ne_top_of_vertexConnectivity_le`,
  `SimpleGraph.isVertexConnected_induce_compl_sub`,
  `SimpleGraph.vertexConnectivity_le_induce_compl_add_card`.
- **Witnesses**: `SimpleGraph.isHamiltonianConnected_top_fin4`,
  `SimpleGraph.not_isHamiltonianConnected_completeBipartiteGraph_two_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Private Walk-Surgery Helpers -/

private lemma exists_isPath_of_isChain {V : Type*} {G : SimpleGraph V} {u v : V}
    (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hhead : l.head hne = u) (hlast : l.getLast hne = v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = l.length - 1 := by
  refine ⟨(Walk.ofSupport l hne hchain).copy hhead hlast, ?_, ?_⟩
  · rw [Walk.isPath_copy]
    exact Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnodup)
  · rw [Walk.length_copy, Walk.length_ofSupport]

private lemma exists_path_in_preconnected {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hpre : (G.induce U).Preconnected) {w₁ w₂ : V} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ ∀ z ∈ Q.support, z ∈ U := by
  obtain ⟨q, hq⟩ := (hpre ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩).exists_isPath
  let emb : G.induce U ↪g G := Embedding.induce U
  refine ⟨q.map emb.toHom, hq.map emb.injective, fun z hz ↦ ?_⟩
  have hz' : z ∈ q.support.map emb.toHom := by
    rw [← Walk.support_map emb.toHom q]
    exact hz
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz'
  exact y.2

private lemma exists_longer_path_of_consecutive_attach {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ p.support}) (hpre : (G.induce U).Preconnected)
    {i : ℕ} (hi : i + 1 < p.support.length) {w₁ w₂ : V} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U)
    (hadj₁ : G.Adj p.support[i] w₁) (hadj₂ : G.Adj w₂ p.support[i + 1]) :
    ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length := by
  obtain ⟨Q, hQ, hQU⟩ := exists_path_in_preconnected hpre hw₁ hw₂
  let L := p.support
  have hiL : i + 1 < L.length := hi
  have hL_len : L.length = p.length + 1 := p.length_support
  let M := Q.support
  let P₁ := L.take (i + 1)
  let P₂ := L.drop (i + 1)
  have hP₁_ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by simp [P₁]; omega)
  have hP₂_ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by simp [P₂]; omega)
  have hM_ne : M ≠ [] := Q.support_ne_nil
  have hP₁P₂ : P₁ ++ P₂ = L := List.take_append_drop (i + 1) L
  have hL_nodup : L.Nodup := hp.support_nodup
  have hL_chain : L.IsChain G.Adj := p.isChain_adj_support
  have hP₁_last : P₁.getLast hP₁_ne = L[i] := by
    rw [List.getLast_eq_getElem]
    simp only [P₁, List.getElem_take, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hiL), Nat.add_sub_cancel]
  have hP₂_head : P₂.head hP₂_ne = L[i + 1] := by
    rw [List.head_eq_getElem]
    simp [P₂]
  have hP₁_chain : P₁.IsChain G.Adj := hL_chain.take (i + 1)
  have hP₂_chain : P₂.IsChain G.Adj := hL_chain.drop (i + 1)
  have hM_chain : M.IsChain G.Adj := Q.isChain_adj_support
  have hPM_chain : (P₁ ++ M).IsChain G.Adj := by
    refine hP₁_chain.append hM_chain fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hP₁_ne, Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head hM_ne, Option.mem_some_iff] at hy
    subst hx hy
    rw [hP₁_last, Q.head_support]
    exact hadj₁
  have hL'_chain : (P₁ ++ M ++ P₂).IsChain G.Adj := by
    refine hPM_chain.append hP₂_chain fun x hx y hy ↦ ?_
    rw [List.getLast?_append_of_ne_nil _ hM_ne, List.getLast?_eq_some_getLast hM_ne,
      Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head hP₂_ne, Option.mem_some_iff] at hy
    subst hx hy
    rw [Q.getLast_support, hP₂_head]
    exact hadj₂
  have hdisj_ML : M.Disjoint L := fun z hzM hzL ↦
    Set.disjoint_left.mp hdisj (hQU z hzM) hzL
  have hP₁P₂_nodup : (P₁ ++ P₂).Nodup := hP₁P₂.symm ▸ hL_nodup
  have hP₁_nodup : P₁.Nodup := hP₁P₂_nodup.of_append_left
  have hP₂_nodup : P₂.Nodup := hP₁P₂_nodup.of_append_right
  have hP₁P₂_disj : P₁.Disjoint P₂ := List.disjoint_of_nodup_append hP₁P₂_nodup
  have hM_disj_P₁ : M.Disjoint P₁ := fun z hzM hzP₁ ↦
    hdisj_ML hzM (hP₁P₂ ▸ List.mem_append_left P₂ hzP₁)
  have hM_disj_P₂ : M.Disjoint P₂ := fun z hzM hzP₂ ↦
    hdisj_ML hzM (hP₁P₂ ▸ List.mem_append_right P₁ hzP₂)
  have hL'_nodup : (P₁ ++ M ++ P₂).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP₁_nodup, hQ.support_nodup, ?_⟩, hP₂_nodup, ?_⟩
    · intro a haP₁ b hbM hab
      exact hM_disj_P₁ (hab ▸ hbM) haP₁
    · intro a ha b hbP₂ hab
      subst hab
      rcases List.mem_append.mp ha with haP₁ | haM
      · exact hP₁P₂_disj haP₁ hbP₂
      · exact hM_disj_P₂ haM hbP₂
  have hL'_ne : P₁ ++ M ++ P₂ ≠ [] := by simp [hP₁_ne]
  have hPM_ne : P₁ ++ M ≠ [] := by simp [hP₁_ne]
  have hL'_head : (P₁ ++ M ++ P₂).head hL'_ne = u := by
    rw [List.head_append_of_ne_nil hPM_ne, List.head_append_of_ne_nil hP₁_ne,
      List.head_eq_getElem]
    simp only [P₁, List.getElem_take]
    exact p.support_getElem_zero
  have hL'_last : (P₁ ++ M ++ P₂).getLast hL'_ne = v := by
    rw [List.getLast_append_of_ne_nil _ hP₂_ne, List.getLast_eq_getElem]
    simp only [P₂, List.getElem_drop, List.length_drop]
    have hidx : i + 1 + (L.length - (i + 1) - 1) = p.length := by omega
    simp_rw [hidx]
    exact p.support_getElem_length
  obtain ⟨q, hq, hqlen⟩ := exists_isPath_of_isChain (P₁ ++ M ++ P₂) hL'_ne hL'_chain hL'_nodup
    hL'_head hL'_last
  refine ⟨q, hq, ?_⟩
  have hM_pos : 0 < M.length := List.length_pos_of_ne_nil hM_ne
  have hlen_sum : (P₁ ++ M ++ P₂).length = L.length + M.length := by
    simp only [List.length_append]
    have h12 : P₁.length + P₂.length = L.length := by rw [← List.length_append, hP₁P₂]
    omega
  omega

private lemma exists_longer_path_of_reversal {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ p.support}) (hpre : (G.induce U).Preconnected)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < p.support.length) {w₁ w₂ : V}
    (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U)
    (hadj₁ : G.Adj p.support[i] w₁) (hadj₂ : G.Adj w₂ p.support[j])
    (hchord : G.Adj p.support[i + 1] p.support[j + 1]) :
    ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length := by
  obtain ⟨Q, hQ, hQU⟩ := exists_path_in_preconnected hpre hw₁ hw₂
  let L := p.support
  have hjL : j + 1 < L.length := hj
  have hL_len : L.length = p.length + 1 := p.length_support
  let M := Q.support
  let L₁₂ := L.take (j + 1)
  let P₁ := L₁₂.take (i + 1)
  let P₂ := L₁₂.drop (i + 1)
  let P₃ := L.drop (j + 1)
  have hL₁₂_len : L₁₂.length = j + 1 := List.length_take_of_le (Nat.le_of_lt hjL)
  have hP₁_ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by simp [P₁, hL₁₂_len])
  have hP₂_ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by simp [P₂, hL₁₂_len]; omega)
  have hP₃_ne : P₃ ≠ [] := List.ne_nil_of_length_pos (by simp [P₃]; omega)
  have hM_ne : M ≠ [] := Q.support_ne_nil
  have hP₁P₂ : P₁ ++ P₂ = L₁₂ := List.take_append_drop (i + 1) L₁₂
  have hL₁₂P₃ : L₁₂ ++ P₃ = L := List.take_append_drop (j + 1) L
  have hP₁_eq : P₁ = L.take (i + 1) := by
    simp [P₁, L₁₂, List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j + 1)]
  have hP₁_last : P₁.getLast hP₁_ne = L[i] := by
    rw [List.getLast_eq_getElem]
    simp only [hP₁_eq, List.getElem_take, List.length_take,
      Nat.min_eq_left (by omega : i + 1 ≤ L.length), Nat.add_sub_cancel]
  have hP₂_head : P₂.head hP₂_ne = L[i + 1] := by
    rw [List.head_eq_getElem]
    simp [P₂, L₁₂, List.getElem_take]
  have hP₂_last : P₂.getLast hP₂_ne = L[j] := by
    rw [List.getLast_eq_getElem]
    simp only [P₂, List.getElem_drop, List.length_drop, hL₁₂_len]
    have hidx : i + 1 + (j + 1 - (i + 1) - 1) = j := by omega
    simp_rw [hidx]
    exact List.getElem_take
  have hP₃_head : P₃.head hP₃_ne = L[j + 1] := by
    rw [List.head_eq_getElem]; simp [P₃]
  have hL_chain : L.IsChain G.Adj := p.isChain_adj_support
  have hL₁₂_chain : L₁₂.IsChain G.Adj := hL_chain.take (j + 1)
  have hP₁_chain : P₁.IsChain G.Adj := hL₁₂_chain.take (i + 1)
  have hP₂_chain : P₂.IsChain G.Adj := hL₁₂_chain.drop (i + 1)
  have hP₂r_chain : P₂.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr ((List.IsChain.iff (R := G.Adj) (S := fun a b ↦ G.Adj b a)
      (fun a b ↦ G.adj_comm a b)).mp hP₂_chain)
  have hP₃_chain : P₃.IsChain G.Adj := hL_chain.drop (j + 1)
  have hPM_chain : (P₁ ++ M).IsChain G.Adj := by
    refine hP₁_chain.append Q.isChain_adj_support fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hP₁_ne, Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head hM_ne, Option.mem_some_iff] at hy
    subst hx hy
    rw [hP₁_last, Q.head_support]
    exact hadj₁
  have hPMR_chain : (P₁ ++ M ++ P₂.reverse).IsChain G.Adj := by
    refine hPM_chain.append hP₂r_chain fun x hx y hy ↦ ?_
    rw [List.getLast?_append_of_ne_nil _ hM_ne, List.getLast?_eq_some_getLast hM_ne,
      Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head (List.reverse_ne_nil_iff.mpr hP₂_ne), Option.mem_some_iff] at hy
    subst hx hy
    rw [Q.getLast_support, List.head_reverse, hP₂_last]
    exact hadj₂
  have hL'_chain : (P₁ ++ M ++ P₂.reverse ++ P₃).IsChain G.Adj := by
    refine hPMR_chain.append hP₃_chain fun x hx y hy ↦ ?_
    have hP₂r_ne : P₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP₂_ne
    rw [List.getLast?_append_of_ne_nil _ hP₂r_ne, List.getLast?_eq_some_getLast hP₂r_ne,
      Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head hP₃_ne, Option.mem_some_iff] at hy
    subst hx hy
    rw [List.getLast_reverse, hP₂_head, hP₃_head]
    exact hchord
  have hL_nodup : (P₁ ++ P₂ ++ P₃).Nodup := by
    rw [hP₁P₂, hL₁₂P₃]; exact hp.support_nodup
  have hP₁P₂_nodup : (P₁ ++ P₂).Nodup := hL_nodup.of_append_left
  have hP₁_nodup : P₁.Nodup := hP₁P₂_nodup.of_append_left
  have hP₂_nodup : P₂.Nodup := hP₁P₂_nodup.of_append_right
  have hP₃_nodup : P₃.Nodup := hL_nodup.of_append_right
  have hP₁P₂_disj : P₁.Disjoint P₂ := List.disjoint_of_nodup_append hP₁P₂_nodup
  have hP₁₂_P₃_disj : (P₁ ++ P₂).Disjoint P₃ := List.disjoint_of_nodup_append hL_nodup
  have hdisj_ML : M.Disjoint L := fun z hzM hzL ↦
    Set.disjoint_left.mp hdisj (hQU z hzM) hzL
  have hmem_L : ∀ z, z ∈ P₁ ∨ z ∈ P₂ ∨ z ∈ P₃ → z ∈ L := fun z hz ↦ by
    rw [← hL₁₂P₃, ← hP₁P₂]; simp only [List.mem_append]; tauto
  have hL'_nodup : (P₁ ++ M ++ P₂.reverse ++ P₃).Nodup := by
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hP₁_nodup, hQ.support_nodup, fun a haP₁ b hbM hab ↦
      hdisj_ML (hab ▸ hbM) (hmem_L a (.inl haP₁))⟩, List.nodup_reverse.mpr hP₂_nodup, ?_⟩,
      hP₃_nodup, ?_⟩
    · intro a ha b hbP₂r hab
      subst hab
      rw [List.mem_reverse] at hbP₂r
      rcases List.mem_append.mp ha with haP₁ | haM
      · exact hP₁P₂_disj haP₁ hbP₂r
      · exact hdisj_ML haM (hmem_L a (.inr (.inl hbP₂r)))
    · intro a ha b hbP₃ hab
      subst hab
      simp only [List.mem_append, List.mem_reverse] at ha
      rcases ha with (haP₁ | haM) | haP₂
      · exact hP₁₂_P₃_disj (List.mem_append_left P₂ haP₁) hbP₃
      · exact hdisj_ML haM (hmem_L a (.inr (.inr hbP₃)))
      · exact hP₁₂_P₃_disj (List.mem_append_right P₁ haP₂) hbP₃
  have hL'_ne : P₁ ++ M ++ P₂.reverse ++ P₃ ≠ [] := by simp [hP₁_ne]
  have hPM_ne : P₁ ++ M ≠ [] := by simp [hP₁_ne]
  have hPMR_ne : P₁ ++ M ++ P₂.reverse ≠ [] := by simp [hP₁_ne]
  have hL'_head : (P₁ ++ M ++ P₂.reverse ++ P₃).head hL'_ne = u := by
    rw [List.head_append_of_ne_nil hPMR_ne, List.head_append_of_ne_nil hPM_ne,
      List.head_append_of_ne_nil hP₁_ne, List.head_eq_getElem]
    simp only [hP₁_eq, List.getElem_take]
    exact p.support_getElem_zero
  have hL'_last : (P₁ ++ M ++ P₂.reverse ++ P₃).getLast hL'_ne = v := by
    rw [List.getLast_append_of_ne_nil _ hP₃_ne, List.getLast_eq_getElem]
    simp only [P₃, List.getElem_drop, List.length_drop]
    have hidx : j + 1 + (L.length - (j + 1) - 1) = p.length := by omega
    simp_rw [hidx]
    exact p.support_getElem_length
  obtain ⟨q, hq, hqlen⟩ := exists_isPath_of_isChain (P₁ ++ M ++ P₂.reverse ++ P₃)
    hL'_ne hL'_chain hL'_nodup hL'_head hL'_last
  refine ⟨q, hq, ?_⟩
  have hM_pos : 0 < M.length := List.length_pos_of_ne_nil hM_ne
  have hlen_sum : (P₁ ++ M ++ P₂.reverse ++ P₃).length = L.length + M.length := by
    simp only [List.length_append, List.length_reverse]
    have h123 : P₁.length + P₂.length + P₃.length = L.length := by
      rw [← List.length_append, hP₁P₂, ← List.length_append, hL₁₂P₃]
    omega
  omega

private lemma not_reachable_induce_compl_attachSet {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (K : (G.induce {x | x ∈ p.support}ᶜ).ConnectedComponent)
    {w₀ y : V} (hw₀ : w₀ ∈ Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ)))
    (hy : y ∈ p.support)
    (hyA : y ∉ {x | x ∈ p.support ∧ ∃ w ∈ Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ)),
      G.Adj x w})
    (hw₀A : w₀ ∉ {x | x ∈ p.support ∧ ∃ w ∈ Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ)),
      G.Adj x w}) :
    ¬ (G.induce {x | x ∈ p.support ∧ ∃ w ∈ Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ)),
      G.Adj x w}ᶜ).Reachable ⟨w₀, hw₀A⟩ ⟨y, hyA⟩ := by
  let U : Set V := Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ))
  let A : Set V := {x | x ∈ p.support ∧ ∃ w ∈ U, G.Adj x w}
  rintro ⟨r⟩
  let emb : G.induce Aᶜ ↪g G := Embedding.induce Aᶜ
  let q : G.Walk w₀ y := r.map emb.toHom
  have hq_not_A : ∀ z ∈ q.support, z ∉ A := fun z hz ↦ by
    have hz' : z ∈ r.support.map emb.toHom := by
      rw [← Walk.support_map emb.toHom r]
      exact hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz'
    exact x.2
  have hy_not_U : y ∉ U := by
    rintro ⟨⟨_, hyc⟩, -, rfl⟩
    exact hyc hy
  obtain ⟨d, hd, haU, hbU⟩ := q.exists_boundary_dart U hw₀ hy_not_U
  have hb_not_A : d.snd ∉ A := hq_not_A d.snd (q.dart_snd_mem_support_of_mem_darts hd)
  by_cases hb_supp : d.snd ∈ p.support
  · exact hb_not_A ⟨hb_supp, d.fst, haU, d.adj.symm⟩
  · obtain ⟨a', haK, ha_eq⟩ := haU
    have hbK : (G.induce {x | x ∈ p.support}ᶜ).connectedComponentMk ⟨d.snd, hb_supp⟩ = K := by
      rw [ConnectedComponent.mem_supp_iff] at haK
      have hadj_ind : (G.induce {x | x ∈ p.support}ᶜ).Adj a' ⟨d.snd, hb_supp⟩ := by
        change G.Adj a'.1 d.snd
        rw [ha_eq]
        exact d.adj
      exact haK ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_ind).symm
    exact hbU ⟨⟨d.snd, hb_supp⟩, hbK, rfl⟩

/-! ### 2. Chvátal–Erdős Hamiltonian-Connectedness Theorem -/

/-- **Chvátal–Erdős Hamiltonian-connectedness theorem** (1972): if a finite simple graph `G`
satisfies `(G.indepNum + 1 : ℕ∞) ≤ G.vertexConnectivity`, then `G` is Hamiltonian-connected. -/
theorem isHamiltonianConnected_of_indepNum_add_one_le_vertexConnectivity
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : (G.indepNum + 1 : ℕ∞) ≤ G.vertexConnectivity) : G.IsHamiltonianConnected := by
  classical
  have := Fintype.ofFinite V
  rw [isHamiltonianConnected_iff]
  intro u v huv
  have : Nonempty V := ⟨u⟩
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  have hconn : G.IsVertexConnected k :=
    (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.le
  have hα : G.indepNum + 1 ≤ k := by
    have h' : ((G.indepNum + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by simpa [hk_eq] using h
    exact Nat.cast_le.mp h'
  have h1_le_α : 1 ≤ G.indepNum := by
    have hs : G.IsIndepSet (({u} : Finset V) : Set V) := by simp
    simpa using hs.card_le_indepNum
  have hk2 : 2 ≤ k := by omega
  have hreach : G.Reachable u v :=
    (hconn.connected (by exact_mod_cast (show k ≠ 0 by omega))).preconnected u v
  let S : Set ℕ := {n | ∃ p : G.Walk u v, p.IsPath ∧ p.length = n}
  have hS_fin : S.Finite := (Set.finite_Iio (Fintype.card V)).subset fun n ⟨p, hp, hn⟩ ↦ by
    rw [Set.mem_Iio, ← hn]; exact hp.length_lt
  obtain ⟨p₀, hp₀⟩ := hreach.exists_isPath
  obtain ⟨m, ⟨p, hp, rfl⟩, hmax_m⟩ := hS_fin.exists_maximal ⟨p₀.length, p₀, hp₀, rfl⟩
  have hmax : ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length := fun q hq ↦ by
    rcases le_total q.length p.length with hle | hge
    · exact hle
    · exact hmax_m ⟨q, hq, rfl⟩ hge
  by_cases hall : ∀ w : V, w ∈ p.support
  · exact ⟨p, hp, hall⟩
  · push Not at hall
    obtain ⟨w₀, hw₀⟩ := hall
    let K := (G.induce {x | x ∈ p.support}ᶜ).connectedComponentMk ⟨w₀, hw₀⟩
    let U : Set V := Subtype.val '' (K.supp : Set ↑({x | x ∈ p.support}ᶜ))
    let A : Set V := {x | x ∈ p.support ∧ ∃ w ∈ U, G.Adj x w}
    have hw₀U : w₀ ∈ U := ⟨⟨w₀, hw₀⟩, rfl, rfl⟩
    have hdisj : Disjoint U {x | x ∈ p.support} := by
      rw [Set.disjoint_left]; rintro _ ⟨⟨_, hw⟩, -, rfl⟩ hmem; exact hw hmem
    have hpre : (G.induce U).Preconnected := by
      rintro ⟨_, ⟨a, haK, rfl⟩⟩ ⟨_, ⟨b, hbK, rfl⟩⟩
      obtain ⟨r⟩ := K.reachable_of_mem_supp haK hbK
      let emb : G.induce {x | x ∈ p.support}ᶜ →g G := (Embedding.induce _).toHom
      refine ⟨(r.map emb).induce U fun z hz ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨q, hq_mem, rfl⟩ := hz
      refine ⟨q, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff, ← haK]
      exact ConnectedComponent.sound (r.reachable_of_mem_support r.start_mem_support hq_mem).symm
    have hnot_consec : ∀ i, (hi : i + 1 < p.support.length) →
        p.support[i]'(Nat.lt_of_succ_lt hi) ∈ A → p.support[i + 1] ∈ A → False := by
      intro i hi ⟨_, w₁, hw₁, hadj₁⟩ ⟨_, w₂, hw₂, hadj₂⟩
      obtain ⟨q, hq, hlt⟩ := exists_longer_path_of_consecutive_attach p hp hdisj hpre hi
        hw₁ hw₂ hadj₁ hadj₂.symm
      exact absurd (hmax q hq) (not_le_of_gt hlt)
    have hp_len_pos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ huv (p.eq_of_length_eq_zero h0)
    have h1_lt_supp : 1 < p.support.length := by rw [p.length_support]; omega
    have hex_notA : ∃ y ∈ p.support, y ∉ A := by
      by_cases h0A : p.support[0] ∈ A
      · refine ⟨p.support[1], List.getElem_mem h1_lt_supp,
        fun h1A ↦ hnot_consec 0 h1_lt_supp h0A h1A⟩
      · exact ⟨p.support[0], List.getElem_mem (by omega), h0A⟩
    obtain ⟨y, hy_supp, hyA⟩ := hex_notA
    have hw₀A : w₀ ∉ A := fun hw ↦ hw₀ hw.1
    have hnot_reach := not_reachable_induce_compl_attachSet p K hw₀U hy_supp hyA hw₀A
    have hk_le_A : k ≤ A.ncard := by
      by_contra! hlt
      have henc : A.encard < (k : ℕ∞) := by
        rw [← Set.coe_ncard_eq_encard]; exact_mod_cast hlt
      exact hnot_reach ((isVertexConnected_iff.mp hconn).2 henc ⟨w₀, hw₀A⟩ ⟨y, hyA⟩)
    let idxSet : Set ℕ :=
      {i | ∃ (hi : i + 1 < p.support.length), p.support[i]'(Nat.lt_of_succ_lt hi) ∈ A}
    let B : Set V := {x | ∃ (i : ℕ) (hi : i ∈ idxSet), p.support[i + 1]'(hi.1) = x}
    have h_inj : ∀ i (hi : i ∈ idxSet) j (hj : j ∈ idxSet),
        p.support[i + 1]'(hi.1) = p.support[j + 1]'(hj.1) → i = j := by
      intro i hi j hj heq
      have hnodup := hp.support_nodup
      have hij : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hA_sub_le : A.ncard - 1 ≤ idxSet.ncard := by
      have hmap : ∀ x, x ∈ A \ {v} → ∃ i ∈ idxSet,
          ∃ (hil : i < p.support.length), p.support[i] = x := by
        rintro x ⟨hxA, hxv⟩
        obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hxA.1
        have hi_lt : i + 1 < p.support.length := by
          have hi_le : i ≤ p.length := by have := p.length_support; omega
          rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
          · have := p.length_support; omega
          · exfalso
            apply hxv
            have hget : p.support[i] = p.support[p.length] := by congr 1
            rw [hget]
            exact p.support_getElem_length
        exact ⟨i, ⟨hi_lt, hxA⟩, hi_len, rfl⟩
      let f : V → ℕ := fun x ↦ if hx : x ∈ A \ {v} then (hmap x hx).choose else 0
      have hf_mem : ∀ x ∈ A \ {v}, f x ∈ idxSet := fun x hx ↦ by
        simp only [f, hx, ↓reduceDIte]
        exact (hmap x hx).choose_spec.1
      have hf_eq : ∀ x (hx : x ∈ A \ {v}),
          ∃ hlt : f x < p.support.length, p.support[f x] = x := fun x hx ↦ by
        simp only [f, hx, ↓reduceDIte]
        exact (hmap x hx).choose_spec.2
      have hf_inj : Set.InjOn f (A \ {v}) := by
        intro x hx y hy hxy
        obtain ⟨hx_lt, hx_eq⟩ := hf_eq x hx
        obtain ⟨hy_lt, hy_eq⟩ := hf_eq y hy
        rw [← hx_eq, ← hy_eq]
        congr 1
      have hidx_fin : idxSet.Finite :=
        (Set.finite_Iio p.support.length).subset fun i hi ↦ Nat.lt_of_succ_lt hi.1
      have hcard1 : (A \ {v}).ncard ≤ idxSet.ncard :=
        Set.ncard_le_ncard_of_injOn f hf_mem hf_inj hidx_fin
      have hcard2 : A.ncard - 1 ≤ (A \ {v}).ncard := by
        by_cases hv : v ∈ A
        · rw [Set.ncard_sdiff_singleton_of_mem hv]
        · have hdiff : A \ {v} = A := Set.sdiff_singleton_eq_self hv
          rw [hdiff]; omega
      exact hcard2.trans hcard1
    have hidx_le_B : idxSet.ncard ≤ B.ncard := by
      let g : ℕ → V := fun i ↦ if hi : i + 1 < p.support.length then p.support[i + 1] else v
      have hmaps : Set.MapsTo g idxSet B := fun i hi ↦
        ⟨i, hi, by simp only [g, hi.1, ↓reduceDIte]⟩
      have g_inj : Set.InjOn g idxSet := fun i hi j hj heq ↦ by
        simp only [g, hi.1, hj.1, ↓reduceDIte] at heq
        exact h_inj i hi j hj heq
      exact Set.ncard_le_ncard_of_injOn g hmaps g_inj (Set.toFinite B)
    have hα_le_B : G.indepNum ≤ B.ncard := by omega
    have hB_indep : G.IsIndepSet B := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne hadj
      have hij : i ≠ j := fun h ↦ by subst h; exact hne rfl
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨_, w₁, hw₁, hadj₁⟩ := hi.2
        obtain ⟨_, w₂, hw₂, hadj₂⟩ := hj.2
        obtain ⟨q, hq, hlen⟩ := exists_longer_path_of_reversal p hp hdisj hpre hlt hj.1
          hw₁ hw₂ hadj₁ hadj₂.symm hadj
        exact absurd (hmax q hq) (not_le_of_gt hlen)
      · obtain ⟨_, w₁, hw₁, hadj₁⟩ := hj.2
        obtain ⟨_, w₂, hw₂, hadj₂⟩ := hi.2
        obtain ⟨q, hq, hlen⟩ := exists_longer_path_of_reversal p hp hdisj hpre hgt hi.1
          hw₁ hw₂ hadj₁ hadj₂.symm hadj.symm
        exact absurd (hmax q hq) (not_le_of_gt hlen)
    have hw₀_not_adj_B : ∀ z ∈ B, ¬ G.Adj w₀ z := by
      rintro _ ⟨i, hi, rfl⟩ hadj
      exact hnot_consec i hi.1 hi.2 ⟨List.getElem_mem hi.1, w₀, hw₀U, hadj.symm⟩
    have hw₀_not_B : w₀ ∉ B := by
      rintro ⟨i, hi, heq⟩
      exact hw₀ (heq ▸ List.getElem_mem hi.1)
    let I : Set V := insert w₀ B
    have hI_indep : G.IsIndepSet (I.toFinset : Set V) := by
      rw [Set.coe_toFinset]
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact hw₀_not_adj_B b hb
      · exact fun h ↦ hw₀_not_adj_B a ha h.symm
      · exact hB_indep ha hb hab
    have hI_card : I.toFinset.card = B.ncard + 1 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact Set.ncard_insert_of_notMem hw₀_not_B (Set.toFinite B)
    have hle_α := hI_indep.card_le_indepNum
    omega

/-! ### 4. Shortest Path Length Bound by `2 * G.indepNum` -/

/-- Every pair of reachable vertices in a finite simple graph is joined by a simple path whose
support has length at most `2 * G.indepNum`. -/
theorem exists_path_support_length_le_two_mul_indepNum
    {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support.length ≤ 2 * G.indepNum := by
  classical
  have := Fintype.ofFinite V
  have hex : ∃ n : ℕ, ∃ p : G.Walk u v, p.IsPath ∧ p.length = n := by
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    exact ⟨p.length, p, hp, rfl⟩
  let m := Nat.find hex
  obtain ⟨p, hp, hpm⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk u v, q.IsPath → p.length ≤ q.length := fun q hq ↦
    hpm ▸ Nat.find_min' hex ⟨q, hq, rfl⟩
  let L := p.support
  have hL_len : L.length = p.length + 1 := p.length_support
  have hno_shortcut : ∀ i j, (hij : i + 2 ≤ j) → (hj : j < L.length) →
      ¬ G.Adj (L[i]'(by omega)) L[j] := by
    intro i j hij hj hadj
    let P₁ := L.take (i + 1)
    let P₂ := L.drop j
    have hP₁_ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by simp [P₁]; omega)
    have hP₂_ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by simp [P₂]; omega)
    have hL_chain : L.IsChain G.Adj := p.isChain_adj_support
    have hP₁P₂_chain : (P₁ ++ P₂).IsChain G.Adj := by
      refine (hL_chain.take (i + 1)).append (hL_chain.drop j) fun x hx y hy ↦ ?_
      rw [List.getLast?_eq_some_getLast hP₁_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hP₂_ne, Option.mem_some_iff] at hy
      subst hx hy
      have hlast : P₁.getLast hP₁_ne = L[i] := by
        rw [List.getLast_eq_getElem]
        simp only [P₁, List.getElem_take, List.length_take,
          Nat.min_eq_left (by omega : i + 1 ≤ L.length), Nat.add_sub_cancel]
      have hhead : P₂.head hP₂_ne = L[j] := by
        rw [List.head_eq_getElem]; simp [P₂]
      rw [hlast, hhead]
      exact hadj
    have hne : P₁ ++ P₂ ≠ [] := by simp [hP₁_ne]
    have hhead : (P₁ ++ P₂).head hne = u := by
      rw [List.head_append_of_ne_nil hP₁_ne, List.head_eq_getElem]
      simp only [P₁, List.getElem_take]
      exact p.support_getElem_zero
    have hlast : (P₁ ++ P₂).getLast hne = v := by
      rw [List.getLast_append_of_ne_nil _ hP₂_ne, List.getLast_eq_getElem]
      simp only [P₂, List.getElem_drop, List.length_drop]
      have hidx : j + (L.length - j - 1) = p.length := by omega
      simp_rw [hidx]
      exact p.support_getElem_length
    let q : G.Walk u v := ((Walk.ofSupport (P₁ ++ P₂) hne hP₁P₂_chain).copy hhead hlast).bypass
    have hq_len : q.length ≤ (P₁ ++ P₂).length - 1 := by
      refine (Walk.length_bypass_le_length _).trans ?_
      rw [Walk.length_copy, Walk.length_ofSupport]
    have hP₁P₂_len : (P₁ ++ P₂).length < L.length := by
      simp only [P₁, P₂, List.length_append, List.length_take, List.length_drop]
      omega
    have hle := hmin q (Walk.bypass_isPath _)
    omega
  let k := (L.length + 1) / 2
  let f : Fin k → V := fun i ↦ L[2 * i.1]'(by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have := (List.Nodup.getElem_inj_iff hp.support_nodup).mp hij
    exact Fin.ext (by omega)
  let S : Finset V := Finset.univ.image f
  have hS_indep : G.IsIndepSet (S : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hno_shortcut (2 * i.1) (2 * j.1) (by omega) (by omega)
    · exact fun hadj ↦ hno_shortcut (2 * j.1) (2 * i.1) (by omega) (by omega) hadj.symm
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hk_le : k ≤ G.indepNum := hS_card ▸ hS_indep.card_le_indepNum
  refine ⟨p, hp, ?_⟩
  change L.length ≤ 2 * G.indepNum
  omega

/-! ### 5. Vertex-Cut Characterization for Non-Complete Graphs -/

/-- Any non-complete finite simple graph with `G.vertexConnectivity ≤ B` admits a partition of
`Finset.univ` into `R`, `U₁`, `U₂` with `R.card ≤ B`, `U₁` and `U₂` nonempty, and no edges between
`U₁` and `U₂`. -/
theorem exists_vertexCut_of_ne_top_of_vertexConnectivity_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) {B : ℕ} (hκ : G.vertexConnectivity ≤ B) :
    ∃ (R U₁ U₂ : Finset V),
      R.card ≤ B ∧ U₁.Nonempty ∧ U₂.Nonempty ∧
      Disjoint R U₁ ∧ Disjoint R U₂ ∧ Disjoint U₁ U₂ ∧
      R ∪ U₁ ∪ U₂ = Finset.univ ∧
      ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v := by
  classical
  obtain ⟨x, y, hxy, hnot_adj⟩ := ne_top_iff_exists_not_adj.mp hne
  have : Nonempty V := ⟨x⟩
  have hnot_conn : ¬ G.IsVertexConnected (B + 1) := fun hconn ↦ by
    have hle : ((B + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
      (isVertexConnected_iff_le_vertexConnectivity (B + 1)).mp hconn
    have hle' : ((B + 1 : ℕ) : ℕ∞) ≤ (B : ℕ∞) := hle.trans hκ
    rw [Nat.cast_le] at hle'
    omega
  by_cases hcard : Fintype.card V ≤ B + 1
  · refine ⟨(Finset.univ.erase x).erase y, {x}, {y}, ?_, ⟨x, by simp⟩, ⟨y, by simp⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hx_mem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
      have hy_mem : y ∈ (Finset.univ : Finset V).erase x := Finset.mem_erase.mpr ⟨hxy.symm, by simp⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem, Finset.card_univ]
      omega
    · simp [Finset.disjoint_singleton_right]
    · simp [Finset.disjoint_singleton_right]
    · simp [Finset.disjoint_singleton_left, hxy]
    · ext z
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      tauto
    · intro u hu v hv
      simp only [Finset.mem_singleton] at hu hv
      subst hu hv
      exact hnot_adj
  · have hcard' : ((B + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast (show B + 1 + 1 ≤ Fintype.card V by omega)
    rw [isVertexConnected_iff] at hnot_conn
    push Not at hnot_conn
    obtain ⟨s, hs_enc, hnot_pre⟩ := hnot_conn hcard'
    have hs_lt : s.ncard < B + 1 := by
      rw [← Set.coe_ncard_eq_encard] at hs_enc
      exact_mod_cast hs_enc
    have hs_fin : s.Finite := Set.toFinite s
    let R := hs_fin.toFinset
    have hR_card : R.card ≤ B := by
      have : R.card = s.ncard := by rw [← Set.ncard_coe_finset]; simp [R]
      omega
    have hnot_pre' : ¬ (G.induce (R : Set V)ᶜ).Preconnected := by
      have hRs : (R : Set V) = s := by simp [R]
      rwa [hRs]
    rw [Preconnected] at hnot_pre'
    push Not at hnot_pre'
    obtain ⟨a, b, hnot_reach⟩ := hnot_pre'
    let U₁ : Finset V := Finset.univ.filter fun w ↦
      ∃ hw : w ∈ (R : Set V)ᶜ, (G.induce (R : Set V)ᶜ).Reachable a ⟨w, hw⟩
    let U₂ : Finset V := Finset.univ.filter fun w ↦
      ∃ hw : w ∈ (R : Set V)ᶜ, ¬ (G.induce (R : Set V)ᶜ).Reachable a ⟨w, hw⟩
    refine ⟨R, U₁, U₂, hR_card, ⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a.2, Reachable.rfl⟩
    · simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b.2, hnot_reach⟩
    · rw [Finset.disjoint_left]
      intro w hwR hwU₁
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and] at hwU₁
      exact hwU₁.1 (Finset.mem_coe.mpr hwR)
    · rw [Finset.disjoint_left]
      intro w hwR hwU₂
      simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and] at hwU₂
      exact hwU₂.1 (Finset.mem_coe.mpr hwR)
    · rw [Finset.disjoint_left]
      intro w hwU₁ hwU₂
      simp only [U₁, U₂, Finset.mem_filter, Finset.mem_univ, true_and] at hwU₁ hwU₂
      obtain ⟨hw₁, hreach⟩ := hwU₁
      obtain ⟨_, hnot⟩ := hwU₂
      exact hnot hreach
    · ext w
      simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hw : w ∈ R
      · exact .inl (.inl hw)
      · have hwc : w ∈ (R : Set V)ᶜ := hw
        by_cases hr : (G.induce (R : Set V)ᶜ).Reachable a ⟨w, hwc⟩
        · exact .inl (.inr ⟨hwc, hr⟩)
        · exact .inr ⟨hwc, hr⟩
    · intro u hu v hv hadj
      simp only [U₁, U₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨hu_c, hru⟩ := hu
      obtain ⟨hv_c, hnrv⟩ := hv
      exact hnrv (hru.trans (Adj.reachable hadj))

/-! ### 6. Vertex-Deletion Connectivity Bounds -/

/-- Deleting a proper vertex finset `U` from a `k`-vertex-connected finite simple graph leaves a
`(k - U.card)`-vertex-connected graph. -/
theorem isVertexConnected_induce_compl_sub {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.IsVertexConnected k) (U : Finset V) (hU : U.card < Fintype.card V) :
    (G.induce (U : Set V)ᶜ).IsVertexConnected (k - U.card) := by
  by_cases hUk : U.card ≤ k
  · have henc : (U : Set V).encard ≤ (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hUk
    have hsub := hG.induce_compl_of_encard_le (Set.toFinite _) henc
    rwa [Set.encard_coe_eq_coe_finsetCard] at hsub
  · have hzero : (k : ℕ∞) - (U.card : ℕ∞) = 0 := by
      rw [← ENat.natCast_sub, show k - U.card = 0 by omega, Nat.cast_zero]
    rw [hzero, isVertexConnected_zero]
    have hex : ∃ x : V, x ∉ U := by
      by_contra! hall
      have hle : Fintype.card V ≤ U.card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ ↦ hall x
      omega
    obtain ⟨x, hx⟩ := hex
    exact ⟨⟨x, hx⟩⟩

/-- Deleting any vertex finset `U` lowers vertex connectivity by at most `U.card`. -/
theorem vertexConnectivity_le_induce_compl_add_card {V : Type*} [Finite V]
    (G : SimpleGraph V) (U : Finset V) :
    G.vertexConnectivity ≤ (G.induce (U : Set V)ᶜ).vertexConnectivity + U.card := by
  have := Fintype.ofFinite V
  by_cases hU : U.card < Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hex : ∃ x : V, x ∉ U := by
      by_contra! hall
      have hle : Fintype.card V ≤ U.card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ ↦ hall x
      omega
    obtain ⟨x, hx⟩ := hex
    have : Nonempty ↑(U : Set V)ᶜ := ⟨⟨x, hx⟩⟩
    obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    have hG : G.IsVertexConnected k :=
      (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.le
    have hsub := isVertexConnected_induce_compl_sub hG U hU
    have hle : ((k - U.card : ℕ) : ℕ∞) ≤ (G.induce (U : Set V)ᶜ).vertexConnectivity :=
      (isVertexConnected_iff_le_vertexConnectivity (k - U.card)).mp hsub
    rw [← hk_eq]
    have hk_le : (k : ℕ∞) ≤ ((k - U.card : ℕ) : ℕ∞) + (U.card : ℕ∞) := by
      exact_mod_cast (show k ≤ (k - U.card) + U.card by omega)
    exact hk_le.trans (by gcongr)
  · have hcard : (Fintype.card V : ℕ∞) ≤ (U.card : ℕ∞) := by
      exact_mod_cast (by omega : Fintype.card V ≤ U.card)
    calc G.vertexConnectivity
        ≤ ENat.card V := G.vertexConnectivity_le_card
      _ = (Fintype.card V : ℕ∞) := ENat.card_eq_coe_fintype_card
      _ ≤ (U.card : ℕ∞) := hcard
      _ ≤ (G.induce (U : Set V)ᶜ).vertexConnectivity + U.card := le_add_self

/-! ### 6. Positive and Negative Witnesses -/

/-- The complete graph on `Fin 4` is Hamiltonian-connected. -/
theorem isHamiltonianConnected_top_fin4 : (⊤ : SimpleGraph (Fin 4)).IsHamiltonianConnected :=
  isHamiltonianConnected_top

/-- The complete bipartite graph `K_{2, 3}` is not Hamiltonian-connected. -/
theorem not_isHamiltonianConnected_completeBipartiteGraph_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsHamiltonianConnected := by
  classical
  intro h
  have hne : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1 := by simp
  obtain ⟨p, hp⟩ := (isHamiltonianConnected_iff_walkIsHamiltonian.mp h) _ _ hne
  have hlen : p.length = 4 := by
    have := hp.length_eq
    simpa using this
  have hadj01 := p.adj_getVert_succ (by omega : 0 < p.length)
  have hadj12 := p.adj_getVert_succ (by omega : 1 < p.length)
  have hadj23 := p.adj_getVert_succ (by omega : 2 < p.length)
  have hadj34 := p.adj_getVert_succ (by omega : 3 < p.length)
  have h0 : (p.getVert 0).isLeft = true := by simp
  have h1 : (p.getVert 1).isLeft = false := by
    cases hx : p.getVert 1 <;> simp_all
  have h2 : (p.getVert 2).isLeft = true := by
    cases hx1 : p.getVert 1 <;> cases hx2 : p.getVert 2 <;> simp_all
  have h3 : (p.getVert 3).isLeft = false := by
    cases hx2 : p.getVert 2 <;> cases hx3 : p.getVert 3 <;> simp_all
  have h4 : (p.getVert 4).isLeft = true := by
    cases hx3 : p.getVert 3 <;> cases hx4 : p.getVert 4 <;> simp_all
  obtain ⟨a₀, ha₀⟩ : ∃ a : Fin 2, p.getVert 0 = Sum.inl a := by
    cases hx : p.getVert 0 <;> simp_all
  obtain ⟨a₂, ha₂⟩ : ∃ a : Fin 2, p.getVert 2 = Sum.inl a := by
    cases hx : p.getVert 2 <;> simp_all
  obtain ⟨a₄, ha₄⟩ : ∃ a : Fin 2, p.getVert 4 = Sum.inl a := by
    cases hx : p.getVert 4 <;> simp_all
  have hinj := hp.isPath.getVert_injOn
  have h0_mem : 0 ∈ {i | i ≤ p.length} := by simp
  have h2_mem : 2 ∈ {i | i ≤ p.length} := by change 2 ≤ p.length; omega
  have h4_mem : 4 ∈ {i | i ≤ p.length} := by change 4 ≤ p.length; omega
  have h02 : a₀ ≠ a₂ := fun heq ↦ by
    have : (0 : ℕ) = 2 := hinj h0_mem h2_mem (by rw [ha₀, ha₂, heq])
    omega
  have h04 : a₀ ≠ a₄ := fun heq ↦ by
    have : (0 : ℕ) = 4 := hinj h0_mem h4_mem (by rw [ha₀, ha₄, heq])
    omega
  have h24 : a₂ ≠ a₄ := fun heq ↦ by
    have : (2 : ℕ) = 4 := hinj h2_mem h4_mem (by rw [ha₂, ha₄, heq])
    omega
  have hcard : ({a₀, a₂, a₄} : Finset (Fin 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h02, h04]), Finset.card_pair h24]
  have hle : ({a₀, a₂, a₄} : Finset (Fin 2)).card ≤ 2 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  omega

end SimpleGraph
