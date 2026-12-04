module

public import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# $\alpha$-Disintegration Core and Luo's Clique Bound

This module develops, under standard Lean axioms, the $\alpha$-disintegration core
(`SimpleGraph.alphaCore`), edge-maximal $C_{\ge k}$-free graphs, the Kopylov–Luo core structure
theorems, the quadratic path-length bound for 2-connected $C_{\ge k}$-free graphs, discrete
convexity of `SimpleGraph.extremalCliqueCount`, and Luo's clique bound (2018) for 2-connected
$C_{\ge k}$-free graphs.

## Main declarations

* `SimpleGraph.alphaCore`, `SimpleGraph.alphaCore_def`,
  `SimpleGraph.subset_alphaCore_of_forall_lt`, `SimpleGraph.forall_lt_degree_alphaCore`,
  `SimpleGraph.alphaCore_anti`, `SimpleGraph.card_cliqueFinset_le_of_alphaCore`,
  `SimpleGraph.card_cliqueFinset_le_of_alphaCore_eq_empty`: the $\alpha$-disintegration core and
  its clique-peeling upper bounds.
* `SimpleGraph.exists_maximal_isLongCycleFree`: every finite $C_{\ge k}$-free graph extends to an
  edge-maximal $C_{\ge k}$-free graph in which every non-adjacent pair is joined by a path of
  length at least $k - 1$.
* `SimpleGraph.isPathGraphFree_of_isVertexConnected_two_of_isLongCycleFree`: every finite
  2-connected $C_{\ge k}$-free graph ($3 \le k$) has no path of length $(k - 2)^2 + 1$.
* `SimpleGraph.isClique_alphaCore_of_maximal`,
  `SimpleGraph.card_alphaCore_le_sub_two_of_maximal`,
  `SimpleGraph.alphaCore_sub_eq_of_maximal`: the Kopylov–Luo core structure theorems for
  edge-maximal 2-connected $C_{\ge k}$-free graphs.
* `SimpleGraph.extremalCliqueCount_le_max_two_half`: discrete convexity of the extremal clique
  count $f_r(n, k, a)$ in $a$.
* `SimpleGraph.card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two`: Luo's
  clique bound (2018) for 2-connected $C_{\ge k}$-free graphs.
* `SimpleGraph.alphaCore_completeGraph_fin_five`, `SimpleGraph.alphaCore_bot_eq_empty`: concrete
  non-vacuity and sharpness witnesses for `SimpleGraph.alphaCore`.
-/

public section

namespace SimpleGraph

/-! ### Part 1: $\alpha$-Disintegration Core and Peeling Bounds -/

section AlphaCore

variable {V : Type*}

/-- The $\alpha$-disintegration core of a finite simple graph `G`: the union of all vertex subsets
`S` in which every vertex has strictly more than `α` neighbors inside `S`. -/
def alphaCore [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℕ) :
    Finset V :=
  (Finset.univ.powerset.filter fun S : Finset V ↦
    ∀ v ∈ S, α < (G.neighborFinset v ∩ S).card).biUnion id

/-- Definitional expansion of `SimpleGraph.alphaCore`. -/
theorem alphaCore_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℕ) :
    G.alphaCore α = (Finset.univ.powerset.filter fun S : Finset V ↦
      ∀ v ∈ S, α < (G.neighborFinset v ∩ S).card).biUnion id := by
  rfl

/-- Every vertex subset `S` of minimum induced degree strictly greater than `α` is contained in
`G.alphaCore α`. -/
theorem subset_alphaCore_of_forall_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℕ} {S : Finset V}
    (hS : ∀ v ∈ S, α < (G.neighborFinset v ∩ S).card) :
    S ⊆ G.alphaCore α := by
  intro v hv
  rw [alphaCore_def, Finset.mem_biUnion]
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩, hv⟩

/-- Every vertex in `G.alphaCore α` has strictly more than `α` neighbors in `G.alphaCore α`. -/
theorem forall_lt_degree_alphaCore [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℕ) :
    ∀ v ∈ G.alphaCore α, α < (G.neighborFinset v ∩ G.alphaCore α).card := by
  intro v hv
  rw [alphaCore_def, Finset.mem_biUnion] at hv
  obtain ⟨S, hS, hvS⟩ := hv
  rw [Finset.mem_filter] at hS
  have hsub : S ⊆ G.alphaCore α := subset_alphaCore_of_forall_lt hS.2
  exact (hS.2 v hvS).trans_le
    (Finset.card_le_card (Finset.inter_subset_inter_left hsub))

/-- `SimpleGraph.alphaCore` is antitone in the degree threshold `α`. -/
theorem alphaCore_anti [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α₁ α₂ : ℕ} (h : α₁ ≤ α₂) :
    G.alphaCore α₂ ⊆ G.alphaCore α₁ :=
  subset_alphaCore_of_forall_lt fun v hv ↦
    lt_of_le_of_lt h (forall_lt_degree_alphaCore G α₂ v hv)

private lemma exists_peel_vertex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℕ} {S : Finset V} (hsub : G.alphaCore α ⊆ S)
    (hne : S ≠ G.alphaCore α) :
    ∃ v ∈ S, v ∉ G.alphaCore α ∧ (G.neighborFinset v ∩ S).card ≤ α := by
  by_contra hall
  push Not at hall
  have hdeg : ∀ v ∈ S, α < (G.neighborFinset v ∩ S).card := by
    intro v hv
    by_cases hvC : v ∈ G.alphaCore α
    · exact (forall_lt_degree_alphaCore G α v hvC).trans_le
        (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
    · exact hall v hv hvC
  exact hne (Finset.Subset.antisymm (subset_alphaCore_of_forall_lt hdeg) hsub)

private lemma card_cliqueFinsetOn_insert_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) {r : ℕ} (hr : 1 ≤ r) :
    (G.cliqueFinsetOn S r).card =
      (G.cliqueFinsetOn (S.erase v) r).card +
        (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).card := by
  let A := G.cliqueFinsetOn (S.erase v) r
  let B := (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).image (insert v)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB ↦ by
    rw [mem_cliqueFinsetOn_iff] at htA
    rcases Finset.mem_image.mp htB with ⟨u, _, rfl⟩
    exact (Finset.mem_erase.mp (htA.1 (Finset.mem_insert_self v u))).1 rfl
  have hunion : G.cliqueFinsetOn S r = A ∪ B := by
    ext t
    simp only [mem_cliqueFinsetOn_iff, Finset.mem_union, A, B, Finset.mem_image]
    constructor
    · rintro ⟨htS, htC⟩
      by_cases hvt : v ∈ t
      · right
        refine ⟨t.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvt⟩
        · intro x hx
          have hxv : x ≠ v := Finset.ne_of_mem_erase hx
          have hxt : x ∈ t := Finset.mem_of_mem_erase hx
          exact Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G v x).mpr (htC.1 hvt hxt hxv.symm), htS hxt⟩
        · exact ⟨htC.1.subset (Finset.erase_subset v t),
            by rw [Finset.card_erase_of_mem hvt, htC.2]⟩
      · left
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvt (h ▸ hx), htS hx⟩, htC⟩
    · rintro (⟨htS, htC⟩ | ⟨u, ⟨huSub, huC⟩, rfl⟩)
      · exact ⟨htS.trans (Finset.erase_subset v S), htC⟩
      · have hvu : v ∉ u := fun hvu ↦
          G.loopless.irrefl v ((mem_neighborFinset G v v).mp (Finset.mem_inter.mp (huSub hvu)).1)
        refine ⟨Finset.insert_subset hv (huSub.trans Finset.inter_subset_right), ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxu <;> rcases hy with rfl | hyv
          · exact absurd rfl hxy
          · exact (mem_neighborFinset G x y).mp (Finset.mem_inter.mp (huSub hyv)).1
          · exact ((mem_neighborFinset G y x).mp (Finset.mem_inter.mp (huSub hxu)).1).symm
          · exact huC.1 hxu hyv hxy
        · rw [Finset.card_insert_of_notMem hvu, huC.2]; omega
  have hinj : Set.InjOn (insert v)
      (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1) : Set (Finset V)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, mem_cliqueFinsetOn_iff] at hu₁ hu₂
    have hv1 : v ∉ u₁ := fun h ↦
      G.loopless.irrefl v ((mem_neighborFinset G v v).mp (Finset.mem_inter.mp (hu₁.1 h)).1)
    have hv2 : v ∉ u₂ := fun h ↦
      G.loopless.irrefl v ((mem_neighborFinset G v v).mp (Finset.mem_inter.mp (hu₂.1 h)).1)
    have her := congrArg (fun s ↦ s.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using her
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

private lemma card_cliqueFinsetOn_le_of_alphaCore [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α r : ℕ} (hr : 1 ≤ r)
    {S : Finset V} (hsub : G.alphaCore α ⊆ S) :
    (G.cliqueFinsetOn S r).card ≤
      (G.cliqueFinsetOn (G.alphaCore α) r).card +
        (S.card - (G.alphaCore α).card) * α.choose (r - 1) := by
  generalize hm : S.card - (G.alphaCore α).card = m
  induction m generalizing S with
  | zero =>
    have hcard_le : S.card ≤ (G.alphaCore α).card := by omega
    have hEq : S = G.alphaCore α := (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
    subst hEq; simp
  | succ m ih =>
    have hne : S ≠ G.alphaCore α := by
      intro hEq; rw [hEq, Nat.sub_self] at hm; omega
    obtain ⟨v, hvS, hvC, hdeg⟩ := exists_peel_vertex hsub hne
    have hsub' : G.alphaCore α ⊆ S.erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hx), hsub hx⟩
    have hm' : (S.erase v).card - (G.alphaCore α).card = m := by
      rw [Finset.card_erase_of_mem hvS]
      have hpos : (G.alphaCore α).card < S.card := by omega
      omega
    have hstep := card_cliqueFinsetOn_insert_eq (G := G) hvS hr
    have hcl_le : (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).card ≤
        α.choose (r - 1) :=
      (card_cliqueFinsetOn_le G _ _).trans (Nat.choose_le_choose _ hdeg)
    have hih := ih hsub' hm'
    rw [hstep]
    calc (G.cliqueFinsetOn (S.erase v) r).card +
            (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).card
        ≤ (G.cliqueFinsetOn (G.alphaCore α) r).card + m * α.choose (r - 1) +
            α.choose (r - 1) := Nat.add_le_add hih hcl_le
      _ = (G.cliqueFinsetOn (G.alphaCore α) r).card + (m + 1) * α.choose (r - 1) := by ring

/-- Peeling bound for `r`-cliques relative to `G.alphaCore α`: for $1 \le r$,
`N_r(G) ≤ N_r(G[alphaCore α]) + (|V| - |alphaCore α|) * α.choose (r - 1)`. -/
theorem card_cliqueFinset_le_of_alphaCore [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α r : ℕ} (hr : 1 ≤ r) :
    (G.cliqueFinset r).card ≤
      (G.cliqueFinsetOn (G.alphaCore α) r).card +
        (Fintype.card V - (G.alphaCore α).card) * α.choose (r - 1) := by
  simpa [card_cliqueFinsetOn_univ] using
    card_cliqueFinsetOn_le_of_alphaCore (G := G) (α := α) hr (Finset.subset_univ _)

private lemma card_cliqueFinsetOn_le_of_alphaCore_eq_empty [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α r : ℕ} (hr : 1 ≤ r)
    (hempty : G.alphaCore α = ∅) {S : Finset V} (hS : α ≤ S.card) :
    (G.cliqueFinsetOn S r).card ≤ α.choose r + (S.card - α) * α.choose (r - 1) := by
  generalize hm : S.card - α = m
  induction m generalizing S with
  | zero =>
    have hcard : S.card = α := by omega
    simpa [hcard] using card_cliqueFinsetOn_le G S r
  | succ m ih =>
    have hne : S ≠ G.alphaCore α := by
      rw [hempty]; intro hEq; rw [hEq, Finset.card_empty] at hm; omega
    obtain ⟨v, hvS, _, hdeg⟩ := exists_peel_vertex (hempty ▸ Finset.empty_subset S) hne
    have hS' : α ≤ (S.erase v).card := by rw [Finset.card_erase_of_mem hvS]; omega
    have hm' : (S.erase v).card - α = m := by rw [Finset.card_erase_of_mem hvS]; omega
    have hstep := card_cliqueFinsetOn_insert_eq (G := G) hvS hr
    have hcl_le : (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).card ≤
        α.choose (r - 1) :=
      (card_cliqueFinsetOn_le G _ _).trans (Nat.choose_le_choose _ hdeg)
    have hih := ih hS' hm'
    rw [hstep]
    calc (G.cliqueFinsetOn (S.erase v) r).card +
            (G.cliqueFinsetOn (G.neighborFinset v ∩ S) (r - 1)).card
        ≤ α.choose r + m * α.choose (r - 1) + α.choose (r - 1) := Nat.add_le_add hih hcl_le
      _ = α.choose r + (m + 1) * α.choose (r - 1) := by ring

/-- Stronger peeling bound when `G.alphaCore α = ∅` and `α ≤ |V|`: for $1 \le r$,
`N_r(G) ≤ α.choose r + (|V| - α) * α.choose (r - 1)`. -/
theorem card_cliqueFinset_le_of_alphaCore_eq_empty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α r : ℕ} (hr : 1 ≤ r)
    (hempty : G.alphaCore α = ∅) (hα : α ≤ Fintype.card V) :
    (G.cliqueFinset r).card ≤ α.choose r + (Fintype.card V - α) * α.choose (r - 1) := by
  have hcard : α ≤ (Finset.univ : Finset V).card := by simpa using hα
  simpa [card_cliqueFinsetOn_univ] using
    card_cliqueFinsetOn_le_of_alphaCore_eq_empty (G := G) (α := α) hr hempty hcard

end AlphaCore

/-! ### Part 2: Maximal $C_{\ge k}$-Free Extension and 2-Connected Path Bound -/

section MaximalAndPathBound

variable {V : Type*}

private lemma isPath_append_of_inter_eq {G : SimpleGraph V} {a b c : V}
    {P : G.Walk a b} {Q : G.Walk b c} (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
  subst hzw
  exact hQ.start_notMem_tail_support (hinter z hzP (List.mem_of_mem_tail hwQ) ▸ hwQ)

private lemma isPath_concat_of_notMem {G : SimpleGraph V} {a b c : V}
    {P : G.Walk a b} (hP : P.IsPath) (hbc : G.Adj b c) (hc : c ∉ P.support) :
    (P.concat hbc).IsPath := by
  rw [Walk.concat_eq_append]
  refine isPath_append_of_inter_eq hP (Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc.ne]))
    fun z hzP hzQ ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzQ
      exact hzQ.elim id fun h ↦ absurd (h ▸ hzP) hc

private lemma length_eq_one_of_mem_edges_endpoints {G : SimpleGraph V} {x y : V}
    {P : G.Walk x y} (hP : P.IsPath) (he : s(x, y) ∈ P.edges) : P.length = 1 := by
  cases P with
  | nil => simp at he
  | @cons _ w _ h P' =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with hxy | he'
    · rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · cases P' with
        | nil => simp
        | cons _ P'' =>
          have hnd := hP.of_cons.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact absurd (Walk.end_mem_support P'') hnd.1
      · exact absurd rfl h.ne
    · have hnd := hP.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact absurd (Walk.fst_mem_support_of_mem_edges P' he') hnd.1

private lemma isCycle_append_reverse_of_disjoint {G : SimpleGraph V} {x y : V}
    {P Q : G.Walk x y} (hP : P.IsPath) (hQ : Q.IsPath) (hxy : x ≠ y)
    (hdisj : ∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y)
    (hlen : 3 ≤ P.length + Q.length) : (P.append Q.reverse).IsCycle := by
  have hQrev : Q.reverse.IsPath := hQ.reverse
  have htrail : (P.append Q.reverse).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hP.isTrail.edges_nodup, hQrev.isTrail.edges_nodup, fun e heP e' heQ heq ↦ ?_⟩
    subst heq; rw [Walk.edges_reverse, List.mem_reverse] at heQ
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (Walk.adj_of_mem_edges P heP).ne
      have hse : s(a, b) = s(x, y) := by
        rcases hdisj a (Walk.fst_mem_support_of_mem_edges P heP)
            (Walk.fst_mem_support_of_mem_edges Q heQ) with rfl | rfl <;>
        rcases hdisj b (Walk.snd_mem_support_of_mem_edges P heP)
            (Walk.snd_mem_support_of_mem_edges Q heQ) with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      rw [hse] at heP heQ
      have := length_eq_one_of_mem_edges_endpoints hP heP
      have := length_eq_one_of_mem_edges_endpoints hQ heQ; omega
  have hne : P.append Q.reverse ≠ Walk.nil := fun hnil ↦ by
    have h0 : (P.append Q.reverse).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append, Walk.length_reverse] at h0; omega
  have hsupp : (P.append Q.reverse).support.tail.Nodup := by
    have hP_eq : P.support = x :: P.support.tail := by cases P <;> simp
    have htail : (P.append Q.reverse).support.tail =
        P.support.tail ++ Q.reverse.support.tail := by
      conv_lhs => rw [Walk.support_append, hP_eq, List.cons_append, List.tail_cons]
    rw [htail, List.nodup_append]
    refine ⟨hP.support_nodup.tail, hQrev.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
    subst hzw
    rcases hdisj z (List.mem_of_mem_tail hzP)
        (by simpa [Walk.support_reverse] using List.mem_of_mem_tail hwQ) with rfl | rfl
    · exact hP.start_notMem_tail_support hzP
    · exact hQrev.start_notMem_tail_support hwQ
  exact ⟨⟨htrail, hne⟩, hsupp⟩

private lemma exists_longest_path_between [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (hex : ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.IsPath) :
    ∃ (u : V) (_ : u ∈ A) (v : V) (_ : v ∈ B) (p : G.Walk u v),
      p.IsPath ∧ ∀ ⦃x y : V⦄, x ∈ A → y ∈ B → ∀ (q : G.Walk x y), q.IsPath →
        q.length ≤ p.length := by
  classical
  have := Fintype.ofFinite V
  let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m ↦
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.IsPath ∧ p.length = m
  have hLne : L.Nonempty := by
    obtain ⟨u, hu, v, hv, p, hp⟩ := hex
    refine ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u, hu, v, hv, p, hp, rfl⟩⟩
    have hlen : p.length < Fintype.card V := hp.length_lt
    omega
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image L id hLne
  rw [Finset.mem_filter] at hm
  obtain ⟨u, hu, v, hv, p, hp, rfl⟩ := hm.2
  refine ⟨u, hu, v, hv, p, hp, fun x y hx hy q hq ↦ ?_⟩
  have hqmem : q.length ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hq.length_lt; omega), x, hx, y, hy, q, hq, rfl⟩
  exact hmax q.length hqmem

private lemma exists_walk_of_list_adj {G : SimpleGraph V} (l : List V) (hl : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl), p.support = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => exact ⟨.nil, rfl⟩
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil _ _
      obtain ⟨q, hq⟩ := ih htne fun i hi ↦ hadj (i + 1) (by simp at hi ⊢; omega)
      have hab : G.Adj a b := hadj 0 (by simp)
      have hhd : (b :: t').head htne = b := rfl
      have hgl : (b :: t').getLast htne = (a :: b :: t').getLast hl := (List.getLast_cons htne).symm
      let q' : G.Walk b ((a :: b :: t').getLast hl) := q.copy hhd hgl
      refine ⟨(Walk.cons hab q').copy rfl rfl, ?_⟩
      change (Walk.cons hab q').support = a :: b :: t'
      rw [Walk.support_cons, Walk.support_copy, hq]

private lemma exists_clique_path {G : SimpleGraph V} {H : Finset V}
    (hcl : G.IsClique (H : Set V)) {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = H.card - 1 ∧ ∀ z, z ∈ p.support ↔ z ∈ H := by
  classical
  let M : Finset V := (H.erase x).erase y
  let l : List V := x :: M.toList ++ [y]
  have hM_nd : M.toList.Nodup := Finset.nodup_toList M
  have hxM : x ∉ M.toList := by simp [M]
  have hyM : y ∉ M.toList := by simp [M]
  have hl_nd : l.Nodup := by
    simp only [l, List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton,
      List.nodup_append, not_or]
    refine ⟨⟨hxM, hxy⟩, hM_nd, by simp, fun a ha b hb ↦ ?_⟩
    subst hb; exact fun h ↦ hyM (h ▸ ha)
  have hl_mem : ∀ z, z ∈ l ↔ z ∈ H := by
    intro z
    simp only [l, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      Finset.mem_toList, M, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, _, hzH⟩ | rfl)
      · exact hx
      · exact hzH
      · exact hy
    · intro hzH
      by_cases h1 : z = x
      · exact Or.inl h1
      · by_cases h2 : z = y
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨h2, h1, hzH⟩)
  have hl_ne : l ≠ [] := by simp [l]
  have hl_head : l.head hl_ne = x := by simp [l]
  have hl_last : l.getLast hl_ne = y := by simp [l]
  have hl_adj : ∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1] := fun i hi ↦ by
    have hne : l[i] ≠ l[i + 1] := fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hl_nd).mp heq; omega
    exact hcl ((hl_mem _).mp (List.getElem_mem _)) ((hl_mem _).mp (List.getElem_mem _)) hne
  obtain ⟨p₀, hp₀⟩ := exists_walk_of_list_adj l hl_ne hl_adj
  let p : G.Walk x y := p₀.copy hl_head hl_last
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def]; simpa [p, hp₀] using hl_nd
  · have hlen : p.support.length = p.length + 1 := Walk.length_support p
    have hl_len : l.length = H.card := by
      simp only [l, List.cons_append, List.length_cons, List.length_append, List.length_nil,
        Finset.length_toList, M]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx]
      have h2 : 2 ≤ H.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
      omega
    have hsup : p.support = l := by simpa [p] using hp₀
    rw [hsup, hl_len] at hlen; omega
  · intro z; simpa [p, hp₀] using hl_mem z

private lemma exists_clique_cycle {G : SimpleGraph V} {H : Finset V}
    (hcl : G.IsClique (H : Set V)) (h3 : 3 ≤ H.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = H.card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
  obtain ⟨p, hp, hplen, _⟩ := exists_clique_path hcl hx hy hxy
  have hxy_adj : G.Adj x y := hcl hx hy hxy
  let Q : G.Walk x y := Walk.cons hxy_adj .nil
  have hQ : Q.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy])
  refine ⟨x, p.append Q.reverse, isCycle_append_reverse_of_disjoint hp hQ hxy
    (fun z _ hzQ ↦ by simpa [Q] using hzQ) (by simp [Q, hplen]; omega), ?_⟩
  simp [Q, hplen]; omega

private lemma exists_shortest_path_to_finset {G : SimpleGraph V}
    {S : Finset V} {w : V} (hw : w ∉ S) (hex : ∃ x ∈ S, G.Reachable w x) :
    ∃ (x : V) (_ : x ∈ S) (p : G.Walk w x),
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ z ∈ p.support, z ∈ S → z = x := by
  classical
  have hexP : ∃ n, ∃ x ∈ S, ∃ p : G.Walk w x, p.IsPath ∧ p.length = n := by
    obtain ⟨x, hx, hr⟩ := hex
    obtain ⟨p, hp⟩ := hr.exists_isPath
    exact ⟨p.length, x, hx, p, hp, rfl⟩
  obtain ⟨x, hxS, p, hp, hplen⟩ := Nat.find_spec hexP
  refine ⟨x, hxS, p, hp, ?_, ?_⟩
  · cases p with
    | nil => exact absurd hxS hw
    | cons _ _ => simp
  · intro z hzp hzS
    by_contra hzx
    let q := p.takeUntil z hzp
    have hq : q.IsPath := hp.takeUntil hzp
    have hqlt : q.length < p.length := by
      have hlen := congrArg Walk.length (Walk.take_spec p hzp)
      rw [Walk.length_append] at hlen
      have hdrop_pos : 0 < (p.dropUntil z hzp).length := by
        generalize hd : p.dropUntil z hzp = d
        cases d with
        | nil => exact absurd rfl hzx
        | cons _ _ => simp
      dsimp only [q]; omega
    exact Nat.find_min hexP (hplen ▸ hqlt) ⟨z, hzS, q, hq, rfl⟩

private lemma drop_last_edge_of_mem_edges {H : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    ∀ {a : V} (q : H.Walk a u), q.IsPath → s(u, v) ∈ q.edges →
      ∃ q' : H.Walk a v, q'.IsPath ∧ q.length = q'.length + 1 ∧
        s(u, v) ∉ q'.edges ∧ ∀ z ∈ q'.support, z ∈ q.support ∧ z ≠ u := by
  intro a q hq heq
  induction q with
  | nil => simp at heq
  | @cons a b u hab q' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at heq
    rcases heq with hfirst | htail
    · rcases Sym2.eq_iff.mp hfirst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        have hnd := hq.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 q'.end_mem_support
      · cases q' with
        | nil =>
          refine ⟨.nil, Walk.IsPath.nil, rfl, by simp, fun z hz ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact ⟨Walk.start_mem_support _, huv.symm⟩
        | cons _ q'' =>
          exfalso
          have hnd := hq.of_cons.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 q''.end_mem_support
    · obtain ⟨r, hr, hrlen, hnot, hsupp⟩ := ih huv hq.of_cons htail
      have hanot : a ∉ r.support := fun ha ↦ by
        have hnd := hq.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hsupp a ha).1
      have hne_edge : s(a, b) ≠ s(u, v) := by
        intro he
        have ha_ne : a ≠ u := fun h ↦ by
          have hnd := hq.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (h ▸ q'.end_mem_support)
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, _⟩
        · exact ha_ne h1
        · have hnd := hq.isTrail.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (he ▸ htail)
      refine ⟨Walk.cons hab r, Walk.IsPath.cons hr hanot, by simp [hrlen], ?_, ?_⟩
      · rw [Walk.edges_cons, List.mem_cons, not_or]; exact ⟨hne_edge.symm, hnot⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · refine ⟨Walk.start_mem_support _, fun h ↦ ?_⟩
          have hnd := hq.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (h ▸ q'.end_mem_support)
        · exact ⟨List.mem_cons_of_mem _ (hsupp z hzr).1, (hsupp z hzr).2⟩

/-- Every finite $C_{\ge k}$-free graph `G` extends to a $C_{\ge k}$-free supergraph `G'` in which
every pair of distinct non-adjacent vertices is joined by a simple path of length at least
`k - 1`. -/
theorem exists_maximal_isLongCycleFree [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hcyc : G.IsLongCycleFree k) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G ≤ G' ∧ G'.IsLongCycleFree k ∧
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G'.Adj u v → ∃ p : G'.Walk u v, p.IsPath ∧ k - 1 ≤ p.length := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ G ≤ H ∧ H.IsLongCycleFree k
  have hSne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hcyc⟩⟩
  obtain ⟨G', hG'mem, hG'max⟩ := Finset.exists_max_image S (fun H ↦ H.edgeSet.ncard) hSne
  rw [Finset.mem_filter] at hG'mem
  obtain ⟨hGG', hG'cyc⟩ := hG'mem.2
  refine ⟨G', inferInstance, hGG', hG'cyc, ?_⟩
  intro u v huv hadj
  let H : SimpleGraph V := G' ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hG'H : G' ≤ H := le_sup_left
  have hH_not : ¬ H.IsLongCycleFree k := by
    intro hHcyc
    have hHmem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGG'.trans hG'H, hHcyc⟩
    have hle := hG'max H hHmem
    have hss : G'.edgeSet ⊂ H.edgeSet := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨edgeSet_mono hG'H, fun heq ↦ ?_⟩
      have huvH : s(u, v) ∈ H.edgeSet := by
        rw [mem_edgeSet]; exact Or.inr ⟨Set.mem_singleton _, huv⟩
      rw [← heq, mem_edgeSet] at huvH
      exact hadj huvH
    exact not_lt_of_ge hle (Set.ncard_lt_ncard hss (Set.toFinite H.edgeSet))
  rw [isLongCycleFree_def] at hH_not
  push Not at hH_not
  obtain ⟨w, c, hc, hclen⟩ := hH_not
  have hemem : s(u, v) ∈ c.edges := by
    by_contra hnot
    have hsub : ∀ e ∈ c.edges, e ∈ G'.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet]
        rcases c.adj_of_mem_edges he with h1 | ⟨h2, _⟩
        · exact h1
        · exact absurd (Set.mem_singleton_iff.mp h2 ▸ he) hnot
    let c' : G'.Walk w w := c.transfer G' hsub
    have hc' : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [Walk.edges_transfer]; exact hc.isTrail.edges_nodup
      · intro hnil
        have hlen0 : c.length = 0 := by
          rw [← Walk.length_transfer c hsub]
          change c'.length = 0
          rw [hnil]; rfl
        have := hc.three_le_length; omega
      · rw [Walk.support_transfer]; exact hc.support_nodup
    have hc'len : c'.length = c.length := Walk.length_transfer _ _
    exact not_lt_of_ge (hc'len ▸ hclen) (hG'cyc c' hc')
  have hmem_u : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c hemem
  let c_u : H.Walk u u := c.rotate u hmem_u
  have hc_u : c_u.IsCycle := hc.rotate hmem_u
  have hc_ulen : c_u.length = c.length := by
    have h1 := congrArg Walk.length (Walk.take_spec c hmem_u)
    rw [Walk.length_append] at h1
    change ((c.dropUntil u hmem_u).append (c.takeUntil u hmem_u)).length = c.length
    rw [Walk.length_append]; omega
  have hemem_u : s(u, v) ∈ c_u.edges := by
    have h1 := congrArg Walk.edges (Walk.take_spec c hmem_u)
    rw [Walk.edges_append] at h1
    rw [← h1, List.mem_append] at hemem
    change s(u, v) ∈ ((c.dropUntil u hmem_u).append (c.takeUntil u hmem_u)).edges
    rw [Walk.edges_append, List.mem_append]
    exact hemem.symm
  have hpos_v : ∀ (c₀ : H.Walk u u), c₀.IsCycle → s(u, v) ∈ c₀.edges →
      ∃ p : G'.Walk u v, p.IsPath ∧ c₀.length - 1 ≤ p.length := by
    intro c₀ hc₀ he0
    cases c₀ with
    | nil => exact absurd rfl hc₀.ne_nil
    | @cons _ w₁ _ hadj1 rest =>
      by_cases hw1 : w₁ = v
      · rcases hw1 with rfl
        have hnot_rest : s(u, w₁) ∉ rest.edges := by
          have hnd := hc₀.isTrail.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hsub : ∀ e ∈ rest.edges, e ∈ G'.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            rw [mem_edgeSet]
            rcases rest.adj_of_mem_edges he with h1 | ⟨h2, _⟩
            · exact h1
            · exact absurd (Set.mem_singleton_iff.mp h2 ▸ he) hnot_rest
        let p' : G'.Walk w₁ u := rest.transfer G' hsub
        refine ⟨p'.reverse, ?_, ?_⟩
        · have hp_rest : rest.IsPath := by
            simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc₀).1
          have hp' : p'.IsPath := by
            rw [Walk.isPath_def, Walk.support_transfer]; exact hp_rest.support_nodup
          exact hp'.reverse
        · rw [Walk.length_reverse, Walk.length_transfer]; simp
      · have hnot_head : s(u, w₁) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hw1 h
          · exact huv h1
        have he_rest : s(u, v) ∈ rest.edges := by
          simp only [Walk.edges_cons, List.mem_cons] at he0
          exact he0.resolve_left hnot_head.symm
        have hp_rest : rest.IsPath := by
          simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc₀).1
        obtain ⟨r, hr, hrlen, hnot_r, hsupp_r⟩ :=
          drop_last_edge_of_mem_edges huv rest hp_rest he_rest
        let fullH : H.Walk u v := Walk.cons hadj1 r
        have hfull_path : fullH.IsPath :=
          Walk.IsPath.cons hr fun hu ↦ (hsupp_r u hu).2 rfl
        have hnot_full : s(u, v) ∉ fullH.edges := by
          change s(u, v) ∉ s(u, w₁) :: r.edges
          rw [List.mem_cons, not_or]
          exact ⟨hnot_head.symm, hnot_r⟩
        have hsub : ∀ e ∈ fullH.edges, e ∈ G'.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            rw [mem_edgeSet]
            rcases fullH.adj_of_mem_edges he with h1 | ⟨h2, _⟩
            · exact h1
            · exact absurd (Set.mem_singleton_iff.mp h2 ▸ he) hnot_full
        let p' : G'.Walk u v := fullH.transfer G' hsub
        refine ⟨p', ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_transfer]; exact hfull_path.support_nodup
        · rw [Walk.length_transfer]; simp [fullH, hrlen]
  obtain ⟨p, hp, hplen⟩ := hpos_v c_u hc_u hemem_u
  exact ⟨p, hp, by omega⟩

private lemma getVert_inj_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    p.getVert i = p.getVert j ↔ i = j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma pathSeg_exists {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ r : G.Walk (p.getVert i) (p.getVert j), r.IsPath ∧ r.length = j - i ∧
      ∀ z, z ∈ r.support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ z = p.getVert m := by
  generalize hd : j - i = d
  induction d generalizing j with
  | zero =>
    have hji : j = i := by omega
    rcases hji with rfl
    refine ⟨.nil, Walk.IsPath.nil, rfl, fun z ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton]
    exact ⟨fun hz ↦ ⟨j, le_rfl, le_rfl, hz⟩, fun ⟨m, h1, h2, hm⟩ ↦ by
      have : m = j := by omega
      subst this; exact hm⟩
  | succ d ih =>
    have hj_pos : 1 ≤ j := by omega
    obtain ⟨r, hr, hrlen, hrsupp⟩ := ih (j := j - 1) (by omega) (by omega) (by omega)
    have hadj : G.Adj (p.getVert (j - 1)) (p.getVert j) := by
      have hstep := p.adj_getVert_succ (show j - 1 < p.length by omega)
      have hEq : j - 1 + 1 = j := by omega
      rwa [hEq] at hstep
    have hnot : p.getVert j ∉ r.support := by
      rw [hrsupp]; rintro ⟨m, h1, h2, heq⟩
      have := (getVert_inj_of_isPath hp hj (by omega)).mp heq; omega
    refine ⟨r.concat hadj, isPath_concat_of_notMem hr hadj hnot, by simp [hrlen],
      fun z ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, hrsupp]
    constructor
    · rintro (⟨m, h1, h2, rfl⟩ | rfl)
      · exact ⟨m, h1, by omega, rfl⟩
      · exact ⟨j, by omega, le_rfl, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases hm : m ≤ j - 1
      · exact Or.inl ⟨m, h1, hm, rfl⟩
      · exact Or.inr (by congr 1; omega)

private lemma length_pos_of_ne_endpoints {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hab
  | cons _ _ => simp

private lemma path_index_diff_le_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {M : ℕ}
    (hchord : ∀ ⦃c d : ℕ⦄, c ≤ p.length → d ≤ p.length →
      ∀ (r : G.Walk (p.getVert c) (p.getVert d)), r.IsPath → 1 ≤ r.length →
        (∀ z ∈ r.support, z ∈ p.support → z = p.getVert c ∨ z = p.getVert d) →
        max c d - min c d ≤ M) :
    ∀ (n : ℕ) ⦃a b : ℕ⦄, a ≤ p.length → b ≤ p.length →
      ∀ (q : G.Walk (p.getVert a) (p.getVert b)), q.IsPath → q.length = n →
        max a b - min a b ≤ n * M := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb q hq hqlen
    by_cases hn0 : n = 0
    · subst hn0
      have heq : p.getVert a = p.getVert b :=
        (Walk.getVert_zero q).symm.trans
          ((congrArg q.getVert hqlen.symm).trans (Walk.getVert_length q))
      have hab : a = b := (getVert_inj_of_isPath hp ha hb).mp heq
      subst hab; simp
    · by_cases hint : ∃ z ∈ q.support, z ∈ p.support ∧ z ≠ p.getVert a ∧ z ≠ p.getVert b
      · obtain ⟨z, hzq, hzp, hza, hzb⟩ := hint
        obtain ⟨m, hm_le, rfl⟩ : ∃ m ≤ p.length, z = p.getVert m := by
          rw [List.mem_iff_getElem] at hzp
          obtain ⟨m, hm, rfl⟩ := hzp
          have hm' : m ≤ p.length := by rw [Walk.length_support] at hm; omega
          exact ⟨m, hm', (Walk.getVert_eq_support_getElem p hm').symm⟩
        let qL := q.takeUntil (p.getVert m) hzq
        let qR := q.dropUntil (p.getVert m) hzq
        have hlen_sum : qL.length + qR.length = n := by
          have := congrArg Walk.length (Walk.take_spec q hzq)
          rw [Walk.length_append] at this; dsimp only [qL, qR]; omega
        have hqL_pos : 1 ≤ qL.length := length_pos_of_ne_endpoints qL hza.symm
        have hqR_pos : 1 ≤ qR.length := length_pos_of_ne_endpoints qR hzb
        have h1 := ih qL.length (by omega) ha hm_le qL (hq.takeUntil hzq) rfl
        have h2 := ih qR.length (by omega) hm_le hb qR (hq.dropUntil hzq) rfl
        have htri : max a b - min a b ≤ (max a m - min a m) + (max m b - min m b) := by omega
        calc max a b - min a b
            ≤ (max a m - min a m) + (max m b - min m b) := htri
          _ ≤ qL.length * M + qR.length * M := Nat.add_le_add h1 h2
          _ = n * M := by rw [← Nat.add_mul, hlen_sum]
      · push Not at hint
        have h1 : max a b - min a b ≤ M := hchord ha hb q hq (by omega) fun z hzq hzp ↦ by
          by_cases hza : z = p.getVert a
          · exact Or.inl hza
          · exact Or.inr (hint z hzq hzp hza)
        have hle : 1 * M ≤ n * M := Nat.mul_le_mul_right M (by omega)
        omega

/-- Every finite 2-connected $C_{\ge k}$-free graph ($3 \le k$) has no simple path of length
$(k - 2)^2 + 1$. -/
theorem isPathGraphFree_of_isVertexConnected_two_of_isLongCycleFree [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (h2 : G.IsVertexConnected 2)
    (hcyc : G.IsLongCycleFree k) :
    G.IsPathGraphFree ((k - 2) * (k - 2) + 1) := by
  intro u v p hp
  by_contra hbig
  push Not at hbig
  have hp_pos : 1 ≤ p.length := by omega
  have huv : u ≠ v := by
    intro h; subst h
    have hnd := hp.support_nodup
    cases p with
    | nil => simp at hp_pos
    | cons _ q =>
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q.end_mem_support
  have hcard : 2 < Nat.card V := by
    have h3 : 2 + 1 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
    omega
  obtain ⟨P, hPinj, hPpath, hPdisj⟩ :=
    (isVertexConnected_iff_forall_exists_paths (G := G) hcard).mp h2 u v huv
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by simp
  have hcyc_q : ((P 0).append (P 1).reverse).IsCycle :=
    (hPdisj h01).isCycle_append_reverse (hPpath 0) (hPpath 1) fun heq ↦ h01 (hPinj heq)
  have hq_lt : ((P 0).append (P 1).reverse).length < k := hcyc _ hcyc_q
  rw [Walk.length_append, Walk.length_reverse] at hq_lt
  have hq1_pos : 1 ≤ (P 1).length := length_pos_of_ne_endpoints (P 1) huv
  have hq0_le : (P 0).length ≤ k - 2 := by omega
  have hchord : ∀ ⦃c d : ℕ⦄, c ≤ p.length → d ≤ p.length →
      ∀ (r : G.Walk (p.getVert c) (p.getVert d)), r.IsPath → 1 ≤ r.length →
        (∀ z ∈ r.support, z ∈ p.support → z = p.getVert c ∨ z = p.getVert d) →
        max c d - min c d ≤ k - 2 := by
    intro c d hc hd r hr hrpos hinter
    by_contra hgt
    push Not at hgt
    have hcd_ne : c ≠ d := by omega
    have hv_ne : p.getVert c ≠ p.getVert d := fun h ↦ hcd_ne ((getVert_inj_of_isPath hp hc hd).mp h)
    obtain ⟨seg, hseg, hseglen, hsegsupp⟩ :=
      pathSeg_exists hp (min_le_max (a := c) (b := d)) (max_le hc hd)
    have hseg_walk : ∃ p' : G.Walk (p.getVert c) (p.getVert d),
        p'.IsPath ∧ p'.length = max c d - min c d ∧
        ∀ z ∈ p'.support, z ∈ p.support := by
      by_cases hle : c ≤ d
      · have hmin : min c d = c := min_eq_left hle
        have hmax : max c d = d := max_eq_right hle
        refine ⟨seg.copy (congrArg p.getVert hmin) (congrArg p.getVert hmax),
          by simpa using hseg, by simpa using hseglen, fun z hz ↦ ?_⟩
        rw [Walk.support_copy, hsegsupp] at hz
        obtain ⟨m, _, _, rfl⟩ := hz
        exact p.getVert_mem_support m
      · have hmin : min c d = d := min_eq_right (le_of_not_ge hle)
        have hmax : max c d = c := max_eq_left (le_of_not_ge hle)
        refine ⟨seg.reverse.copy (congrArg p.getVert hmax) (congrArg p.getVert hmin),
          by simpa using hseg.reverse, by simpa [Walk.length_reverse] using hseglen,
          fun z hz ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, hsegsupp] at hz
        obtain ⟨m, _, _, rfl⟩ := hz
        exact p.getVert_mem_support m
    obtain ⟨p', hp', hp'len, hp'sub⟩ := hseg_walk
    have hcyc_pr : (p'.append r.reverse).IsCycle :=
      isCycle_append_reverse_of_disjoint hp' hr hv_ne
        (fun z hzp' hzr ↦ hinter z hzr (hp'sub z hzp')) (by omega)
    have hlen_pr : k ≤ (p'.append r.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse]; omega
    exact not_lt_of_ge hlen_pr (hcyc _ hcyc_pr)
  let q₀' : G.Walk (p.getVert 0) (p.getVert p.length) :=
    (P 0).copy (Walk.getVert_zero p).symm (Walk.getVert_length p).symm
  have hbound := path_index_diff_le_of_isPath hp hchord q₀'.length (Nat.zero_le _) le_rfl
    q₀' (by simpa [q₀'] using hPpath 0) rfl
  have hq0'_len : q₀'.length = (P 0).length := Walk.length_copy _ _ _
  rw [hq0'_len] at hbound
  have hmul : (P 0).length * (k - 2) ≤ (k - 2) * (k - 2) := Nat.mul_le_mul_right _ hq0_le
  have hdiff : max 0 p.length - min 0 p.length = p.length := by simp
  omega

end MaximalAndPathBound

/-! ### Part 3: Kopylov–Luo Core Theorem, Convexity, and Luo's Bound -/

section KopylovLuoBound

variable {V : Type*}

/-- **Kopylov–Luo Core Clique Theorem**: in an edge-maximal 2-connected $C_{\ge k}$-free graph
($5 \le k$), the $\lfloor (k - 1) / 2 \rfloor$-disintegration core is a clique. -/
theorem isClique_alphaCore_of_maximal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (h2 : G.IsVertexConnected 2)
    (hcyc : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length) :
    G.IsClique (G.alphaCore ((k - 1) / 2) : Set V) := by
  set t := (k - 1) / 2
  set H := G.alphaCore t
  intro u hu v hv huv
  by_contra hadj
  obtain ⟨p₀, hp₀, hp₀len⟩ := hmax huv hadj
  obtain ⟨x, hxH, y, hyH, p, hp, hplong⟩ :=
    exists_longest_path_between (G := G) (A := H) (B := H) ⟨u, hu, v, hv, p₀, hp₀⟩
  have hplen : k - 1 ≤ p.length := hp₀len.trans (hplong hu hv p₀ hp₀)
  have hx_sub : G.neighborFinset x ∩ H ⊆ p.support.toFinset := by
    intro z hz
    rw [Finset.mem_inter, mem_neighborFinset] at hz
    rw [List.mem_toFinset]
    by_contra hznot
    have hq : (Walk.cons hz.1.symm p).IsPath := Walk.IsPath.cons hp hznot
    have hle := hplong hz.2 hyH (Walk.cons hz.1.symm p) hq
    simp at hle
  have hy_sub : G.neighborFinset y ∩ H ⊆ p.support.toFinset := by
    intro z hz
    rw [Finset.mem_inter, mem_neighborFinset] at hz
    rw [List.mem_toFinset]
    by_contra hznot
    have hq := isPath_concat_of_notMem hp hz.1 hznot
    have hle := hplong hxH hz.2 (p.concat hz.1) hq
    simp at hle
  have hdx : t + 1 ≤ (G.neighborFinset x ∩ p.support.toFinset).card := by
    have h1 : t < (G.neighborFinset x ∩ H).card := forall_lt_degree_alphaCore G t x hxH
    have h2' : G.neighborFinset x ∩ H ⊆ G.neighborFinset x ∩ p.support.toFinset :=
      Finset.subset_inter Finset.inter_subset_left hx_sub
    have h3 := Finset.card_le_card h2'
    omega
  have hdy : t + 1 ≤ (G.neighborFinset y ∩ p.support.toFinset).card := by
    have h1 : t < (G.neighborFinset y ∩ H).card := forall_lt_degree_alphaCore G t y hyH
    have h2' : G.neighborFinset y ∩ H ⊆ G.neighborFinset y ∩ p.support.toFinset :=
      Finset.subset_inter Finset.inter_subset_left hy_sub
    have h3 := Finset.card_le_card h2'
    omega
  obtain ⟨w, c, hc, hclen⟩ :=
    exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two h2 p hp (by omega)
  have hk_le : k ≤ c.length := by
    have hmin : k ≤ min (p.length + 1)
        ((G.neighborFinset x ∩ p.support.toFinset).card +
          (G.neighborFinset y ∩ p.support.toFinset).card) := le_min (by omega) (by omega)
    exact hmin.trans hclen
  exact not_lt_of_ge hk_le (hcyc c hc)

private lemma support_cons_tail_eq {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> simp

/-- **Kopylov–Luo Core Size Bounds**: if the $\lfloor (k - 1)/2 \rfloor$-core of an edge-maximal
2-connected $C_{\ge k}$-free graph ($5 \le k \le |V|$) is nonempty, then its cardinality lies in
$[\lfloor (k - 1)/2 \rfloor + 2,\; k - 2]$. -/
theorem card_alphaCore_le_sub_two_of_maximal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length)
    (hne : (G.alphaCore ((k - 1) / 2)).Nonempty) :
    (k - 1) / 2 + 2 ≤ (G.alphaCore ((k - 1) / 2)).card ∧
      (G.alphaCore ((k - 1) / 2)).card ≤ k - 2 := by
  set t := (k - 1) / 2
  set H := G.alphaCore t
  have hcl : G.IsClique (H : Set V) := isClique_alphaCore_of_maximal hk h2 hcyc hmax
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := hne
    have hlt : t < (G.neighborFinset v ∩ H).card := forall_lt_degree_alphaCore G t v hv
    have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := by
      intro x hx
      rw [Finset.mem_inter, mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨hx.1.ne', hx.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hle
    omega
  · by_contra hgt
    push Not at hgt
    by_cases hge : k ≤ H.card
    · obtain ⟨u, c, hc, hclen⟩ := exists_clique_cycle hcl (by omega)
      exact not_lt_of_ge (hclen.symm ▸ hge) (hcyc c hc)
    · have hcard : H.card = k - 1 := by omega
      have hex_out : ∃ w : V, w ∉ H := by
        by_contra hall
        push Not at hall
        have hun : H = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hun, Finset.card_univ] at hcard; omega
      obtain ⟨w, hwH⟩ := hex_out
      have hconn : G.Connected := h2.connected (by decide)
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨x, hxH, p₁, hp₁, hp₁len, hp₁int⟩ :=
        exists_shortest_path_to_finset hwH ⟨x₀, hx₀, hconn w x₀⟩
      have hex_y0 : (H.erase x).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hxH, hcard]; omega)
      obtain ⟨y₀, hy₀⟩ := hex_y0
      have hwx : w ∈ ({x}ᶜ : Set V) := fun h ↦ hwH (Set.mem_singleton_iff.mp h ▸ hxH)
      have hdel_conn : (G.induce ({x}ᶜ : Set V)).Preconnected :=
        (isVertexConnected_iff.mp h2).2 (by simp)
      have hy0x : y₀ ∈ ({x}ᶜ : Set V) := fun h ↦
        (Finset.mem_erase.mp hy₀).1 (Set.mem_singleton_iff.mp h)
      have hreach_del : (G.induce ({x}ᶜ : Set V)).Reachable ⟨w, hwx⟩ ⟨y₀, hy0x⟩ :=
        hdel_conn _ _
      let Hx : Finset ({x}ᶜ : Set V) :=
        Finset.univ.filter fun u : ({x}ᶜ : Set V) ↦ u.1 ∈ H
      have hw_not_Hx : (⟨w, hwx⟩ : ({x}ᶜ : Set V)) ∉ Hx := by simp [Hx, hwH]
      have hy0_Hx : (⟨y₀, hy0x⟩ : ({x}ᶜ : Set V)) ∈ Hx := by
        simp [Hx, (Finset.mem_erase.mp hy₀).2]
      obtain ⟨⟨y, hyx⟩, hyHx, p₂', hp₂', hp₂'len, hp₂'int⟩ :=
        exists_shortest_path_to_finset hw_not_Hx ⟨_, hy0_Hx, hreach_del⟩
      let p₂ : G.Walk w y := p₂'.map (Embedding.induce ({x}ᶜ : Set V)).toHom
      have hp₂ : p₂.IsPath := hp₂'.map Subtype.val_injective
      have hyH : y ∈ H := by simpa [Hx] using hyHx
      have hsup2 : p₂.support = p₂'.support.map Subtype.val :=
        Walk.support_map (Embedding.induce ({x}ᶜ : Set V)).toHom p₂'
      have hp₂_no_x : x ∉ p₂.support := by
        intro hx2
        rw [hsup2, List.mem_map] at hx2
        obtain ⟨⟨u, hux⟩, _, hu_eq⟩ := hx2
        exact hux (Set.mem_singleton_iff.mpr hu_eq)
      have hp₂_int : ∀ z ∈ p₂.support, z ∈ H → z = y := by
        intro z hz2 hzH
        rw [hsup2, List.mem_map] at hz2
        obtain ⟨u, hu, rfl⟩ := hz2
        exact congrArg Subtype.val (hp₂'int u hu (by simp [Hx, hzH]))
      let Idx : Finset ℕ := (Finset.range (p₁.length + 1)).filter fun i ↦
        p₁.getVert i ∈ p₂.support
      have h0mem : 0 ∈ Idx := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [Walk.getVert_zero]; exact p₂.start_mem_support⟩
      obtain ⟨i, hiIdx, himax⟩ := Finset.exists_max_image Idx id ⟨0, h0mem⟩
      rw [Finset.mem_filter, Finset.mem_range] at hiIdx
      set z := p₁.getVert i
      have hz1 : z ∈ p₁.support := p₁.getVert_mem_support i
      have hz2 : z ∈ p₂.support := hiIdx.2
      have hzx : z ≠ x := fun h ↦ hp₂_no_x (h ▸ hz2)
      have hzH : z ∉ H := fun hzH' ↦ hzx (hp₁int z hz1 hzH')
      have hzy : z ≠ y := fun h ↦ hzH (h ▸ hyH)
      let q₁ : G.Walk z x := p₁.dropUntil z hz1
      let q₂ : G.Walk z y := p₂.dropUntil z hz2
      have hq₁ : q₁.IsPath := hp₁.dropUntil hz1
      have hq₂ : q₂.IsPath := hp₂.dropUntil hz2
      have hq1_len : 1 ≤ q₁.length := length_pos_of_ne_endpoints q₁ hzx
      have hq2_len : 1 ≤ q₂.length := length_pos_of_ne_endpoints q₂ hzy
      have hq_inter : ∀ v, v ∈ q₁.reverse.support → v ∈ q₂.support → v = z := by
        intro v hv1 hv2
        rw [Walk.support_reverse, List.mem_reverse] at hv1
        have hv_p1 : v ∈ p₁.support := Walk.support_dropUntil_subset_support p₁ hz1 hv1
        have hv_p2 : v ∈ p₂.support := Walk.support_dropUntil_subset_support p₂ hz2 hv2
        obtain ⟨j, hj_le, rfl⟩ : ∃ j ≤ p₁.length, v = p₁.getVert j := by
          rw [List.mem_iff_getElem] at hv_p1
          obtain ⟨j, hj, rfl⟩ := hv_p1
          have hj' : j ≤ p₁.length := by rw [Walk.length_support] at hj; omega
          exact ⟨j, hj', (Walk.getVert_eq_support_getElem p₁ hj').symm⟩
        have hj_ge : i ≤ j := by
          by_contra hlt
          push Not at hlt
          have hspec := Walk.take_spec p₁ hz1
          have htake_len : (p₁.takeUntil z hz1).length = i := by
            have heq : p₁.getVert (p₁.takeUntil z hz1).length = p₁.getVert i := by
              have h := congrArg (fun r : G.Walk w x ↦ r.getVert (p₁.takeUntil z hz1).length)
                hspec.symm
              rw [Walk.getVert_append, ite_eq_right_iff.mpr fun h' ↦ absurd h' (lt_irrefl _),
                Nat.sub_self, Walk.getVert_zero] at h
              exact h
            have hle_t : (p₁.takeUntil z hz1).length ≤ p₁.length := by
              have := congrArg Walk.length hspec; rw [Walk.length_append] at this; omega
            rw [Walk.getVert_eq_support_getElem p₁ hle_t,
              Walk.getVert_eq_support_getElem p₁ (by omega)] at heq
            exact (List.Nodup.getElem_inj_iff hp₁.support_nodup).mp heq
          have hj_take : p₁.getVert j ∈ (p₁.takeUntil z hz1).support := by
            have hget : p₁.getVert j = (p₁.takeUntil z hz1).getVert j := by
              have h := congrArg (fun r : G.Walk w x ↦ r.getVert j) hspec.symm
              rw [Walk.getVert_append, ite_eq_left_iff.mpr fun h' ↦ absurd (by omega) h'] at h
              exact h
            rw [hget]; exact Walk.getVert_mem_support _ j
          have hnd := hp₁.support_nodup
          rw [← hspec, Walk.support_append, List.nodup_append] at hnd
          have hv1_tail : p₁.getVert j ∈ q₁.support.tail := by
            have hq1_eq := support_cons_tail_eq q₁
            rw [hq1_eq, List.mem_cons] at hv1
            refine hv1.resolve_left fun hEq ↦ ?_
            have hEq' : p₁.getVert j = p₁.getVert i := hEq
            rw [Walk.getVert_eq_support_getElem p₁ hj_le,
              Walk.getVert_eq_support_getElem p₁ (by omega)] at hEq'
            have := (List.Nodup.getElem_inj_iff hp₁.support_nodup).mp hEq'
            omega
          exact hnd.2.2 _ hj_take _ hv1_tail rfl
        have hj_idx : j ∈ Idx := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hv_p2⟩
        have hj_le_i : j ≤ i := himax j hj_idx
        have hji : j = i := by omega
        subst hji; rfl
      let Q : G.Walk x y := q₁.reverse.append q₂
      have hQ : Q.IsPath := isPath_append_of_inter_eq hq₁.reverse hq₂ hq_inter
      have hQ_len : 2 ≤ Q.length := by
        rw [Walk.length_append, Walk.length_reverse]; omega
      have hQ_H : ∀ v, v ∈ Q.support → v ∈ H → v = x ∨ v = y := by
        intro v hvQ hvH
        rw [Walk.support_append, List.mem_append] at hvQ
        rcases hvQ with hv1 | hv2
        · rw [Walk.support_reverse, List.mem_reverse] at hv1
          exact Or.inl (hp₁int v (Walk.support_dropUntil_subset_support p₁ hz1 hv1) hvH)
        · exact Or.inr (hp₂_int v
            (Walk.support_dropUntil_subset_support p₂ hz2 (List.mem_of_mem_tail hv2)) hvH)
      obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_clique_path hcl hxH hyH (Ne.symm hyx)
      have hdisj : ∀ v, v ∈ P.support → v ∈ Q.support → v = x ∨ v = y :=
        fun v hvP hvQ ↦ hQ_H v hvQ ((hPsupp v).mp hvP)
      have hcyc_PQ : (P.append Q.reverse).IsCycle :=
        isCycle_append_reverse_of_disjoint hP hQ (Ne.symm hyx) hdisj (by omega)
      have hlen_PQ : k ≤ (P.append Q.reverse).length := by
        rw [Walk.length_append, Walk.length_reverse, hPlen, hcard]; omega
      exact not_lt_of_ge hlen_PQ (hcyc _ hcyc_PQ)

/-- **Kopylov–Luo Second Core Theorem**: if the $\lfloor (k - 1)/2 \rfloor$-core $H$ of an
edge-maximal 2-connected $C_{\ge k}$-free graph ($5 \le k \le |V|$) is nonempty, then lowering the
degree threshold to $a = k - |H|$ does not enlarge the core: `G.alphaCore (k - H.card) = H`. -/
theorem alphaCore_sub_eq_of_maximal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length)
    (hne : (G.alphaCore ((k - 1) / 2)).Nonempty) :
    G.alphaCore (k - (G.alphaCore ((k - 1) / 2)).card) = G.alphaCore ((k - 1) / 2) := by
  set t := (k - 1) / 2
  set H := G.alphaCore t
  set a := k - H.card
  set H' := G.alphaCore a
  have hbounds := card_alphaCore_le_sub_two_of_maximal hk hn h2 hcyc hmax hne
  have hcl : G.IsClique (H : Set V) := isClique_alphaCore_of_maximal hk h2 hcyc hmax
  have hat : a ≤ t := by dsimp only [a, t, H]; omega
  have hsub : H ⊆ H' := alphaCore_anti G hat
  refine Finset.Subset.antisymm ?_ hsub
  by_contra hnot
  obtain ⟨v, hvH', hvH⟩ := Finset.not_subset.mp hnot
  have hex_nonadj : ∃ u ∈ H, ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    have hins : insert v H ⊆ H := subset_alphaCore_of_forall_lt fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwH
      · have hsubN : H ⊆ G.neighborFinset w ∩ insert w H := fun u hu ↦
          Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G w u).mpr (hall u hu).symm, Finset.mem_insert_of_mem hu⟩
        have hle := Finset.card_le_card hsubN; omega
      · exact (forall_lt_degree_alphaCore G t w hwH).trans_le
          (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert v H)))
    exact hvH (hins (Finset.mem_insert_self v H))
  obtain ⟨u, huH, huv_nonadj⟩ := hex_nonadj
  have huv : u ≠ v := fun h ↦ hvH (h ▸ huH)
  obtain ⟨p₀, hp₀, hp₀len⟩ := hmax huv huv_nonadj
  obtain ⟨x, hxH, y, hyH', p, hp, hplong⟩ :=
    exists_longest_path_between (G := G) (A := H) (B := H') ⟨u, huH, v, hvH', p₀, hp₀⟩
  have hplen : k - 1 ≤ p.length := hp₀len.trans (hplong huH hvH' p₀ hp₀)
  have hx_sub : G.neighborFinset x ∩ H ⊆ p.support.toFinset := by
    intro z hz
    rw [Finset.mem_inter, mem_neighborFinset] at hz
    rw [List.mem_toFinset]
    by_contra hznot
    have hq : (Walk.cons hz.1.symm p).IsPath := Walk.IsPath.cons hp hznot
    have hle := hplong hz.2 hyH' (Walk.cons hz.1.symm p) hq
    simp at hle
  have hy_sub : G.neighborFinset y ∩ H' ⊆ p.support.toFinset := by
    intro z hz
    rw [Finset.mem_inter, mem_neighborFinset] at hz
    rw [List.mem_toFinset]
    by_contra hznot
    have hle := hplong hxH hz.2 (p.concat hz.1) (isPath_concat_of_notMem hp hz.1 hznot)
    simp at hle
  have hdx : H.card - 1 ≤ (G.neighborFinset x ∩ p.support.toFinset).card := by
    have h1 : H.erase x ⊆ G.neighborFinset x ∩ H := fun z hz ↦ by
      rw [Finset.mem_erase] at hz
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr (hcl hxH hz.2 hz.1.symm), hz.2⟩
    have h2' := Finset.card_le_card
      (h1.trans (Finset.subset_inter Finset.inter_subset_left hx_sub))
    rwa [Finset.card_erase_of_mem hxH] at h2'
  have hdy : a + 1 ≤ (G.neighborFinset y ∩ p.support.toFinset).card := by
    have h1 : a < (G.neighborFinset y ∩ H').card := forall_lt_degree_alphaCore G a y hyH'
    have h2' := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hy_sub)
    omega
  obtain ⟨w, c, hc, hclen⟩ :=
    exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two h2 p hp (by omega)
  have hk_le : k ≤ c.length := by
    have hmin : k ≤ min (p.length + 1)
        ((G.neighborFinset x ∩ p.support.toFinset).card +
          (G.neighborFinset y ∩ p.support.toFinset).card) := le_min (by omega) (by omega)
    exact hmin.trans hclen
  exact not_lt_of_ge hk_le (hcyc c hc)

private lemma choose_succ_eq_add {m s : ℕ} (hs : 1 ≤ s) :
    (m + 1).choose s = m.choose s + m.choose (s - 1) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.choose_succ_succ, Nat.add_comm]; rfl

private lemma extremalCliqueCount_convex_step {n k r a : ℕ} (hr : 2 ≤ r) (ha : a + 2 ≤ k)
    (hn : k ≤ n) :
    2 * extremalCliqueCount n k (a + 1) r ≤
      extremalCliqueCount n k a r + extremalCliqueCount n k (a + 2) r := by
  have hka0 : k - a = (k - (a + 1)) + 1 := by omega
  have hka1 : k - (a + 1) = (k - (a + 2)) + 1 := by omega
  have hc1 : (k - a).choose r = (k - (a + 1)).choose r + (k - (a + 1)).choose (r - 1) := by
    rw [hka0, choose_succ_eq_add (by omega)]
  have hc2 : (k - (a + 1)).choose r =
      (k - (a + 2)).choose r + (k - (a + 2)).choose (r - 1) := by
    rw [hka1, choose_succ_eq_add (by omega)]
  have ha1 : (a + 1).choose (r - 1) = a.choose (r - 1) + a.choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_succ_eq_add (m := a) (s := r - 1) (by omega)
  have ha2 : (a + 2).choose (r - 1) = (a + 1).choose (r - 1) + (a + 1).choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_succ_eq_add (m := a + 1) (s := r - 1) (by omega)
  have hmono1 : (k - (a + 2)).choose (r - 1) ≤ (k - (a + 1)).choose (r - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hmono2 : a.choose (r - 2) ≤ (a + 1).choose (r - 2) :=
    Nat.choose_le_choose _ (by omega)
  have hmono3 : (a + 1).choose (r - 1) ≤ (a + 2).choose (r - 1) :=
    Nat.choose_le_choose _ (by omega)
  rw [extremalCliqueCount_eq_of_le (by omega) hn, extremalCliqueCount_eq_of_le (by omega) hn,
    extremalCliqueCount_eq_of_le (by omega) hn]
  have hsub1 : n - k + (a + 1) = (n - k + a) + 1 := by omega
  have hsub2 : n - k + (a + 2) = (n - k + a) + 2 := by omega
  rw [hsub1, hsub2]
  nlinarith

/-- Discrete convexity of `SimpleGraph.extremalCliqueCount`: for $5 \le k \le n$, $2 \le r$, and
$2 \le a \le \lfloor (k - 1)/2 \rfloor$, the extremal clique count is maximized at one of the two
endpoints $a = 2$ or $a = \lfloor (k - 1)/2 \rfloor$. -/
theorem extremalCliqueCount_le_max_two_half {n k a r : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (hr : 2 ≤ r) (ha2 : 2 ≤ a) (hat : a ≤ (k - 1) / 2) :
    extremalCliqueCount n k a r ≤
      max (extremalCliqueCount n k 2 r) (extremalCliqueCount n k ((k - 1) / 2) r) := by
  set t := (k - 1) / 2
  let I := Finset.Icc 2 t
  have hIne : I.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m, hmI, hmmax⟩ := Finset.exists_max_image I (fun x ↦ extremalCliqueCount n k x r) hIne
  let Mset := I.filter fun x ↦ extremalCliqueCount n k x r = extremalCliqueCount n k m r
  have hMne : Mset.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmI, rfl⟩⟩
  let a₀ := Mset.min' hMne
  have ha₀_mem : a₀ ∈ Mset := Finset.min'_mem Mset hMne
  rw [Finset.mem_filter, Finset.mem_Icc] at ha₀_mem
  have ha₀_le : extremalCliqueCount n k a r ≤ extremalCliqueCount n k a₀ r := by
    rw [ha₀_mem.2]
    exact hmmax a (Finset.mem_Icc.mpr ⟨ha2, hat⟩)
  by_cases hleft : a₀ = 2
  · rw [hleft] at ha₀_le; exact ha₀_le.trans (le_max_left _ _)
  · by_cases hright : a₀ = t
    · rw [hright] at ha₀_le; exact ha₀_le.trans (le_max_right _ _)
    · exfalso
      have hconv := extremalCliqueCount_convex_step (n := n) (k := k) (r := r) (a := a₀ - 1)
        hr (by omega) hn
      have hsub1 : a₀ - 1 + 1 = a₀ := by omega
      have hsub2 : a₀ - 1 + 2 = a₀ + 1 := by omega
      rw [hsub1, hsub2] at hconv
      have hprev_lt : extremalCliqueCount n k (a₀ - 1) r < extremalCliqueCount n k a₀ r := by
        have hle := hmmax (a₀ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [← ha₀_mem.2] at hle
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem' : a₀ - 1 ∈ Mset := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.trans ha₀_mem.2⟩
        have := Finset.min'_le Mset (a₀ - 1) hmem'
        omega
      have hnext_le : extremalCliqueCount n k (a₀ + 1) r ≤ extremalCliqueCount n k a₀ r := by
        rw [ha₀_mem.2]
        exact hmmax (a₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      omega

private lemma empty_core_bound_le_extremalCliqueCount {n k r : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (hr : 2 ≤ r) :
    ((k - 1) / 2).choose r + (n - (k - 1) / 2) * ((k - 1) / 2).choose (r - 1) ≤
      extremalCliqueCount n k ((k - 1) / 2) r := by
  set t := (k - 1) / 2
  rw [extremalCliqueCount_def]
  have hpasc1 : (t + 1).choose r = t.choose r + t.choose (r - 1) :=
    choose_succ_eq_add (by omega)
  by_cases hodd : k - t = t + 1
  · rw [hodd, hpasc1]
    have hsub : n - t = (n - (t + 1)) + 1 := by omega
    rw [hsub]; ring_nf; exact le_rfl
  · have heven : k - t = t + 2 := by omega
    have hpasc2 : (t + 2).choose r =
        t.choose r + 2 * t.choose (r - 1) + t.choose (r - 2) := by
      have h1 : (t + 2).choose r = (t + 1).choose r + (t + 1).choose (r - 1) :=
        choose_succ_eq_add (by omega)
      have h2 : (t + 1).choose (r - 1) = t.choose (r - 1) + t.choose (r - 2) := by
        simpa [Nat.sub_sub] using choose_succ_eq_add (m := t) (s := r - 1) (by omega)
      omega
    rw [heven, hpasc2]
    have hsub : n - t = (n - (t + 2)) + 2 := by omega
    rw [hsub]; nlinarith

/-- **Luo's Theorem (2018)**: every 2-connected $C_{\ge k}$-free graph ($5 \le k \le |V|$) has at
most $\max\{f_r(|V|, k, 2),\; f_r(|V|, k, \lfloor (k - 1)/2 \rfloor)\}$ cliques of order $r \ge 2$.
-/
theorem card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k r : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V) (hr : 2 ≤ r)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k) :
    (G.cliqueFinset r).card ≤
      max (extremalCliqueCount (Fintype.card V) k 2 r)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r) := by
  obtain ⟨G', _, hGG', hG'cyc, hG'max⟩ := exists_maximal_isLongCycleFree G hcyc
  have hG'2 : G'.IsVertexConnected 2 := h2.mono hGG'
  have hcl_mono : (G.cliqueFinset r).card ≤ (G'.cliqueFinset r).card :=
    Finset.card_le_card fun s hs ↦ by
      rw [mem_cliqueFinset_iff] at hs ⊢
      exact ⟨hs.1.mono hGG', hs.2⟩
  refine hcl_mono.trans ?_
  set t := (k - 1) / 2
  set H := G'.alphaCore t
  by_cases hne : H.Nonempty
  · have hbounds := card_alphaCore_le_sub_two_of_maximal hk hn hG'2 hG'cyc hG'max hne
    have hcore := alphaCore_sub_eq_of_maximal hk hn hG'2 hG'cyc hG'max hne
    set a := k - H.card
    have hpeel := card_cliqueFinset_le_of_alphaCore G' (α := a) (r := r) (by omega)
    rw [hcore] at hpeel
    have hH_le : (G'.cliqueFinsetOn H r).card ≤ H.card.choose r :=
      card_cliqueFinsetOn_le G' H r
    have hH1 : t + 2 ≤ H.card := hbounds.1
    have hH2 : H.card ≤ k - 2 := hbounds.2
    have hH_eq : H.card = k - a := by dsimp only [a]; omega
    have ha2 : 2 ≤ a := by dsimp only [a]; omega
    have hat : a ≤ (k - 1) / 2 := by dsimp only [a, t] at *; omega
    have hbound_a : (G'.cliqueFinset r).card ≤ extremalCliqueCount (Fintype.card V) k a r := by
      rw [extremalCliqueCount_def, ← hH_eq]
      exact hpeel.trans (Nat.add_le_add_right hH_le _)
    exact hbound_a.trans (extremalCliqueCount_le_max_two_half hk hn hr ha2 hat)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hpeel := card_cliqueFinset_le_of_alphaCore_eq_empty G' (α := t) (r := r) (by omega)
      hne (by omega)
    exact (hpeel.trans (empty_core_bound_le_extremalCliqueCount hk hn hr)).trans
      (le_max_right _ _)

end KopylovLuoBound

/-! ### Part 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 5`: the complete graph $K_5$ has $3$-core equal to all vertices
and $4$-core empty. -/
theorem alphaCore_completeGraph_fin_five :
    ((⊤ : SimpleGraph (Fin 5)).alphaCore 3 = Finset.univ) ∧
      ((⊤ : SimpleGraph (Fin 5)).alphaCore 4 = ∅) := by
  have htop_nb : ∀ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).neighborFinset v = Finset.univ.erase v := by
    intro v; ext x; simp [ne_comm]
  refine ⟨Finset.Subset.antisymm (Finset.subset_univ _) ?_, ?_⟩
  · refine subset_alphaCore_of_forall_lt fun v _ ↦ ?_
    have hcard : ((⊤ : SimpleGraph (Fin 5)).neighborFinset v ∩ Finset.univ).card = 4 := by
      rw [Finset.inter_univ, htop_nb, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    omega
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hlt := forall_lt_degree_alphaCore (⊤ : SimpleGraph (Fin 5)) 4 v hv
    have hle : ((⊤ : SimpleGraph (Fin 5)).neighborFinset v ∩
        (⊤ : SimpleGraph (Fin 5)).alphaCore 4).card ≤ 4 := by
      calc ((⊤ : SimpleGraph (Fin 5)).neighborFinset v ∩
              (⊤ : SimpleGraph (Fin 5)).alphaCore 4).card
          ≤ ((⊤ : SimpleGraph (Fin 5)).neighborFinset v).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ = 4 := by
            rw [htop_nb, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin]
    omega

/-- Non-vacuity witness: the empty graph on any finite type has empty $\alpha$-core for every
`α : ℕ`. -/
theorem alphaCore_bot_eq_empty {V : Type*} [Fintype V] [DecidableEq V] (α : ℕ) :
    (⊥ : SimpleGraph V).alphaCore α = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hlt := forall_lt_degree_alphaCore (⊥ : SimpleGraph V) α v hv
  simp at hlt

end Witnesses

end SimpleGraph
