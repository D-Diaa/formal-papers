module

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset

/-!
# Rooted Forest Closures and Tree-Depth

This module develops the structural theory of rooted forest closures and tree-depth
(`SimpleGraph.treedepth`) on canonical `Digraph` and `SimpleGraph` carriers:

1. **Rooted height, forest height, and closures (`Digraph.rootedHeight`, `Digraph.forestHeight`,
   `Digraph.directedClosure`, `Digraph.forestClosure`)**: equivalence between `IsRootedForest` and
   `IsOutForest`, ancestor-set cardinality in finite rooted forests, strict monotonicity along
   directed reachability, comparability and directed transitive closures, chordality of
   `Digraph.forestClosure`, clique-number bounds, and minimum-height common ancestors on connected
   subgraphs.
2. **Tree-depth (`SimpleGraph.treedepth`)**: minimum rooted-forest closure height, monotonicity
   under spanning and induced subgraphs, isomorphism invariance, single-vertex deletion bounds,
   connected-component maximization, the vertex-deletion recursion on connected graphs, complete
   graph exact values, and the tree-width inequality `G.treewidth ≤ G.treedepth - 1`.

## Main declarations

- `Digraph.rootedHeight`, `Digraph.forestHeight`, `Digraph.directedClosure`,
  `Digraph.forestClosure`, `Digraph.IsRootedForest.isOutForest`,
  `Digraph.IsOutForest.isRootedForest`, `Digraph.isRootedForest_iff_isOutForest`,
  `Digraph.IsRootedForest.isChordal_forestClosure`,
  `Digraph.IsRootedForest.cliqueNum_forestClosure_le`,
  `Digraph.IsRootedForest.exists_min_ancestor_of_connected`
- `SimpleGraph.treedepth`, `SimpleGraph.treedepth_mono`, `SimpleGraph.treedepth_induce_mono`,
  `SimpleGraph.Iso.treedepth_eq`, `SimpleGraph.treedepth_le_induce_compl_singleton_add_one`,
  `SimpleGraph.Connected.treedepth_eq_one_add_sInf`,
  `SimpleGraph.treedepth_eq_sSup_connectedComponent`, `SimpleGraph.treedepth_recurrence`,
  `SimpleGraph.treedepth_completeGraph_fin`,
  `SimpleGraph.treewidth_add_one_le_treedepth_of_nonempty`,
  `SimpleGraph.treewidth_le_treedepth_sub_one`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section RootedForestClosures

variable {V : Type*}

/-- Every rooted forest is an out-forest (acyclic with at most one incoming arc per vertex). -/
theorem IsRootedForest.isOutForest {F : Digraph V} (hF : F.IsRootedForest) : F.IsOutForest :=
  ⟨hF.isAcyclic, fun _ _ _ h₁ h₂ ↦ hF.eq_of_adj_right h₁ h₂⟩

/-- Every out-forest is a rooted forest. -/
theorem IsOutForest.isRootedForest {F : Digraph V} (hF : F.IsOutForest) : F.IsRootedForest :=
  ⟨⟨hF.isOriented, hF.isAcyclic_toSimpleGraphInclusive⟩,
    fun _ _ h₁ _ h₂ ↦ hF.eq_of_adj_right h₁ h₂⟩

/-- `Digraph.IsRootedForest` and `Digraph.IsOutForest` are logically equivalent. -/
theorem isRootedForest_iff_isOutForest {F : Digraph V} : F.IsRootedForest ↔ F.IsOutForest :=
  ⟨IsRootedForest.isOutForest, IsOutForest.isRootedForest⟩

/-- The rooted height of a vertex `v` in a digraph `F`, defined as the cardinality of the set of
ancestors `{u : V | ReflTransGen F.Adj u v}`. -/
noncomputable def rootedHeight (F : Digraph V) (v : V) : ℕ :=
  {u : V | ReflTransGen F.Adj u v}.ncard

/-- Definitional unfolding of `Digraph.rootedHeight`. -/
lemma rootedHeight_def (F : Digraph V) (v : V) :
    F.rootedHeight v = {u : V | ReflTransGen F.Adj u v}.ncard := rfl

/-- The height of a finite digraph `F`, defined as the supremum of `F.rootedHeight v` over `V`
(`0` when `V` is empty). -/
noncomputable def forestHeight (F : Digraph V) : ℕ :=
  sSup (F.rootedHeight '' Set.univ)

/-- Definitional unfolding of `Digraph.forestHeight`. -/
lemma forestHeight_def (F : Digraph V) :
    F.forestHeight = sSup (F.rootedHeight '' Set.univ) := rfl

/-- The directed transitive closure of `F`, with an arc `(u, v)` whenever `u ≠ v` and `u` reaches
`v` in `F`. -/
def directedClosure (F : Digraph V) : Digraph V where
  Adj u v := u ≠ v ∧ ReflTransGen F.Adj u v

/-- Definitional unfolding of `Digraph.directedClosure`. -/
lemma directedClosure_def (F : Digraph V) :
    F.directedClosure = ⟨fun u v ↦ u ≠ v ∧ ReflTransGen F.Adj u v⟩ := rfl

/-- Adjacency characterization for `Digraph.directedClosure`. -/
@[simp, grind =]
theorem directedClosure_adj {F : Digraph V} {u v : V} :
    F.directedClosure.Adj u v ↔ u ≠ v ∧ ReflTransGen F.Adj u v := .rfl

/-- `Digraph.directedClosure` is always loopless. -/
theorem isLoopless_directedClosure (F : Digraph V) : F.directedClosure.IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Every loopless digraph is a spanning subdigraph of its `directedClosure`. -/
theorem IsLoopless.le_directedClosure {F : Digraph V} (hF : F.IsLoopless) :
    F ≤ F.directedClosure :=
  fun _ _ hadj ↦ ⟨hF.ne_of_adj hadj, ReflTransGen.single hadj⟩

/-- The comparability closure `clos(F)` of a digraph `F`, joining distinct `u ≠ v` whenever one
reaches the other along directed arcs of `F`. -/
def forestClosure (F : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Digraph.forestClosure`. -/
lemma forestClosure_def (F : Digraph V) :
    F.forestClosure =
      { Adj := fun u v ↦ u ≠ v ∧ (ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `Digraph.forestClosure`. -/
@[simp, grind =]
theorem forestClosure_adj {F : Digraph V} {u v : V} :
    F.forestClosure.Adj u v ↔ u ≠ v ∧ (ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u) := .rfl

/-- The inclusive underlying simple graph of `F.directedClosure` equals `F.forestClosure`. -/
@[simp]
theorem toSimpleGraphInclusive_directedClosure (F : Digraph V) :
    F.directedClosure.toSimpleGraphInclusive = F.forestClosure := by
  ext u v
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedClosure_adj,
    forestClosure_adj]
  tauto

/-- The comparability closure of the empty digraph is the empty simple graph. -/
@[simp]
theorem forestClosure_bot : (⊥ : Digraph V).forestClosure = ⊥ := by
  ext u v
  simp only [forestClosure_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, h | h⟩
  · exact hne ((reflTransGen_iff_eq fun _ ↦ id).mp h).symm
  · exact hne ((reflTransGen_iff_eq fun _ ↦ id).mp h)

/-- The directed closure of the empty digraph is empty. -/
@[simp]
theorem directedClosure_bot : (⊥ : Digraph V).directedClosure = ⊥ := by
  ext u v
  simp only [directedClosure_adj, bot_adj, iff_false]
  rintro ⟨hne, h⟩
  exact hne ((reflTransGen_iff_eq fun _ ↦ id).mp h).symm

/-- Every vertex on a finite carrier has `1 ≤ F.rootedHeight v`. -/
theorem one_le_rootedHeight [Finite V] (F : Digraph V) (v : V) : 1 ≤ F.rootedHeight v := by
  rw [rootedHeight_def]
  exact (Set.ncard_pos).mpr ⟨v, ReflTransGen.refl⟩

/-- Every vertex has `F.rootedHeight v ≤ Nat.card V`. -/
theorem rootedHeight_le_natCard [Finite V] (F : Digraph V) (v : V) :
    F.rootedHeight v ≤ Nat.card V := by
  rw [rootedHeight_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Every vertex has rooted height `1` in the empty digraph. -/
@[simp]
theorem rootedHeight_bot (v : V) : (⊥ : Digraph V).rootedHeight v = 1 := by
  have hset : {u : V | ReflTransGen (⊥ : Digraph V).Adj u v} = {v} := by
    ext u
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ((reflTransGen_iff_eq fun _ ↦ id).mp h).symm, fun h ↦ h ▸ ReflTransGen.refl⟩
  rw [rootedHeight_def, hset, Set.ncard_singleton]

/-- The forest height on an empty vertex type is `0`. -/
@[simp]
theorem forestHeight_of_isEmpty [IsEmpty V] (F : Digraph V) : F.forestHeight = 0 := by
  rw [forestHeight_def, Set.univ_eq_empty_iff.mpr ‹IsEmpty V›, Set.image_empty, csSup_empty]
  rfl

/-- Every vertex's rooted height is bounded above by `F.forestHeight`. -/
theorem rootedHeight_le_forestHeight [Finite V] (F : Digraph V) (v : V) :
    F.rootedHeight v ≤ F.forestHeight := by
  rw [forestHeight_def]
  exact le_csSup ⟨Nat.card V, by rintro _ ⟨x, -, rfl⟩; exact F.rootedHeight_le_natCard x⟩
    ⟨v, Set.mem_univ v, rfl⟩

/-- Upper bound characterization for `Digraph.forestHeight` on finite vertex types. -/
theorem forestHeight_le_iff [Finite V] {F : Digraph V} {k : ℕ} :
    F.forestHeight ≤ k ↔ ∀ v : V, F.rootedHeight v ≤ k := by
  refine ⟨fun hk v ↦ (F.rootedHeight_le_forestHeight v).trans hk, fun hall ↦ ?_⟩
  by_cases hne : Nonempty V
  · rw [forestHeight_def]
    exact csSup_le (Set.Nonempty.image _ Set.univ_nonempty) (by rintro _ ⟨v, -, rfl⟩; exact hall v)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [forestHeight_of_isEmpty]
    exact Nat.zero_le k

/-- `F.forestHeight` never exceeds `Nat.card V`. -/
theorem forestHeight_le_natCard [Finite V] (F : Digraph V) : F.forestHeight ≤ Nat.card V :=
  forestHeight_le_iff.mpr F.rootedHeight_le_natCard

/-- On a nonempty finite carrier, `1 ≤ F.forestHeight`. -/
theorem one_le_forestHeight [Finite V] [Nonempty V] (F : Digraph V) : 1 ≤ F.forestHeight := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (F.one_le_rootedHeight v).trans (F.rootedHeight_le_forestHeight v)

/-- On a nonempty finite vertex type, the empty digraph has forest height `1`. -/
@[simp]
theorem forestHeight_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : Digraph V).forestHeight = 1 :=
  le_antisymm (forestHeight_le_iff.mpr fun v ↦ by simp) (one_le_forestHeight _)

/-- In an acyclic digraph, strict reachability strictly increases `rootedHeight` on finite types. -/
theorem IsAcyclic.rootedHeight_lt_of_reflTransGen_ne [Finite V] {F : Digraph V} (hF : F.IsAcyclic)
    {u v : V} (huv : ReflTransGen F.Adj u v) (hne : u ≠ v) :
    F.rootedHeight u < F.rootedHeight v := by
  rw [rootedHeight_def, rootedHeight_def]
  refine Set.ncard_lt_ncard ⟨fun w hw ↦ hw.trans huv, ?_⟩ (Set.toFinite _)
  intro hsub
  have hvu : ReflTransGen F.Adj v u := hsub ReflTransGen.refl
  rcases huv.cases_head with rfl | ⟨z, huz, hzv⟩
  · exact hne rfl
  · exact hF u (TransGen.head' huz (hzv.trans hvu))

/-- If a rooted forest `F` on a finite type has `F.forestHeight ≤ 1`, then `F = ⊥`. -/
theorem IsRootedForest.eq_bot_of_forestHeight_le_one [Finite V] {F : Digraph V}
    (hF : F.IsRootedForest) (hle : F.forestHeight ≤ 1) : F = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hlt := hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne (ReflTransGen.single hadj)
    (hF.isOriented.isLoopless.ne_of_adj hadj)
  have h1 := F.one_le_rootedHeight u
  have h2 := forestHeight_le_iff.mp hle v
  omega

private lemma reflTransGen_of_adj_forestClosure_of_rootedHeight_le [Finite V] {F : Digraph V}
    (hF : F.IsRootedForest) {u w : V} (hadj : F.forestClosure.Adj u w)
    (hle : F.rootedHeight u ≤ F.rootedHeight w) : ReflTransGen F.Adj u w := by
  rcases hadj.2 with huw | hwu
  · exact huw
  · exfalso
    exact absurd (hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne hwu hadj.1.symm) (not_lt.mpr hle)

/-- For any finite rooted forest `F`, its comparability closure `F.forestClosure` is chordal. -/
theorem IsRootedForest.isChordal_forestClosure [Finite V] {F : Digraph V}
    (hF : F.IsRootedForest) : F.forestClosure.IsChordal := by
  classical
  let instFT1 : Fintype V := Fintype.ofFinite _
  refine ((SimpleGraph.tfae_isChordal (G := F.forestClosure)).out 3 1).mp fun S hSne ↦ ?_
  have : Nonempty S := hSne.to_subtype
  obtain ⟨s, _, hs_max⟩ :=
    exists_max_image (Finset.univ : Finset S) (fun x : S ↦ F.rootedHeight x.1) Finset.univ_nonempty
  refine ⟨s, fun x hx y hy hxy ↦ ?_⟩
  have hxs : ReflTransGen F.Adj x.1 s.1 :=
    reflTransGen_of_adj_forestClosure_of_rootedHeight_le hF hx.symm (hs_max x (Finset.mem_univ x))
  have hys : ReflTransGen F.Adj y.1 s.1 :=
    reflTransGen_of_adj_forestClosure_of_rootedHeight_le hF hy.symm (hs_max y (Finset.mem_univ y))
  exact ⟨Subtype.coe_ne_coe.mpr hxy, hF.isOutForest.comparable_of_reflTransGen_right hxs hys⟩

/-- Every clique in `F.forestClosure` has size at most `F.forestHeight`. -/
theorem IsRootedForest.cliqueNum_forestClosure_le [Finite V] {F : Digraph V}
    (hF : F.IsRootedForest) : F.forestClosure.cliqueNum ≤ F.forestHeight := by
  classical
  obtain ⟨s, hs⟩ := F.forestClosure.exists_isNClique_cliqueNum
  by_cases hne : s.Nonempty
  · obtain ⟨w, hw, hw_max⟩ := exists_max_image s F.rootedHeight hne
    have hsub : (s : Set V) ⊆ {u : V | ReflTransGen F.Adj u w} := fun u hu ↦ by
      by_cases huw : u = w
      · exact huw ▸ ReflTransGen.refl
      · exact reflTransGen_of_adj_forestClosure_of_rootedHeight_le hF
          (hs.1 hu hw huw) (hw_max u hu)
    have hcard : s.card ≤ F.rootedHeight w := by
      rw [← Set.ncard_coe_finset, rootedHeight_def]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact (hs.2.symm.trans_le hcard).trans (F.rootedHeight_le_forestHeight w)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hn0 : F.forestClosure.cliqueNum = 0 := hs.2.symm.trans Finset.card_empty
    omega

/-- In a nonempty connected subgraph of `F.forestClosure`, some vertex is an ancestor in `F` of
every vertex of that subgraph. -/
theorem IsRootedForest.exists_min_ancestor_of_connected [Finite V] {F : Digraph V}
    (hF : F.IsRootedForest) {S : Set V} {H : SimpleGraph V} (hle : H ≤ F.forestClosure)
    (hconn : (H.induce S).Connected) :
    ∃ v ∈ S, ∀ w ∈ S, ReflTransGen F.Adj v w := by
  classical
  let instFT2 : Fintype V := Fintype.ofFinite _
  have hSne : S.Nonempty := Set.nonempty_coe_sort.mp hconn.nonempty
  let Sfin : Finset V := S.toFinite.toFinset
  have hSfin_ne : Sfin.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
  obtain ⟨v, hv_mem, hv_min⟩ := exists_min_image Sfin F.rootedHeight hSfin_ne
  have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mp hv_mem
  refine ⟨v, hvS, fun w hwS ↦ ?_⟩
  let A : Set S := {x : S | ReflTransGen F.Adj v x.1}
  have hA_step : ∀ {x y : S}, (H.induce S).Adj x y → x ∈ A → y ∈ A := by
    intro x y hadj hxA
    have hfc : F.forestClosure.Adj x.1 y.1 := hle hadj
    rcases hfc.2 with hxy | hyx
    · exact hxA.trans hxy
    · rcases hF.isOutForest.comparable_of_reflTransGen_right hxA hyx with hvy | hyv
      · exact hvy
      · by_cases hvy_eq : v = y.1
        · change ReflTransGen F.Adj v y.1
          rw [← hvy_eq]
        · exfalso
          have hlt := hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne hyv (Ne.symm hvy_eq)
          have hmin := hv_min y.1 ((Set.Finite.mem_toFinset _).mpr y.2)
          omega
  have hwalk : ∀ {x z : S}, (H.induce S).Walk x z → x ∈ A → z ∈ A := by
    intro x z q hxA
    induction q with
    | nil => exact hxA
    | cons hadj _ ih => exact ih (hA_step hadj hxA)
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨w, hwS⟩
  exact hwalk p ReflTransGen.refl

end RootedForestClosures

end Digraph

namespace SimpleGraph

section Treedepth

variable {V W : Type*}

/-- The tree-depth $\mathrm{td}(G)$ of a simple graph `G` on `V`, defined as the infimum of
`F.forestHeight` over all rooted forests `F : Digraph V` satisfying `G ≤ F.forestClosure`. -/
noncomputable def treedepth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Digraph V, F.IsRootedForest ∧ G ≤ F.forestClosure ∧ F.forestHeight ≤ k}

/-- Definitional unfolding of `SimpleGraph.treedepth`. -/
lemma treedepth_def (G : SimpleGraph V) :
    G.treedepth =
      sInf {k : ℕ | ∃ F : Digraph V, F.IsRootedForest ∧ G ≤ F.forestClosure ∧ F.forestHeight ≤ k} :=
  rfl

private lemma exists_isRootedForest_top_le_natCard [Finite V] :
    ∃ F : Digraph V, F.IsRootedForest ∧ (⊤ : SimpleGraph V) ≤ F.forestClosure ∧
      F.forestHeight ≤ Nat.card V := by
  classical
  let instFT3 : Fintype V := Fintype.ofFinite _
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let F : Digraph V := ⟨fun u v ↦ (e u : ℕ) + 1 = (e v : ℕ)⟩
  have hAc : F.IsAcyclic := by
    intro v htr
    have hlt : ∀ {a b : V}, TransGen F.Adj a b → (e a : ℕ) < (e b : ℕ) := by
      intro a b h
      induction h with
      | single hadj => change (e a : ℕ) + 1 = _ at hadj; omega
      | tail _ hadj ih => change _ + 1 = _ at hadj; omega
    exact Nat.lt_irrefl _ (hlt htr)
  have hOut : F.IsOutForest := ⟨hAc, fun u₁ u₂ v h₁ h₂ ↦ by
    change (e u₁ : ℕ) + 1 = (e v : ℕ) at h₁
    change (e u₂ : ℕ) + 1 = (e v : ℕ) at h₂
    exact e.injective (Fin.ext (by omega))⟩
  have hreach : ∀ {a b : V}, (e a : ℕ) ≤ (e b : ℕ) → ReflTransGen F.Adj a b := by
    intro a b hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    induction d generalizing b with
    | zero =>
      have heq : a = b := e.injective (Fin.ext (by omega))
      exact heq ▸ ReflTransGen.refl
    | succ d ih =>
      have hlt_n : (e a : ℕ) + d < n := by
        have hb_lt := (e b).isLt
        omega
      let c : V := e.symm ⟨(e a : ℕ) + d, hlt_n⟩
      have hac : ReflTransGen F.Adj a c := ih (b := c) (by simp [c]) (by simp [c])
      have hcb : F.Adj c b := by
        change (e c : ℕ) + 1 = (e b : ℕ)
        simp [c, hd, Nat.add_assoc]
      exact hac.tail hcb
  refine ⟨F, hOut.isRootedForest, fun u v huv ↦ ⟨huv, ?_⟩, F.forestHeight_le_natCard⟩
  rcases le_total (e u : ℕ) (e v : ℕ) with h | h
  · exact .inl (hreach h)
  · exact .inr (hreach h)

/-- Every finite simple graph `G` admits a rooted forest `F` with `G ≤ F.forestClosure` and
`F.forestHeight = G.treedepth`. -/
theorem exists_isRootedForest_forestHeight_eq_treedepth [Finite V] (G : SimpleGraph V) :
    ∃ F : Digraph V, F.IsRootedForest ∧ G ≤ F.forestClosure ∧ F.forestHeight = G.treedepth := by
  have hne : {k : ℕ | ∃ F : Digraph V, F.IsRootedForest ∧ G ≤ F.forestClosure ∧
      F.forestHeight ≤ k}.Nonempty := by
    obtain ⟨F, hF, htop, hcard⟩ := exists_isRootedForest_top_le_natCard (V := V)
    exact ⟨Nat.card V, F, hF, le_top.trans htop, hcard⟩
  obtain ⟨F, hF, hle, hht⟩ := Nat.sInf_mem hne
  refine ⟨F, hF, hle, le_antisymm hht ?_⟩
  rw [treedepth_def]
  exact Nat.sInf_le ⟨F, hF, hle, le_rfl⟩

/-- Upper-bound characterization of `SimpleGraph.treedepth` on finite vertex types. -/
theorem treedepth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treedepth ≤ k ↔
      ∃ F : Digraph V, F.IsRootedForest ∧ G ≤ F.forestClosure ∧ F.forestHeight ≤ k := by
  refine ⟨fun hk ↦ ?_, fun h ↦ by rw [treedepth_def]; exact Nat.sInf_le h⟩
  obtain ⟨F, hF, hle, hht⟩ := G.exists_isRootedForest_forestHeight_eq_treedepth
  exact ⟨F, hF, hle, hht.trans_le hk⟩

/-- `G.treedepth ≤ Nat.card V` for every finite simple graph `G`. -/
theorem treedepth_le_natCard [Finite V] (G : SimpleGraph V) : G.treedepth ≤ Nat.card V := by
  obtain ⟨F, hF, htop, hcard⟩ := exists_isRootedForest_top_le_natCard (V := V)
  exact treedepth_le_iff.mpr ⟨F, hF, le_top.trans htop, hcard⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.treedepth`. -/
theorem treedepth_mono [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.treedepth ≤ G.treedepth := by
  obtain ⟨F, hF, hGF, hht⟩ := G.exists_isRootedForest_forestHeight_eq_treedepth
  exact treedepth_le_iff.mpr ⟨F, hF, hle.trans hGF, hht.le⟩

/-- The tree-depth of any graph on an empty vertex type is `0`. -/
@[simp]
theorem treedepth_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.treedepth = 0 :=
  Nat.eq_zero_of_le_zero (treedepth_le_iff.mpr
    ⟨⊥, Digraph.isRootedForest_bot, by rw [Subsingleton.elim G ⊥, Digraph.forestClosure_bot],
      by simp⟩)

/-- `G.treedepth = 0` if and only if `V` is empty. -/
theorem treedepth_eq_zero_iff_isEmpty [Finite V] {G : SimpleGraph V} :
    G.treedepth = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun hE ↦ @treedepth_of_isEmpty V hE G⟩
  by_contra hne
  have : Nonempty V := not_isEmpty_iff.mp hne
  obtain ⟨F, _, _, hht⟩ := treedepth_le_iff.mp h0.le
  have h1 := F.one_le_forestHeight
  omega

/-- On a nonempty finite carrier, `1 ≤ G.treedepth`. -/
theorem one_le_treedepth [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.treedepth := by
  by_contra hlt
  have h0 : G.treedepth = 0 := by omega
  exact (not_isEmpty_of_nonempty V) (treedepth_eq_zero_iff_isEmpty.mp h0)

/-- The tree-depth of an edgeless graph on a nonempty finite vertex type is `1`. -/
@[simp]
theorem treedepth_bot_of_nonempty [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).treedepth = 1 :=
  le_antisymm (treedepth_le_iff.mpr ⟨⊥, Digraph.isRootedForest_bot, by simp, by simp⟩)
    (one_le_treedepth _)

/-- On a nonempty finite carrier, `G.treedepth = 1` if and only if `G = ⊥`. -/
theorem treedepth_eq_one_iff_eq_bot [Finite V] [Nonempty V] {G : SimpleGraph V} :
    G.treedepth = 1 ↔ G = ⊥ := by
  refine ⟨fun h1 ↦ ?_, fun hbot ↦ hbot ▸ treedepth_bot_of_nonempty⟩
  obtain ⟨F, hF, hle, hht⟩ := treedepth_le_iff.mp h1.le
  rw [hF.eq_bot_of_forestHeight_le_one hht, Digraph.forestClosure_bot] at hle
  exact le_bot_iff.mp hle

/-- On a carrier of cardinality `1`, `G.treedepth = 1`. -/
theorem treedepth_eq_one_of_natCard_eq_one [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 1) : G.treedepth = 1 := by
  have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  exact le_antisymm ((G.treedepth_le_natCard).trans hcard.le) G.one_le_treedepth

/-- The complete graph `completeGraph (Fin n)` (`⊤`) has tree-depth `n`. -/
@[simp]
theorem treedepth_completeGraph_fin (n : ℕ) :
    (completeGraph (Fin n)).treedepth = n := by
  apply le_antisymm
  · simpa using (completeGraph (Fin n)).treedepth_le_natCard
  · obtain ⟨F, hF, hle, hht⟩ :=
      (completeGraph (Fin n)).exists_isRootedForest_forestHeight_eq_treedepth
    have hcl_univ : F.forestClosure.IsClique (Finset.univ : Finset (Fin n)) :=
      fun _ _ _ _ hxy ↦ hle hxy
    have hcl_le : n ≤ F.forestClosure.cliqueNum := by
      simpa using hcl_univ.card_le_cliqueNum
    exact (hcl_le.trans hF.cliqueNum_forestClosure_le).trans hht.le

private lemma treedepth_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.treedepth ≤ H.treedepth := by
  obtain ⟨F, hF, hle, hht⟩ := H.exists_isRootedForest_forestHeight_eq_treedepth
  let F' : Digraph V := ⟨fun a₁ a₂ ↦ F.Adj (f a₁) (f a₂)⟩
  have htr : ∀ {a₁ a₂ : V}, ReflTransGen F'.Adj a₁ a₂ ↔ ReflTransGen F.Adj (f a₁) (f a₂) := by
    intro a₁ a₂
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hadj ih => exact ih.tail hadj
    · generalize hw₁ : f a₁ = w₁ at h
      generalize hw₂ : f a₂ = w₂ at h
      induction h generalizing a₁ a₂ with
      | refl =>
        have heq : a₁ = a₂ := f.injective (hw₁.trans hw₂.symm)
        exact heq ▸ ReflTransGen.refl
      | @tail y z _ hyz ih =>
        have hy : f (f.symm y) = y := f.apply_symm_apply y
        have h1 : ReflTransGen F'.Adj a₁ (f.symm y) := ih hw₁ hy
        have h2 : F'.Adj (f.symm y) a₂ := by
          change F.Adj (f (f.symm y)) (f a₂)
          rwa [hy, hw₂]
        exact h1.tail h2
  have hAc' : F'.IsAcyclic := by
    intro a h
    have htrplus : ∀ {x y : V}, TransGen F'.Adj x y → TransGen F.Adj (f x) (f y) := by
      intro x y hxy
      induction hxy with
      | single hadj => exact TransGen.single hadj
      | tail _ hadj ih => exact ih.tail hadj
    exact hF.isAcyclic (f a) (htrplus h)
  have hOut' : F'.IsOutForest := ⟨hAc', fun u₁ u₂ v h₁ h₂ ↦
    f.injective (hF.eq_of_adj_right h₁ h₂)⟩
  refine treedepth_le_iff.mpr ⟨F', hOut'.isRootedForest, fun u v huv ↦ ?_, ?_⟩
  · have hfv : H.Adj (f u) (f v) := f.map_rel_iff.mpr huv
    rcases (hle hfv).2 with h1 | h2
    · exact ⟨huv.ne, .inl (htr.mpr h1)⟩
    · exact ⟨huv.ne, .inr (htr.mpr h2)⟩
  · rw [Digraph.forestHeight_le_iff]
    intro a
    have hcard_eq : F'.rootedHeight a = F.rootedHeight (f a) := by
      rw [Digraph.rootedHeight_def, Digraph.rootedHeight_def]
      have himg : (f '' {u : V | ReflTransGen F'.Adj u a}) =
          {w : W | ReflTransGen F.Adj w (f a)} := by
        ext w
        simp only [Set.mem_image, Set.mem_ofPred]
        refine ⟨by rintro ⟨u, hu, rfl⟩; exact htr.mp hu, fun hw ↦
          ⟨f.symm w, htr.mpr (by simpa using hw), f.apply_symm_apply w⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ f.injective]
    exact (hcard_eq.trans_le (F.rootedHeight_le_forestHeight (f a))).trans hht.le

/-- Tree-depth is invariant under graph isomorphism. -/
theorem Iso.treedepth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treedepth = H.treedepth :=
  le_antisymm (treedepth_le_of_iso e) (treedepth_le_of_iso e.symm)

private lemma exists_restricted_rootedForest [Finite V] {F : Digraph V} (hF : F.IsRootedForest)
    (S : Set V) :
    ∃ F_S : Digraph S, F_S.IsRootedForest ∧
      (∀ u v : S, ReflTransGen F_S.Adj u v ↔ ReflTransGen F.Adj u.1 v.1) ∧
      (∀ x : S, F_S.rootedHeight x ≤ F.rootedHeight x.1) := by
  let F_S : Digraph S :=
    ⟨fun u x ↦ u ≠ x ∧ ReflTransGen F.Adj u.1 x.1 ∧
      ∀ w : S, u ≠ w → w ≠ x → ReflTransGen F.Adj u.1 w.1 → ¬ ReflTransGen F.Adj w.1 x.1⟩
  have hAc : F_S.IsAcyclic := by
    intro x htr
    have hplus : ∀ {a b : S}, TransGen F_S.Adj a b → TransGen F.Adj a.1 b.1 := by
      intro a b h
      induction h with
      | @single y hadj =>
        rcases hadj.2.1.cases_head with h_eq | ⟨z, haz, hzb⟩
        · exact absurd (Subtype.ext h_eq) hadj.1
        · exact TransGen.head' haz hzb
      | @tail y z _ hadj ih => exact TransGen.trans_left ih hadj.2.1
    exact hF.isAcyclic x.1 (hplus htr)
  have hOut : F_S.IsOutForest := ⟨hAc, fun u₁ u₂ x h₁ h₂ ↦ by
    by_contra hne
    rcases hF.isOutForest.comparable_of_reflTransGen_right h₁.2.1 h₂.2.1 with h12 | h21
    · exact h₁.2.2 u₂ hne h₂.1 h12 h₂.2.1
    · exact h₂.2.2 u₁ (Ne.symm hne) h₁.1 h21 h₁.2.1⟩
  have hiff : ∀ u v : S, ReflTransGen F_S.Adj u v ↔ ReflTransGen F.Adj u.1 v.1 := by
    intro u v
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hadj ih => exact ih.trans hadj.2.1
    · classical
      have hmain : ∀ (d : ℕ) {a b : S}, F.rootedHeight b.1 - F.rootedHeight a.1 ≤ d →
          ReflTransGen F.Adj a.1 b.1 → ReflTransGen F_S.Adj a b := by
        intro d
        induction d with
        | zero =>
          intro a b hd hab
          by_cases hab_eq : a = b
          · exact hab_eq ▸ ReflTransGen.refl
          · exfalso
            have hlt := hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne hab
              (Subtype.coe_ne_coe.mpr hab_eq)
            omega
        | succ d ih =>
          intro a b hd hab
          by_cases hab_eq : a = b
          · exact hab_eq ▸ ReflTransGen.refl
          · by_cases hmid : ∃ w : S, a ≠ w ∧ w ≠ b ∧
                ReflTransGen F.Adj a.1 w.1 ∧ ReflTransGen F.Adj w.1 b.1
            · obtain ⟨w, haw, hwb, h1, h2⟩ := hmid
              have hlt1 := hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne h1
                (Subtype.coe_ne_coe.mpr haw)
              have hlt2 := hF.isAcyclic.rootedHeight_lt_of_reflTransGen_ne h2
                (Subtype.coe_ne_coe.mpr hwb)
              exact (ih (by omega) h1).trans (ih (by omega) h2)
            · push Not at hmid
              exact ReflTransGen.single ⟨hab_eq, hab, hmid⟩
      exact hmain (F.rootedHeight v.1 - F.rootedHeight u.1) le_rfl h
  refine ⟨F_S, hOut.isRootedForest, hiff, fun x ↦ ?_⟩
  rw [Digraph.rootedHeight_def, Digraph.rootedHeight_def]
  have hsub : Subtype.val '' {u : S | ReflTransGen F_S.Adj u x} ⊆
      {w : V | ReflTransGen F.Adj w x.1} := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hiff u x).mp hu
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Induced-subgraph monotonicity of `SimpleGraph.treedepth`. -/
theorem treedepth_induce_mono [Finite V] (G : SimpleGraph V) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    (G.induce S₁).treedepth ≤ (G.induce S₂).treedepth := by
  obtain ⟨F, hF, hle, hht⟩ := (G.induce S₂).exists_isRootedForest_forestHeight_eq_treedepth
  let T : Set S₂ := {x : S₂ | x.1 ∈ S₁}
  obtain ⟨F_T, hFT, hiff, hht_le⟩ := exists_restricted_rootedForest hF T
  have hequiv : (G.induce S₁) ≃g ((G.induce S₂).induce T) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  rw [hequiv.treedepth_eq]
  refine treedepth_le_iff.mpr ⟨F_T, hFT, fun u v huv ↦ ?_, ?_⟩
  · have h2 : F.forestClosure.Adj u.1 v.1 := hle huv
    exact ⟨Subtype.coe_ne_coe.mp h2.1, h2.2.imp (hiff u v).mpr (hiff v u).mpr⟩
  · rw [Digraph.forestHeight_le_iff]
    exact fun x ↦ (hht_le x).trans ((F.rootedHeight_le_forestHeight x.1).trans hht.le)

/-- Every induced subgraph `G.induce S` has `treedepth ≤ G.treedepth`. -/
theorem treedepth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).treedepth ≤ G.treedepth := by
  have hiso : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  exact (G.treedepth_induce_mono (Set.subset_univ S)).trans hiso.treedepth_eq.le

/-- Deleting a single vertex decreases `SimpleGraph.treedepth` by at most `1`. -/
theorem treedepth_le_induce_compl_singleton_add_one [Finite V] (G : SimpleGraph V) (v : V) :
    G.treedepth ≤ (G.induce ({v}ᶜ : Set V)).treedepth + 1 := by
  classical
  let S : Set V := ({v}ᶜ : Set V)
  obtain ⟨F', hF', hle', hht'⟩ := (G.induce S).exists_isRootedForest_forestHeight_eq_treedepth
  let F : Digraph V :=
    ⟨fun x y ↦
      if hx : x = v then
        if hy : y = v then False else F'.IsSource ⟨y, hy⟩
      else
        if hy : y = v then False else F'.Adj ⟨x, hx⟩ ⟨y, hy⟩⟩
  have hnot_to_v : ∀ {a b : V}, TransGen F.Adj a b → b ≠ v := by
    intro a b ht
    induction ht with
    | @single q hpq => intro hq; subst hq; by_cases hp : a = q <;> simp [F, hp] at hpq
    | @tail q r _ hqr _ => intro hr; subst hr; by_cases hq : q = r <;> simp [F, hq] at hqr
  have hAc : F.IsAcyclic := by
    intro z htr
    have haux : ∀ {a b : V}, TransGen F.Adj a b →
        ∀ ha : a ≠ v, ∀ hb : b ≠ v, TransGen F'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | @single y hxy =>
        intro hx hy
        have hxy' : F'.Adj ⟨a, hx⟩ ⟨y, hy⟩ := by simpa [F, hx, hy] using hxy
        exact TransGen.single hxy'
      | @tail y w hxy hyw ih =>
        intro hx hw
        have hy : y ≠ v := hnot_to_v hxy
        have hyw' : F'.Adj ⟨y, hy⟩ ⟨w, hw⟩ := by simpa [F, hy, hw] using hyw
        exact (ih hx hy).tail hyw'
    by_cases hzv : z = v
    · exact hnot_to_v htr hzv
    · exact hF'.isAcyclic ⟨z, hzv⟩ (haux htr hzv hzv)
  have hOut : F.IsOutForest := ⟨hAc, fun u₁ u₂ y h₁ h₂ ↦ by
    by_cases hy : y = v
    · subst hy; by_cases hu₁ : u₁ = y <;> simp [F, hu₁] at h₁
    · by_cases hu₁ : u₁ = v <;> by_cases hu₂ : u₂ = v
      · exact hu₁.trans hu₂.symm
      · exfalso
        have hs : F'.IsSource ⟨y, hy⟩ := by simpa [F, hu₁, hy] using h₁
        have hadj : F'.Adj ⟨u₂, hu₂⟩ ⟨y, hy⟩ := by simpa [F, hu₂, hy] using h₂
        exact hs ⟨u₂, hu₂⟩ hadj
      · exfalso
        have hs : F'.IsSource ⟨y, hy⟩ := by simpa [F, hu₂, hy] using h₂
        have hadj : F'.Adj ⟨u₁, hu₁⟩ ⟨y, hy⟩ := by simpa [F, hu₁, hy] using h₁
        exact hs ⟨u₁, hu₁⟩ hadj
      · have hadj₁ : F'.Adj ⟨u₁, hu₁⟩ ⟨y, hy⟩ := by simpa [F, hu₁, hy] using h₁
        have hadj₂ : F'.Adj ⟨u₂, hu₂⟩ ⟨y, hy⟩ := by simpa [F, hu₂, hy] using h₂
        exact congrArg Subtype.val (hF'.eq_of_adj_right hadj₁ hadj₂)⟩
  have hlift : ∀ {a b : S}, ReflTransGen F'.Adj a b → ReflTransGen F.Adj a.1 b.1 := by
    intro a b h
    induction h with
    | refl => exact ReflTransGen.refl
    | @tail y z _ hyz ih =>
      have hy : y.1 ≠ v := y.2
      have hz : z.1 ≠ v := z.2
      have hyz' : F.Adj y.1 z.1 := by simp [F, hy, hz, hyz]
      exact ih.tail hyz'
  have hv_all : ∀ x : V, ReflTransGen F.Adj v x := by
    intro x
    by_cases hxv : x = v
    · exact hxv ▸ ReflTransGen.refl
    · obtain ⟨r, hr_src, hrx⟩ := hF'.isAcyclic.exists_isSource_reflTransGen ⟨x, hxv⟩
      have hr : r.1 ≠ v := r.2
      have hvr : F.Adj v r.1 := by simp [F, hr, hr_src]
      exact (ReflTransGen.single hvr).trans (hlift hrx)
  refine treedepth_le_iff.mpr ⟨F, hOut.isRootedForest, fun x y hxy ↦ ⟨hxy.ne, ?_⟩, ?_⟩
  · by_cases hxv : x = v
    · exact .inl (hxv ▸ hv_all y)
    · by_cases hyv : y = v
      · exact .inr (hyv ▸ hv_all x)
      · have hadjS : (G.induce S).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hxy
        exact (hle' hadjS).2.imp hlift hlift
  · rw [Digraph.forestHeight_le_iff]
    intro x
    by_cases hxv : x = v
    · subst hxv
      have hset : {u : V | ReflTransGen F.Adj u x} = {x} := by
        ext u
        simp only [Set.mem_ofPred, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ReflTransGen.refl⟩
        rcases h.cases_head with rfl | ⟨z, huz, hzx⟩
        · rfl
        · exfalso
          exact hnot_to_v (TransGen.head' huz hzx) rfl
      rw [Digraph.rootedHeight_def, hset, Set.ncard_singleton]
      omega
    · have hsub : {u : V | ReflTransGen F.Adj u x} ⊆
          insert v (Subtype.val '' {u : S | ReflTransGen F'.Adj u ⟨x, hxv⟩}) := by
        intro u hu
        by_cases huv : u = v
        · subst huv; exact Set.mem_insert u _
        · refine Set.mem_insert_of_mem v ⟨⟨u, huv⟩, ?_, rfl⟩
          have hdown : ∀ {a b : V}, ReflTransGen F.Adj a b →
              ∀ ha : a ≠ v, ∀ hb : b ≠ v, ReflTransGen F'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b h
            induction h with
            | refl => intro ha _; exact ReflTransGen.refl
            | @tail q r hpq hqr ih =>
              intro ha hr
              have hq : q ≠ v := by
                intro hqv; subst hqv
                rcases hpq.cases_head with rfl | ⟨w, hpw, hwv⟩
                · exact ha rfl
                · exact hnot_to_v (TransGen.head' hpw hwv) rfl
              have hqr' : F'.Adj ⟨q, hq⟩ ⟨r, hr⟩ := by simpa [F, hq, hr] using hqr
              exact (ih ha hq).tail hqr'
          exact hdown hu huv hxv
      have hcard : F.rootedHeight x ≤ F'.rootedHeight ⟨x, hxv⟩ + 1 := by
        rw [Digraph.rootedHeight_def, Digraph.rootedHeight_def]
        calc {u : V | ReflTransGen F.Adj u x}.ncard
            ≤ (insert v (Subtype.val '' {u : S | ReflTransGen F'.Adj u ⟨x, hxv⟩})).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (Subtype.val '' {u : S | ReflTransGen F'.Adj u ⟨x, hxv⟩}).ncard + 1 :=
              Set.ncard_insert_le _ _
          _ = {u : S | ReflTransGen F'.Adj u ⟨x, hxv⟩}.ncard + 1 := by
              rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hcard.trans (Nat.add_le_add_right
        ((F'.rootedHeight_le_forestHeight ⟨x, hxv⟩).trans hht'.le) 1)

/-- For a finite connected simple graph `G` with `1 < Nat.card V`,
`G.treedepth = 1 + min_{v} td(G - v)`. -/
theorem Connected.treedepth_eq_one_add_sInf [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 1 < Nat.card V) :
    G.treedepth = 1 + sInf ((fun v : V ↦ (G.induce ({v}ᶜ : Set V)).treedepth) '' Set.univ) := by
  have : Nonempty V := hG.nonempty
  apply le_antisymm
  · obtain ⟨v₀, -, hv₀⟩ :=
      Nat.sInf_mem (Set.Nonempty.image (fun v : V ↦ (G.induce ({v}ᶜ : Set V)).treedepth)
        Set.univ_nonempty)
    rw [← hv₀, Nat.add_comm]
    exact G.treedepth_le_induce_compl_singleton_add_one v₀
  · obtain ⟨F, hF, hle, hht⟩ := G.exists_isRootedForest_forestHeight_eq_treedepth
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨r, ⟨hr_src, hr_v₀⟩, -⟩ := hF.isOutForest.existsUnique_root_reflTransGen v₀
    have hr_all : ∀ x : V, ReflTransGen F.Adj r x := by
      intro x
      let A : Set V := {z : V | ReflTransGen F.Adj r z}
      have hstep : ∀ {a b : V}, G.Adj a b → a ∈ A → b ∈ A := by
        intro a b hab ha
        rcases (hle hab).2 with h1 | h2
        · exact ha.trans h1
        · rcases hF.isOutForest.comparable_of_reflTransGen_right ha h2 with hrb | hbr
          · exact hrb
          · rcases hbr.cases_head with h_eq | ⟨z, hbz, hzr⟩
            · subst h_eq; exact ReflTransGen.refl
            · cases hzr with
              | refl => exact absurd hbz (hr_src b)
              | tail _ hwr => exact absurd hwr (hr_src _)
      have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ A → b ∈ A := by
        intro a b p ha
        induction p with
        | nil => exact ha
        | cons hxy _ ih => exact ih (hstep hxy ha)
      obtain ⟨p⟩ := hG.preconnected v₀ x
      exact hwalk p hr_v₀
    let S : Set V := ({r}ᶜ : Set V)
    have : Nonempty S := by
      classical
      let instFT4 : Fintype V := Fintype.ofFinite _
      have hgt : 1 < Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hgt r
      exact ⟨⟨y, hy⟩⟩
    obtain ⟨F_S, hFS, hiff, _⟩ := exists_restricted_rootedForest hF S
    have hGS : G.induce S ≤ F_S.forestClosure := fun x y hxy ↦
      ⟨Subtype.coe_ne_coe.mp (hle hxy).1, (hle hxy).2.imp (hiff x y).mpr (hiff y x).mpr⟩
    have hFS_ht : F_S.forestHeight + 1 ≤ F.forestHeight := by
      have hall : ∀ x : S, F_S.rootedHeight x + 1 ≤ F.forestHeight := by
        intro x
        have hsub : insert r (Subtype.val '' {u : S | ReflTransGen F_S.Adj u x}) ⊆
            {w : V | ReflTransGen F.Adj w x.1} := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | ⟨u, hu, rfl⟩
          · exact hr_all x.1
          · exact (hiff u x).mp hu
        have hnotMem : r ∉ Subtype.val '' {u : S | ReflTransGen F_S.Adj u x} := by
          rintro ⟨u, -, hru⟩
          exact u.2 hru
        have hcard_x : F_S.rootedHeight x + 1 ≤ F.rootedHeight x.1 := by
          rw [Digraph.rootedHeight_def, Digraph.rootedHeight_def]
          calc {u : S | ReflTransGen F_S.Adj u x}.ncard + 1
              = (Subtype.val '' {u : S | ReflTransGen F_S.Adj u x}).ncard + 1 := by
                  rw [Set.ncard_image_of_injective _ Subtype.val_injective]
            _ = (insert r (Subtype.val '' {u : S | ReflTransGen F_S.Adj u x})).ncard :=
                  (Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)).symm
            _ ≤ {w : V | ReflTransGen F.Adj w x.1}.ncard :=
                  Set.ncard_le_ncard hsub (Set.toFinite _)
        exact hcard_x.trans (F.rootedHeight_le_forestHeight x.1)
      have hpos : 1 ≤ F_S.forestHeight := F_S.one_le_forestHeight
      have hle_pred : F_S.forestHeight ≤ F.forestHeight - 1 :=
        Digraph.forestHeight_le_iff.mpr fun x ↦ by have hx := hall x; omega
      omega
    have htd_S : (G.induce S).treedepth ≤ F_S.forestHeight :=
      treedepth_le_iff.mpr ⟨F_S, hFS, hGS, le_rfl⟩
    have hsInf_le :
        sInf ((fun v : V ↦ (G.induce ({v}ᶜ : Set V)).treedepth) '' Set.univ) ≤
          (G.induce S).treedepth :=
      Nat.sInf_le ⟨r, Set.mem_univ r, rfl⟩
    omega

/-- Discrete intermediate value lemma for `SimpleGraph.treedepth`: if `k ≤ G.treedepth`, there
exists `S : Set V` such that `(G.induce S).treedepth = k`. -/
theorem exists_induce_treedepth_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ G.treedepth) : ∃ S : Set V, (G.induce S).treedepth = k := by
  classical
  have haux : ∀ (n : ℕ) (U : Set V), U.ncard = n → k ≤ (G.induce U).treedepth →
      ∃ S : Set V, S ⊆ U ∧ (G.induce S).treedepth = k := by
    intro n
    induction n with
    | zero =>
      intro U hU hkU
      have hempty : U = ∅ := (Set.ncard_eq_zero).mp hU
      subst hempty
      have h0 : (G.induce (∅ : Set V)).treedepth = 0 := treedepth_of_isEmpty _
      exact ⟨∅, Set.Subset.rfl, by omega⟩
    | succ n ih =>
      intro U hU hkU
      by_cases heq : (G.induce U).treedepth = k
      · exact ⟨U, Set.Subset.rfl, heq⟩
      · have hgt : k < (G.induce U).treedepth := lt_of_le_of_ne hkU (Ne.symm heq)
        have hUne : U.Nonempty := (Set.ncard_pos).mp (by omega)
        obtain ⟨u, huU⟩ := hUne
        let U' : Set V := U \ {u}
        have hU'_card : U'.ncard = n := by
          rw [Set.ncard_sdiff_singleton_of_mem huU, hU]; omega
        have heq_ind : ((G.induce U).induce ({⟨u, huU⟩}ᶜ : Set U)) ≃g (G.induce U') :=
          { toEquiv :=
              { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
                invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        have hdel := (G.induce U).treedepth_le_induce_compl_singleton_add_one ⟨u, huU⟩
        rw [heq_ind.treedepth_eq] at hdel
        obtain ⟨S, hSU', hSk⟩ := ih U' hU'_card (by omega)
        exact ⟨S, hSU'.trans Set.sdiff_subset, hSk⟩
  have hiso : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  obtain ⟨S, -, hSk⟩ :=
    haux (Set.univ : Set V).ncard Set.univ rfl (hk.trans hiso.symm.treedepth_eq.le)
  exact ⟨S, hSk⟩

/-- For any finite simple graph `G`, `G.treedepth` is the supremum of `(G.induce c.supp).treedepth`
over its connected components `c : G.ConnectedComponent` (`0` if `V` is empty). -/
theorem treedepth_eq_sSup_connectedComponent [Finite V] (G : SimpleGraph V) :
    G.treedepth =
      sSup ((fun c : G.ConnectedComponent ↦ (G.induce c.supp).treedepth) '' Set.univ) := by
  classical
  by_cases hne : Nonempty V
  · have : Nonempty V := hne
    have hbdd_cc : BddAbove
        ((fun c : G.ConnectedComponent ↦ (G.induce c.supp).treedepth) '' Set.univ) :=
      ⟨G.treedepth, by rintro _ ⟨c, -, rfl⟩; exact G.treedepth_induce_le c.supp⟩
    apply le_antisymm
    · have hc_opt : ∀ c : G.ConnectedComponent,
          ∃ Fc : Digraph c.supp, Fc.IsRootedForest ∧ G.induce c.supp ≤ Fc.forestClosure ∧
            Fc.forestHeight = (G.induce c.supp).treedepth :=
        fun c ↦ (G.induce c.supp).exists_isRootedForest_forestHeight_eq_treedepth
      choose Fc hFc hGc hhtc using hc_opt
      let F : Digraph V :=
        ⟨fun u v ↦ ∃ (c : G.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
          (Fc c).Adj ⟨u, hu⟩ ⟨v, hv⟩⟩
      have hsame : ∀ {u v : V}, ReflTransGen F.Adj u v →
          G.connectedComponentMk u = G.connectedComponentMk v := by
        intro u v h
        induction h with
        | refl => rfl
        | tail _ hadj ih =>
          obtain ⟨c, hu, hv, _⟩ := hadj
          exact ih.trans (hu.trans hv.symm)
      have htr : ∀ (c : G.ConnectedComponent) (u v : c.supp),
          ReflTransGen F.Adj u.1 v.1 ↔ ReflTransGen (Fc c).Adj u v := by
        intro c u v
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · generalize hx : u.1 = x at h
          generalize hy : v.1 = y at h
          induction h generalizing u v with
          | refl =>
            have heq : u = v := Subtype.ext (hx.trans hy.symm)
            exact heq ▸ ReflTransGen.refl
          | @tail b w hxb hbw ih =>
            obtain ⟨d, hbd, hwd, hadj_d⟩ := hbw
            have hd_eq : d = c := hwd.symm.trans (hy ▸ v.2)
            cases hd_eq
            let b' : c.supp := ⟨b, hbd⟩
            have h1 : ReflTransGen (Fc c).Adj u b' := ih u b' hx rfl
            have h2 : (Fc c).Adj b' v := by
              have hv_eq : (⟨w, hwd⟩ : c.supp) = v := Subtype.ext hy.symm
              rwa [hv_eq] at hadj_d
            exact h1.tail h2
        · induction h with
          | refl => exact ReflTransGen.refl
          | @tail b w _ hbw ih =>
            exact ih.tail ⟨c, b.2, w.2, hbw⟩
      have hplus : ∀ (c : G.ConnectedComponent) (u v : c.supp),
          TransGen F.Adj u.1 v.1 → TransGen (Fc c).Adj u v := by
        intro c u v h
        rcases TransGen.tail'_iff.mp h with ⟨b, hub, d, hbd, hvd, hadj_d⟩
        have hd_eq : d = c := hvd.symm.trans v.2
        cases hd_eq
        let b' : c.supp := ⟨b, hbd⟩
        have h1 : ReflTransGen (Fc c).Adj u b' := (htr c u b').mp hub
        exact TransGen.tail' h1 hadj_d
      have hAc : F.IsAcyclic := fun v hvv ↦
        (hFc (G.connectedComponentMk v)).isAcyclic ⟨v, rfl⟩
          (hplus (G.connectedComponentMk v) ⟨v, rfl⟩ ⟨v, rfl⟩ hvv)
      have hOut : F.IsOutForest := ⟨hAc, fun u₁ u₂ v ⟨c₁, hu₁, hv₁, h₁⟩ ⟨c₂, hu₂, hv₂, h₂⟩ ↦ by
        have hc_eq : c₂ = c₁ := hv₂.symm.trans hv₁
        cases hc_eq
        exact congrArg Subtype.val ((hFc c₁).eq_of_adj_right h₁ h₂)⟩
      refine treedepth_le_iff.mpr ⟨F, hOut.isRootedForest, fun u v huv ↦ ⟨huv.ne, ?_⟩, ?_⟩
      · let c := G.connectedComponentMk u
        have huv_c : G.connectedComponentMk u = G.connectedComponentMk v :=
          ConnectedComponent.sound ⟨Walk.cons huv Walk.nil⟩
        let u' : c.supp := ⟨u, rfl⟩
        let v' : c.supp := ⟨v, huv_c.symm⟩
        have hadj_c : (G.induce c.supp).Adj u' v' := huv
        exact ((hGc c) hadj_c).2.imp (htr c u' v').mpr (htr c v' u').mpr
      · rw [Digraph.forestHeight_le_iff]
        intro v
        let c := G.connectedComponentMk v
        let v' : c.supp := ⟨v, rfl⟩
        have hsub : {u : V | ReflTransGen F.Adj u v} ⊆
            Subtype.val '' {u : c.supp | ReflTransGen (Fc c).Adj u v'} := by
          intro u hu
          have huc : u ∈ c.supp := hsame hu
          exact ⟨⟨u, huc⟩, (htr c ⟨u, huc⟩ v').mp hu, rfl⟩
        have hcard : F.rootedHeight v ≤ (Fc c).rootedHeight v' := by
          rw [Digraph.rootedHeight_def, Digraph.rootedHeight_def]
          calc {u : V | ReflTransGen F.Adj u v}.ncard
              ≤ (Subtype.val '' {u : c.supp | ReflTransGen (Fc c).Adj u v'}).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = {u : c.supp | ReflTransGen (Fc c).Adj u v'}.ncard :=
                Set.ncard_image_of_injective _ Subtype.val_injective
        exact (hcard.trans ((Fc c).rootedHeight_le_forestHeight v')).trans
          ((hhtc c).trans_le (le_csSup hbdd_cc ⟨c, Set.mem_univ c, rfl⟩))
    · exact csSup_le (Set.Nonempty.image _ Set.univ_nonempty)
        (by rintro _ ⟨c, -, rfl⟩; exact G.treedepth_induce_le c.supp)
  · have hE : IsEmpty V := not_nonempty_iff.mp hne
    rw [treedepth_of_isEmpty,
      Set.univ_eq_empty_iff.mpr (inferInstance : IsEmpty G.ConnectedComponent),
      Set.image_empty, csSup_empty]
    rfl

/-- If `1 ≤ k ≤ G.treedepth`, there exists a connected induced subgraph `G.induce S` with
`(G.induce S).treedepth = k`. -/
theorem exists_connected_induce_treedepth_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ G.treedepth) :
    ∃ S : Set V, (G.induce S).Connected ∧ (G.induce S).treedepth = k := by
  classical
  obtain ⟨U, hUk⟩ := exists_induce_treedepth_eq hk
  let H := G.induce U
  have : Nonempty U := by
    by_contra hE
    have hEU : IsEmpty U := not_nonempty_iff.mp hE
    have h0 : H.treedepth = 0 := @treedepth_of_isEmpty U hEU H
    change H.treedepth = k at hUk
    omega
  let instFT5 : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨c, -, hc_max⟩ :=
    exists_max_image (Finset.univ : Finset H.ConnectedComponent)
      (fun c ↦ (H.induce c.supp).treedepth) Finset.univ_nonempty
  have hc_eq : (H.induce c.supp).treedepth = k := by
    have hsup := H.treedepth_eq_sSup_connectedComponent
    change H.treedepth = k at hUk
    rw [hUk] at hsup
    apply le_antisymm
    · rw [hsup]
      exact le_csSup ⟨k, by rintro _ ⟨d, -, rfl⟩; rw [← hUk]; exact H.treedepth_induce_le d.supp⟩
        ⟨c, Set.mem_univ c, rfl⟩
    · rw [hsup]
      exact csSup_le (Set.Nonempty.image _ ⟨c, Set.mem_univ c⟩)
        (by rintro _ ⟨d, -, rfl⟩; exact hc_max d (Finset.mem_univ d))
  let S : Set V := Subtype.val '' c.supp
  have heq : (G.induce S) ≃g (H.induce c.supp) :=
    { toEquiv :=
        { toFun := fun x ↦
            let hxU : x.1 ∈ U := by rcases x.2 with ⟨u, _, hux⟩; rw [← hux]; exact u.2
            ⟨⟨x.1, hxU⟩, by
              rcases x.2 with ⟨u, hu, hux⟩
              have heq_u : (⟨x.1, hxU⟩ : U) = u := Subtype.ext hux.symm
              rwa [heq_u]⟩
          invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hconn_c : (H.induce c.supp).Connected := c.connected_toSimpleGraph
  exact ⟨S, heq.connected_iff.mpr hconn_c, heq.treedepth_eq.trans hc_eq⟩

/-- Full recursive formula for `SimpleGraph.treedepth` across singleton, connected multi-vertex,
and disconnected (or empty) graphs. -/
theorem treedepth_recurrence [Finite V] (G : SimpleGraph V) :
    G.treedepth =
      if Nat.card V = 1 then 1
      else if Nat.card G.ConnectedComponent = 1 ∧ 1 < Nat.card V then
        1 + sInf ((fun v : V ↦ (G.induce ({v}ᶜ : Set V)).treedepth) '' Set.univ)
      else sSup ((fun c : G.ConnectedComponent ↦ (G.induce c.supp).treedepth) '' Set.univ) := by
  classical
  split_ifs with h1 h2
  · exact treedepth_eq_one_of_natCard_eq_one h1
  · have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    have hsub : Subsingleton G.ConnectedComponent := Finite.card_le_one_iff_subsingleton.mp h2.1.le
    have hconn : G.Connected :=
      ⟨fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩
    exact hconn.treedepth_eq_one_add_sInf h2.2
  · exact G.treedepth_eq_sSup_connectedComponent

/-- On a nonempty finite carrier, `G.treewidth + 1 ≤ G.treedepth`. -/
theorem treewidth_add_one_le_treedepth_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 ≤ G.treedepth := by
  obtain ⟨F, hF, hle, hht⟩ := G.exists_isRootedForest_forestHeight_eq_treedepth
  have hpos : 1 ≤ F.forestHeight := F.one_le_forestHeight
  have htw : G.treewidth ≤ F.forestHeight - 1 := by
    rw [treewidth_le_iff_exists_isChordal_supergraph]
    refine ⟨F.forestClosure, hle, hF.isChordal_forestClosure, ?_⟩
    have hcl := hF.cliqueNum_forestClosure_le
    omega
  omega

/-- For every finite simple graph `G` (including on empty carriers),
`G.treewidth ≤ G.treedepth - 1`. -/
theorem treewidth_le_treedepth_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ G.treedepth - 1 := by
  by_cases hne : Nonempty V
  · have : Nonempty V := hne
    have hle := G.treewidth_add_one_le_treedepth_of_nonempty
    omega
  · have hE : IsEmpty V := not_nonempty_iff.mp hne
    have htw0 : G.treewidth = 0 :=
      treewidth_eq_zero_iff.mpr (Subsingleton.elim G ⊥)
    omega

end Treedepth

end SimpleGraph
