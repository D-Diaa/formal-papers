module

public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.OneSubdivision
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ENat.Basic

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.ENat.Lattice

/-!
# Leaf Powers, Leaf Rank, Leaf Span, and Radial Subtree Models

This module develops the theory of `k`-leaf powers, leaf rank, leaf span, and radial subtree
models on canonical `Mathlib` `SimpleGraph` carriers:

1. **`k`-leaf roots and `k`-leaf powers (`SimpleGraph.IsKLeafRoot`, `SimpleGraph.IsKLeafPower`,
   `SimpleGraph.IsLeafPower`)**: isomorphism invariance, closure under induced subgraphs and
   graph embeddings via subtree hulls (`SimpleGraph.subtreeHull`), closure under `k ↦ k + 2`
   (attaching pendant leaves) and `k ↦ 2 * k` (`1`-subdivision via `SimpleGraph.oneSubdivision`),
   and realization of every even `m ≥ 2 * k`.
2. **Leaf rank and leaf span (`SimpleGraph.leafRank`, `SimpleGraph.leafSpan`)**: minimum-rank
   characterizations in `ℕ∞`, finiteness (`leafSpan < ⊤`) for leaf-power families on `Fin n`,
   and monotonicity.
3. **Radial subtree models (`SimpleGraph.IsRSModel`, `SimpleGraph.HasRSModel`)**: equivalence
   between ball-intersection and distance-sum adjacency (`IsTree.exists_dist_le_and_dist_le_iff`),
   subtree property of metric balls in trees, exact distances in `T.oneSubdivision`, construction
   of bounded-radius models from `k`-leaf roots (`IsKLeafRoot.exists_isRSModel`) and induced
   lower bounds on `leafRank` (`le_leafRank_of_forall_isRSModel`), construction of
   `(2 * k + 2)`-leaf roots from radial subtree models on finite graphs (`IsRSModel.isLeafPower`),
   and the equivalence `hasRSModel_iff_isLeafPower` for finite graphs.
4. **Concrete positive and negative witnesses**: `completeGraph (Fin 3)` (and `⊤ : SimpleGraph V`)
   is a `2`-leaf power with `leafRank = 2`, whereas `cycleGraph 4` has no radial subtree model and
   is not a leaf power (proved via the tree four-point inequality).
-/

public section

namespace SimpleGraph

universe u v w

/-! ### 1. Tree Distance, Subtree Hulls, and `1`-Subdivision Helpers -/

section TreeHelpers

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism induces a canonical equivalence between leaf sets. -/
def Iso.leafSetEquiv (e : G ≃g H) : G.leafSet ≃ H.leafSet where
  toFun x := ⟨e x.1, (e.isLeaf_iff x.1).mp x.2⟩
  invFun y :=
    ⟨e.symm y.1, (e.isLeaf_iff (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp, grind =]
theorem Iso.leafSetEquiv_apply_coe (e : G ≃g H) (x : G.leafSet) :
    ((e.leafSetEquiv x : H.leafSet) : W) = e x.1 := by
  unfold Iso.leafSetEquiv; rfl

@[simp, grind =]
theorem Iso.leafSetEquiv_symm_apply_coe (e : G ≃g H) (y : H.leafSet) :
    ((e.leafSetEquiv.symm y : G.leafSet) : V) = e.symm y.1 := by
  unfold Iso.leafSetEquiv; rfl

private def graphOfEquiv (e : W ≃ V) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.irrefl h⟩

private def graphOfEquivIso (e : W ≃ V) (G : SimpleGraph V) : graphOfEquiv e G ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

private lemma exists_adj_of_reachable_ne {I : Type*} {G : SimpleGraph I} {a b : I}
    (hr : G.Reachable a b) (hne : a ≠ b) : ∃ z : I, G.Adj a z := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Distances in a subtree of a tree agree with distances in the ambient tree. -/
theorem IsTree.dist_coe {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {S : T.Subgraph}
    (hS : S.IsSubtree) (x y : S.verts) : S.coe.dist x y = T.dist x.1 y.1 := by
  let p : S.coe.Walk x y := hS.isTree.uniquePath x y
  have hp : p.IsPath := hS.isTree.uniquePath_isPath x y
  have hq : p.map S.hom = hT.uniquePath x.1 y.1 :=
    hT.uniquePath_eq_of_isPath (hp.map S.hom_injective)
  have hlen : p.length = (hT.uniquePath x.1 y.1).length :=
    (Walk.length_map S.hom p).symm.trans (by rw [hq]; rfl)
  calc S.coe.dist x y = p.length := (hS.isTree.uniquePath_length_eq_dist x y).symm
    _ = (hT.uniquePath x.1 y.1).length := hlen
    _ = T.dist x.1 y.1 := hT.uniquePath_length_eq_dist x.1 y.1

/-- Every leaf of the subtree hull of a nontrivial set `A` in a tree must belong to `A`. -/
theorem IsTree.mem_of_isLeaf_coe_subtreeHull {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {A : Set I} (hA : A.Nontrivial) {x : (T.subtreeHull A).verts}
    (hx : (T.subtreeHull A).coe.IsLeaf x) : x.1 ∈ A := by
  classical
  by_contra hxA
  let H := T.subtreeHull A
  have hH : H.IsSubtree := hT.isSubtree_subtreeHull hA.nonempty
  let H' : T.Subgraph := H.deleteVerts {x.1}
  have hAH' : A ⊆ H'.verts := fun a ha ↦ by
    rw [Subgraph.deleteVerts_verts]
    exact ⟨T.subset_verts_subtreeHull A ha, fun hax ↦ hxA (hax ▸ ha)⟩
  have hwalk : ∀ {a b : H.verts} (q : H.coe.Walk a b), (∀ w ∈ q.support, w ≠ x) →
      ∀ ha hb, H'.coe.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q hq ha hb
    induction q with
    | nil => exact Reachable.rfl
    | @cons c d _ hcd _ ih =>
      have hd : d ≠ x := hq d (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hd' : d.1 ∈ H'.verts := by
        rw [Subgraph.deleteVerts_verts]; exact ⟨d.2, fun h ↦ hd (Subtype.ext h)⟩
      have hc_not : c.1 ∉ ({x.1} : Set I) :=
        ((Set.ext_iff.mp Subgraph.deleteVerts_verts c.1).mp ha).2
      have hd_not : d.1 ∉ ({x.1} : Set I) :=
        ((Set.ext_iff.mp Subgraph.deleteVerts_verts d.1).mp hd').2
      have hstep : H'.coe.Adj ⟨c.1, ha⟩ ⟨d.1, hd'⟩ := by
        rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
        exact ⟨c.2, hc_not, d.2, hd_not, hcd⟩
      exact hstep.reachable.trans (ih (fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)) hd' hb)
  have hH'_conn : H'.Connected := by
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    obtain ⟨a₀, ha₀⟩ := hA.nonempty
    refine ⟨⟨a₀, hAH' ha₀⟩, fun v ↦ ?_⟩
    have hv' : v.1 ∈ H.verts ∧ v.1 ∉ ({x.1} : Set I) :=
      (Set.ext_iff.mp Subgraph.deleteVerts_verts v.1).mp v.2
    have ha' : a₀ ∈ H.verts ∧ a₀ ∉ ({x.1} : Set I) :=
      (Set.ext_iff.mp Subgraph.deleteVerts_verts a₀).mp (hAH' ha₀)
    obtain ⟨p, hp⟩ := hH.isTree.connected.exists_isPath ⟨a₀, ha'.1⟩ ⟨v.1, hv'.1⟩
    have hx_not : x ∉ p.support := hp.isTrail.notMem_support_of_subsingleton_neighborSet
      (fun h ↦ ha'.2 (congrArg Subtype.val h).symm)
      (fun h ↦ hv'.2 (congrArg Subtype.val h).symm) hx.subsingleton_neighborSet
    exact hwalk p (fun w hw hwx ↦ hx_not (hwx ▸ hw)) (hAH' ha₀) v.2
  have hle : H ≤ H' := subtreeHull_le_of_isSubtree
    ((Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic H').mpr hH'_conn) hAH'
  exact ((Set.ext_iff.mp Subgraph.deleteVerts_verts x.1).mp (hle.1 x.2)).2 rfl

/-- Any leaf of `T` lying in the subtree hull of a nontrivial set `A` remains a leaf of
`(T.subtreeHull A).coe`. -/
theorem IsTree.isLeaf_coe_subtreeHull_of_isLeaf {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {A : Set I} (hA : A.Nontrivial) {x : (T.subtreeHull A).verts}
    (hx : T.IsLeaf x.1) : (T.subtreeHull A).coe.IsLeaf x := by
  let H := T.subtreeHull A
  have hH : H.IsSubtree := hT.isSubtree_subtreeHull hA.nonempty
  obtain ⟨y, hyA, hyx⟩ := hA.exists_ne x.1
  obtain ⟨z, hxz⟩ := exists_adj_of_reachable_ne
    (hH.connected x ⟨y, T.subset_verts_subtreeHull A hyA⟩)
    (fun h ↦ hyx (congrArg Subtype.val h).symm)
  exact ⟨z, hxz, fun w hxw ↦ Subtype.ext (hx.eq_of_adj (H.hom.map_adj hxw) (H.hom.map_adj hxz))⟩

/-- For a nontrivial set `A ⊆ T.leafSet`, the leaves of `(T.subtreeHull A).coe` are precisely
the vertices in `A`. -/
theorem IsTree.leafSet_coe_subtreeHull_eq {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {A : Set I} (hA : A.Nontrivial) (hleaf : A ⊆ T.leafSet) :
    (T.subtreeHull A).coe.leafSet = {x : (T.subtreeHull A).verts | x.1 ∈ A} := by
  ext x
  exact ⟨fun hx ↦ hT.mem_of_isLeaf_coe_subtreeHull hA hx,
    fun hxA ↦ hT.isLeaf_coe_subtreeHull_of_isLeaf hA (hleaf hxA)⟩

private lemma walk_lift_oneSubdivision {I : Type*} {T : SimpleGraph I} {x y : I}
    (p : T.Walk x y) :
    ∃ q : T.oneSubdivision.Walk (.inl x) (.inl y), q.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b _ hab _ ih =>
    obtain ⟨q, hq⟩ := ih
    let e : T.edgeSet := ⟨s(a, b), T.mem_edgeSet.mpr hab⟩
    have h1 : T.oneSubdivision.Adj (.inl a) (.inr e) :=
      oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left a b)
    have h2 : T.oneSubdivision.Adj (.inr e) (.inl b) :=
      oneSubdivision_adj_inr_inl.mpr (Sym2.mem_mk_right a b)
    exact ⟨.cons h1 (.cons h2 q), by simp [hq]; omega⟩

private lemma walk_contract_oneSubdivision {I : Type*} {T : SimpleGraph I} {x y : I}
    (w : T.oneSubdivision.Walk (.inl x) (.inl y)) :
    ∃ q : T.Walk x y, 2 * q.length ≤ w.length := by
  classical
  suffices h : ∀ (n : ℕ) {a b : I} (w : T.oneSubdivision.Walk (.inl a) (.inl b)),
      w.length ≤ n → ∃ q : T.Walk a b, 2 * q.length ≤ w.length from h w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro a b w hw
    cases w with
    | nil => exact ⟨.nil, by simp⟩
    | cons _ _ => simp at hw
  | succ n ih =>
    intro a b w hw
    cases w with
    | nil => exact ⟨.nil, by simp⟩
    | @cons _ z _ h1 w₁ =>
      cases w₁ with
      | nil => exact False.elim (oneSubdivision_adj_inl_inl h1)
      | @cons _ z' _ h2 w₂ =>
        rcases z with _ | e
        · exact False.elim (oneSubdivision_adj_inl_inl h1)
        · rcases z' with c | _
          · obtain ⟨q, hq⟩ := ih w₂ (by simp at hw; omega)
            by_cases hac : a = c
            · subst hac; exact ⟨q, by simp only [Walk.length_cons]; omega⟩
            · have hae : a ∈ e.1 := oneSubdivision_adj_inl_inr.mp h1
              have hce : c ∈ e.1 := oneSubdivision_adj_inr_inl.mp h2
              have he_eq : e.1 = s(a, c) := by
                rcases e with ⟨s, _⟩
                induction s using Sym2.ind with
                | _ u v =>
                  rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
                    rcases Sym2.mem_iff.mp hce with rfl | rfl
                  · exact False.elim (hac rfl)
                  · rfl
                  · exact Sym2.eq_swap
                  · exact False.elim (hac rfl)
              refine ⟨.cons (T.mem_edgeSet.mp (he_eq ▸ e.2)) q, ?_⟩
              simp only [Walk.length_cons]; omega
          · exact False.elim (oneSubdivision_adj_inr_inr h2)

/-- Distances between original vertices double in the `1`-subdivision of a tree. -/
theorem IsTree.dist_oneSubdivision_inl {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (x y : I) : T.oneSubdivision.dist (.inl x) (.inl y) = 2 * T.dist x y := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  obtain ⟨q, hq⟩ := walk_lift_oneSubdivision p
  have hle : T.oneSubdivision.dist (.inl x) (.inl y) ≤ 2 * T.dist x y := by
    rw [← hp, ← hq]; exact dist_le q
  obtain ⟨w, hw⟩ := hT.oneSubdivision.connected.exists_walk_length_eq_dist (.inl x) (.inl y)
  obtain ⟨r, hr⟩ := walk_contract_oneSubdivision w
  have hge : 2 * T.dist x y ≤ T.oneSubdivision.dist (.inl x) (.inl y) := by
    rw [← hw]; exact le_trans (Nat.mul_le_mul_left 2 (dist_le r)) hr
  exact le_antisymm hle hge

/-- Every leaf of `H.oneSubdivision` is an original leaf vertex `.inl x`. -/
theorem isLeaf_oneSubdivision_iff {I : Type*} (H : SimpleGraph I) (z : OneSubdivVertex H) :
    H.oneSubdivision.IsLeaf z ↔ ∃ x : I, z = .inl x ∧ H.IsLeaf x := by
  rcases z with x | e
  · constructor
    · rintro ⟨w, hw, huniq⟩
      rcases w with _ | ⟨q, hq⟩
      · exact False.elim (oneSubdivision_adj_inl_inl hw)
      · have hxq : x ∈ q := oneSubdivision_adj_inl_inr.mp hw
        induction q using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp hq
          obtain ⟨y, hxy, hsq⟩ : ∃ y, H.Adj x y ∧ s(a, b) = s(x, y) := by
            rcases Sym2.mem_iff.mp hxq with rfl | rfl
            · exact ⟨b, hab, rfl⟩
            · exact ⟨a, hab.symm, Sym2.eq_swap⟩
          refine ⟨x, rfl, y, hxy, fun u hxu ↦ ?_⟩
          let eu : H.edgeSet := ⟨s(x, u), H.mem_edgeSet.mpr hxu⟩
          have heu : H.oneSubdivision.Adj (.inl x) (.inr eu) :=
            oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left x u)
          have heq : s(x, u) = s(x, y) :=
            (congrArg Subtype.val (Sum.inr.inj (huniq (.inr eu) heu))).trans hsq
          rcases Sym2.eq_iff.mp heq with ⟨_, huy⟩ | ⟨hxu', _⟩
          · exact huy
          · exact False.elim (H.ne_of_adj hxy hxu')
    · rintro ⟨_, hx', y, hxy, huniq⟩
      obtain rfl := Sum.inl.inj hx'
      let e : H.edgeSet := ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩
      refine ⟨.inr e, oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left x y), fun w hw ↦ ?_⟩
      rcases w with _ | ⟨q, hq⟩
      · exact False.elim (oneSubdivision_adj_inl_inl hw)
      · have hxq : x ∈ q := oneSubdivision_adj_inl_inr.mp hw
        congr 1; apply Subtype.ext; dsimp [e]
        induction q using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp hq
          rcases Sym2.mem_iff.mp hxq with rfl | rfl
          · rw [huniq b hab]
          · rw [huniq a hab.symm, Sym2.eq_swap]
  · simp only [reduceCtorEq, false_and, exists_false, iff_false]
    intro hleaf
    rcases e with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp hq)
      have ha : H.oneSubdivision.Adj (.inr ⟨s(a, b), hq⟩) (.inl a) :=
        oneSubdivision_adj_inr_inl.mpr (Sym2.mem_mk_left a b)
      have hb : H.oneSubdivision.Adj (.inr ⟨s(a, b), hq⟩) (.inl b) :=
        oneSubdivision_adj_inr_inl.mpr (Sym2.mem_mk_right a b)
      exact hab (Sum.inl.inj (hleaf.eq_of_adj ha hb))

private lemma walk_exists_dist_le_split {I : Type*} {G : SimpleGraph I} {x y : I}
    (p : G.Walk x y) :
    ∀ {j : ℕ}, j ≤ p.length → ∃ z : I, G.dist x z ≤ j ∧ G.dist z y ≤ p.length - j := by
  induction p with
  | nil =>
    intro j _
    exact ⟨_, by rw [dist_self]; exact Nat.zero_le _, by rw [dist_self]; exact Nat.zero_le _⟩
  | @cons a b _ hab q ih =>
    intro j hj
    cases j with
    | zero => exact ⟨a, by simp, by simpa using dist_le (Walk.cons hab q)⟩
    | succ j' =>
      obtain ⟨z, hxz, hzy⟩ := @ih j' (by dsimp only [Walk.length_cons] at hj; omega)
      have htri := hab.reachable.dist_triangle_left z
      have hab1 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
      exact ⟨z, by omega, by dsimp only [Walk.length_cons]; omega⟩

/-- In a tree, two closed metric balls `B(x, r₁)` and `B(y, r₂)` intersect iff
`T.dist x y ≤ r₁ + r₂`. -/
theorem IsTree.exists_dist_le_and_dist_le_iff {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {x y : I} {r₁ r₂ : ℕ} :
    (∃ z : I, T.dist z x ≤ r₁ ∧ T.dist z y ≤ r₂) ↔ T.dist x y ≤ r₁ + r₂ := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    have htri : T.dist x y ≤ T.dist x z + T.dist z y := hT.connected.dist_triangle
    rw [T.dist_comm] at hzx; omega
  · intro hle
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
    by_cases hr : r₁ ≤ p.length
    · obtain ⟨z, hxz, hzy⟩ := walk_exists_dist_le_split p hr
      refine ⟨z, ?_, by omega⟩; rwa [T.dist_comm]
    · refine ⟨y, ?_, by simp⟩; rw [T.dist_comm]; omega

/-- Every closed metric ball `{z | T.dist z x ≤ d}` induces a tree in a tree `T`. -/
theorem IsTree.isTree_induce_ball {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (x : I) (d : ℕ) : (T.induce {z : I | T.dist z x ≤ d}).IsTree := by
  let S : Set I := {z : I | T.dist z x ≤ d}
  have hconn : (T.induce S).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x, by simp [S]⟩, fun z ↦ ?_⟩
    let p : T.Walk z.1 x := hT.uniquePath z.1 x
    have hmem : ∀ w ∈ p.support, w ∈ S := fun w hw ↦ by
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have hzx : T.dist z.1 x ≤ d := z.2
      change T.dist w x ≤ d; omega
    exact Reachable.symm ⟨(p.induce S hmem).copy rfl rfl⟩
  exact ⟨hconn, hT.isAcyclic.induce S⟩

/-- Every closed metric ball `{z | T.dist z x ≤ d}` determines a subtree of a tree `T`. -/
theorem IsTree.isSubtree_induce_ball {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (x : I) (d : ℕ) : ((⊤ : T.Subgraph).induce {z : I | T.dist z x ≤ d}).IsSubtree := by
  rw [Subgraph.isSubtree_def, ← T.induce_eq_coe_induce_top]
  exact hT.isTree_induce_ball x d

private lemma exists_median_of_tree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b c : I) :
    ∃ m : I, m ∈ (hT.pathSubgraph a b).verts ∧ m ∈ (hT.pathSubgraph a c).verts ∧
      m ∈ (hT.pathSubgraph b c).verts := by
  by_cases hbc : b ∈ (hT.pathSubgraph a c).verts
  · exact ⟨b, hT.right_mem_verts_pathSubgraph a b, hbc, hT.left_mem_verts_pathSubgraph b c⟩
  · have hwalk : ∀ {u v : I} (q : T.Walk u v), u ∈ (hT.pathSubgraph a b).verts →
        u ∉ (hT.pathSubgraph a v).verts →
        (∀ w ∈ q.support, w ∈ (hT.pathSubgraph b v).verts) →
        ∃ m, m ∈ (hT.pathSubgraph a b).verts ∧ m ∈ (hT.pathSubgraph a v).verts ∧
          m ∈ (hT.pathSubgraph b v).verts := by
      intro u v q
      induction q with
      | nil =>
        intro _ hv_not _
        exact False.elim (hv_not (hT.right_mem_verts_pathSubgraph a _))
      | @cons x y v huv _ ih =>
        intro hx_ab hx_not hsub
        have hy_bv : y ∈ (hT.pathSubgraph b v).verts :=
          hsub y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        by_cases hy_av : y ∈ (hT.pathSubgraph a v).verts
        · have hy_ab : y ∈ (hT.pathSubgraph a b).verts := by
            by_contra hy_not
            have hp_ax := hT.uniquePath_isPath a x
            have hle_ax := hT.pathSubgraph_le_left_of_mem_verts hx_ab
            have hy_not_ax : y ∉ (hT.uniquePath a x).support := fun hy_mem ↦
              hy_not (hle_ax.1 ((hT.mem_verts_pathSubgraph_iff).mpr hy_mem))
            have hp_ay : ((hT.uniquePath a x).concat huv).IsPath := by
              rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append]
              exact hp_ax.support_nodup.concat hy_not_ax
            have hle_ay := hT.pathSubgraph_le_left_of_mem_verts hy_av
            have hx_ay : x ∈ (hT.pathSubgraph a y).verts := by
              rw [hT.mem_verts_pathSubgraph_iff, ← hT.uniquePath_eq_of_isPath hp_ay,
                Walk.support_concat]
              exact List.mem_append_left _ (Walk.end_mem_support _)
            exact hx_not (hle_ay.1 hx_ay)
          exact ⟨y, hy_ab, hy_av, hy_bv⟩
        · have hy_ab : y ∈ (hT.pathSubgraph a b).verts := by
            rcases hT.verts_pathSubgraph_subset_union b a v hy_bv with hy_ba | hy_av'
            · rwa [hT.pathSubgraph_symm]
            · exact False.elim (hy_av hy_av')
          exact ih hy_ab hy_av fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw)
    exact hwalk (hT.uniquePath b c) (hT.right_mem_verts_pathSubgraph a b) hbc
      fun w hw ↦ (hT.mem_verts_pathSubgraph_iff).mpr hw

/-- **Tree four-point inequality**: for any four vertices `a, b, c, d` in a tree `T`,
`T.dist a c + T.dist b d ≤ max (T.dist a b + T.dist c d) (T.dist a d + T.dist b c)`. -/
theorem IsTree.dist_add_dist_le_max_of_four {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b c d : I) :
    T.dist a c + T.dist b d ≤ max (T.dist a b + T.dist c d) (T.dist a d + T.dist b c) := by
  obtain ⟨m, hm_ab, hm_ac, hm_bc⟩ := exists_median_of_tree hT a b c
  rw [hT.mem_verts_pathSubgraph_iff] at hm_ab hm_ac hm_bc
  have hab := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_ab
  have hac := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_ac
  have hbc := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_bc
  by_cases hm_cd : m ∈ (hT.pathSubgraph c d).verts
  · rw [hT.mem_verts_pathSubgraph_iff] at hm_cd
    have hcd := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_cd
    have hbd : T.dist b d ≤ T.dist b m + T.dist m d := hT.connected.dist_triangle
    have hcm : T.dist c m = T.dist m c := dist_comm
    have hmb : T.dist m b = T.dist b m := dist_comm
    rw [hcm] at hcd
    rw [hmb] at hab
    exact le_trans (by omega : T.dist a c + T.dist b d ≤ T.dist a b + T.dist c d)
      (le_max_left _ _)
  · have hm_ad : m ∈ (hT.uniquePath a d).support := by
      rw [← hT.mem_verts_pathSubgraph_iff]
      have hsub := hT.verts_pathSubgraph_subset_union a d c
      rw [hT.pathSubgraph_symm d c] at hsub
      exact (hsub ((hT.mem_verts_pathSubgraph_iff).mpr hm_ac)).resolve_right hm_cd
    have hm_bd : m ∈ (hT.uniquePath b d).support := by
      rw [← hT.mem_verts_pathSubgraph_iff]
      have hsub := hT.verts_pathSubgraph_subset_union b d c
      rw [hT.pathSubgraph_symm d c] at hsub
      exact (hsub ((hT.mem_verts_pathSubgraph_iff).mpr hm_bc)).resolve_right hm_cd
    have had := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_ad
    have hbd := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_bd
    exact le_trans (by omega : T.dist a c + T.dist b d ≤ T.dist a d + T.dist b c)
      (le_max_right _ _)

end TreeHelpers

/-! ### 2. Attaching Pendant Paths to Trees -/

section PendantPaths

private def attachPendantPaths {I : Type v} {V : Type u} (T : SimpleGraph I)
    (c : V → I) (L : V → ℕ) : SimpleGraph (I ⊕ (Σ v : V, Fin (L v))) where
  Adj
    | .inl x, .inl y => T.Adj x y
    | .inl x, .inr p => x = c p.1 ∧ p.2.1 = 0
    | .inr p, .inl y => y = c p.1 ∧ p.2.1 = 0
    | .inr p, .inr q => ∃ _ : p.1 = q.1, p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1
  symm := ⟨fun x y h ↦ by
    rcases x with x | p <;> rcases y with y | q
    · exact h.symm
    · exact h
    · exact h
    · obtain ⟨hpq, h | h⟩ := h
      · exact ⟨hpq.symm, Or.inr h⟩
      · exact ⟨hpq.symm, Or.inl h⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | p
    · exact T.irrefl h
    · rcases h with ⟨_, h | h⟩ <;> omega⟩

@[simp] private lemma attachPendantPaths_adj_inl_inl {I : Type v} {V : Type u}
    {T : SimpleGraph I} {c : V → I} {L : V → ℕ} {x y : I} :
    (attachPendantPaths T c L).Adj (.inl x) (.inl y) ↔ T.Adj x y := Iff.rfl

@[simp] private lemma attachPendantPaths_adj_inl_inr {I : Type v} {V : Type u}
    {T : SimpleGraph I} {c : V → I} {L : V → ℕ} {x : I} {p : Σ v : V, Fin (L v)} :
    (attachPendantPaths T c L).Adj (.inl x) (.inr p) ↔ x = c p.1 ∧ p.2.1 = 0 := Iff.rfl

@[simp] private lemma attachPendantPaths_adj_inr_inl {I : Type v} {V : Type u}
    {T : SimpleGraph I} {c : V → I} {L : V → ℕ} {p : Σ v : V, Fin (L v)} {y : I} :
    (attachPendantPaths T c L).Adj (.inr p) (.inl y) ↔ y = c p.1 ∧ p.2.1 = 0 := Iff.rfl

@[simp] private lemma attachPendantPaths_adj_inr_inr {I : Type v} {V : Type u}
    {T : SimpleGraph I} {c : V → I} {L : V → ℕ} {p q : Σ v : V, Fin (L v)} :
    (attachPendantPaths T c L).Adj (.inr p) (.inr q) ↔
      ∃ _ : p.1 = q.1, p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 := Iff.rfl

private def pendantPathWalk {I : Type v} {V : Type u} (T : SimpleGraph I) (c : V → I)
    (L : V → ℕ) (v : V) :
    ∀ (n : ℕ) (hn : n < L v), (attachPendantPaths T c L).Walk (.inl (c v)) (.inr ⟨v, ⟨n, hn⟩⟩)
  | 0, _ => Walk.cons (by simp) .nil
  | n + 1, hn => (pendantPathWalk T c L v n (by omega)).concat (by simp)

private lemma pendantPathWalk_length {I : Type v} {V : Type u} (T : SimpleGraph I) (c : V → I)
    (L : V → ℕ) (v : V) :
    ∀ (n : ℕ) (hn : n < L v), (pendantPathWalk T c L v n hn).length = n + 1
  | 0, _ => rfl
  | n + 1, hn => by simp [pendantPathWalk, pendantPathWalk_length T c L v n (by omega)]

private lemma mem_support_pendantPathWalk {I : Type v} {V : Type u} (T : SimpleGraph I)
    (c : V → I) (L : V → ℕ) (v : V) :
    ∀ (n : ℕ) (hn : n < L v) (z : I ⊕ (Σ w : V, Fin (L w))),
      z ∈ (pendantPathWalk T c L v n hn).support →
        z = .inl (c v) ∨ ∃ j : Fin (L v), z = .inr ⟨v, j⟩ ∧ j.1 ≤ n
  | 0, hn, z, hz => by
    simp only [pendantPathWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, hn⟩, rfl, le_rfl⟩
  | n + 1, hn, z, hz => by
    simp only [pendantPathWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · rcases mem_support_pendantPathWalk T c L v n (by omega) z hz' with rfl | ⟨j, rfl, hj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl, by omega⟩
    · exact Or.inr ⟨⟨n + 1, hn⟩, rfl, le_rfl⟩

private lemma pendantPathWalk_support_nodup {I : Type v} {V : Type u} (T : SimpleGraph I)
    (c : V → I) (L : V → ℕ) (v : V) :
    ∀ (n : ℕ) (hn : n < L v), (pendantPathWalk T c L v n hn).support.Nodup
  | 0, _ => by simp [pendantPathWalk]
  | n + 1, hn => by
    rw [pendantPathWalk, Walk.support_concat, ← List.concat_eq_append]
    refine (pendantPathWalk_support_nodup T c L v n (by omega)).concat fun hmem ↦ ?_
    rcases mem_support_pendantPathWalk T c L v n (by omega) _ hmem with h1 | ⟨j, h2, hj⟩
    · cases h1
    · have h3 := congrArg (fun p : Σ w : V, Fin (L w) ↦ p.2.1) (Sum.inr.inj h2)
      dsimp at h3; omega

private lemma walk_invariant_of_deleteEdges {W : Type*} {G : SimpleGraph W} {P : W → Prop}
    {e : Sym2 W} (hstep : ∀ x y, (G.deleteEdges {e}).Adj x y → (P x ↔ P y)) :
    ∀ {x y}, (G.deleteEdges {e}).Walk x y → (P x ↔ P y)
  | _, _, .nil => Iff.rfl
  | _, _, .cons huw q => (hstep _ _ huw).trans (walk_invariant_of_deleteEdges hstep q)

private lemma isBridge_attachPendantPaths_inl_inr {I : Type v} {V : Type u} {T : SimpleGraph I}
    (c : V → I) (L : V → ℕ) (w : V) (j : Fin (L w)) (hj : j.1 = 0) :
    (attachPendantPaths T c L).IsBridge s(.inl (c w), .inr ⟨w, j⟩) := by
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : I ⊕ (Σ v : V, Fin (L v)) → Prop
    | .inl _ => False
    | .inr p => p.1 = w
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inl (c w), .inr ⟨w, j⟩)) (fun u z huz ↦ ?_) q
  · simp [P] at hinv
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huz
    rcases u with u | ⟨v₁, i₁⟩ <;> rcases z with z | ⟨v₂, i₂⟩
    · simp [P]
    · obtain ⟨rfl, hi0⟩ := hadj
      by_cases hvw : v₂ = w
      · subst hvw; obtain rfl : i₂ = j := Fin.ext (hi0.trans hj.symm); exact absurd rfl hne
      · simp [P, hvw]
    · obtain ⟨rfl, hi0⟩ := hadj
      by_cases hvw : v₁ = w
      · subst hvw
        obtain rfl : i₁ = j := Fin.ext (hi0.trans hj.symm)
        exact absurd Sym2.eq_swap hne
      · simp [P, hvw]
    · obtain ⟨hveq, _⟩ := hadj; dsimp only at hveq; dsimp only [P]; rw [hveq]

private lemma isBridge_attachPendantPaths_inr_inr_succ {I : Type v} {V : Type u}
    {T : SimpleGraph I} (c : V → I) (L : V → ℕ) (v : V) (i j : Fin (L v))
    (hij : i.1 + 1 = j.1) :
    (attachPendantPaths T c L).IsBridge s(.inr ⟨v, i⟩, .inr ⟨v, j⟩) := by
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
  let P : I ⊕ (Σ w : V, Fin (L w)) → Prop
    | .inl _ => False
    | .inr p => p.1 = v ∧ j.1 ≤ p.2.1
  have hinv := walk_invariant_of_deleteEdges (P := P)
    (e := s(.inr ⟨v, i⟩, .inr ⟨v, j⟩)) (fun u z huz ↦ ?_) q
  · dsimp only [P] at hinv
    have hji : (j : ℕ) ≤ (i : ℕ) := (hinv.mpr ⟨rfl, le_rfl⟩).2
    omega
  · obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huz
    rcases u with u | ⟨v₁, i₁⟩ <;> rcases z with z | ⟨v₂, i₂⟩
    · simp [P]
    · obtain ⟨_, hi0⟩ := hadj; dsimp only at hi0; dsimp only [P]
      exact iff_of_false False.elim fun ⟨rfl, hle⟩ ↦ by omega
    · obtain ⟨_, hi0⟩ := hadj; dsimp only at hi0; dsimp only [P]
      exact iff_of_false (fun ⟨rfl, hle⟩ ↦ by omega) False.elim
    · obtain ⟨hveq, hstep⟩ := hadj; dsimp only at hveq hstep
      subst hveq
      by_cases hv : v₁ = v
      · subst hv; dsimp only [P]
        rcases hstep with hstep | hstep
        · constructor <;> rintro ⟨_, hle⟩
          · exact ⟨rfl, by omega⟩
          · by_cases hi1 : i₁.1 < j.1
            · obtain rfl : i₁ = i := Fin.ext (by omega)
              obtain rfl : i₂ = j := Fin.ext (by omega)
              exact absurd rfl hne
            · exact ⟨rfl, by omega⟩
        · constructor <;> rintro ⟨_, hle⟩
          · by_cases hi2 : i₂.1 < j.1
            · obtain rfl : i₁ = j := Fin.ext (by omega)
              obtain rfl : i₂ = i := Fin.ext (by omega)
              exact absurd Sym2.eq_swap hne
            · exact ⟨rfl, by omega⟩
          · exact ⟨rfl, by omega⟩
      · simp [P, hv]

private def pendantProj {I : Type v} {V : Type u} (c : V → I) (L : V → ℕ) :
    I ⊕ (Σ v : V, Fin (L v)) → I :=
  Sum.elim id (fun p ↦ c p.1)

private lemma attachPendantPaths_isTree {I : Type v} {V : Type u} {T : SimpleGraph I}
    (hT : T.IsTree) (c : V → I) (L : V → ℕ) : (attachPendantPaths T c L).IsTree := by
  let T' := attachPendantPaths T c L
  have hconn : T'.Connected := by
    obtain ⟨x₀⟩ := hT.connected.nonempty
    rw [connected_iff_exists_forall_reachable]
    refine ⟨.inl x₀, fun z ↦ ?_⟩
    have hinl : ∀ x : I, T'.Reachable (.inl x₀) (.inl x) := fun x ↦ by
      obtain ⟨p⟩ := hT.connected x₀ x
      exact ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
    rcases z with x | ⟨v, j⟩
    · exact hinl x
    · exact (hinl (c v)).trans ⟨pendantPathWalk T c L v j.1 j.2⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | ⟨v, i⟩ <;> rcases b with y | ⟨w, j⟩
  · have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
    refine isBridge_iff.mpr fun ⟨q⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {u z}, (T'.deleteEdges {s(.inl x, .inl y)}).Walk u z →
        (T.deleteEdges {s(x, y)}).Reachable (pendantProj c L u) (pendantProj c L z) := by
      intro u z q
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | ⟨v₁, i₁⟩ <;> rcases p₂ with a₂ | ⟨v₂, i₂⟩
        · have hadjT : T.Adj a₁ a₂ := hadj
          have hne' : s(a₁, a₂) ∉ ({s(x, y)} : Set (Sym2 I)) := fun heq ↦ hne <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact ((deleteEdges_adj.mpr ⟨hadjT, hne'⟩) :
            (T.deleteEdges {s(x, y)}).Adj a₁ a₂).reachable.trans ih
        · obtain ⟨rfl, _⟩ := hadj; exact ih
        · obtain ⟨rfl, _⟩ := hadj; exact ih
        · obtain ⟨hveq, _⟩ := hadj; dsimp only at hveq
          dsimp only [pendantProj, Sum.elim] at ih ⊢; rwa [hveq]
    exact hproj q
  · obtain ⟨rfl, hj0⟩ := hab
    exact isBridge_attachPendantPaths_inl_inr c L w j hj0
  · obtain ⟨rfl, hi0⟩ := hab; rw [Sym2.eq_swap]
    exact isBridge_attachPendantPaths_inl_inr c L v i hi0
  · obtain ⟨rfl, hij | hij⟩ := hab
    · exact isBridge_attachPendantPaths_inr_inr_succ c L v i j hij
    · rw [Sym2.eq_swap]; exact isBridge_attachPendantPaths_inr_inr_succ c L v j i hij

private lemma isLeaf_attachPendantPaths_last {I : Type v} {V : Type u} (T : SimpleGraph I)
    (c : V → I) (L : V → ℕ) (v : V) (hv : 1 ≤ L v) :
    (attachPendantPaths T c L).IsLeaf (.inr ⟨v, ⟨L v - 1, by omega⟩⟩) := by
  by_cases hL1 : L v = 1
  · refine ⟨.inl (c v), by simp [hL1], fun z hz ↦ ?_⟩
    rcases z with x | ⟨w, j⟩
    · simp only [attachPendantPaths_adj_inr_inl] at hz; rw [hz.1]
    · simp only [attachPendantPaths_adj_inr_inr] at hz
      obtain ⟨rfl, hz⟩ := hz; have hj := j.2; omega
  · have h2 : 2 ≤ L v := by omega
    refine ⟨.inr ⟨v, ⟨L v - 2, by omega⟩⟩, by simp; omega, fun z hz ↦ ?_⟩
    rcases z with x | ⟨w, j⟩
    · simp only [attachPendantPaths_adj_inr_inl] at hz; omega
    · simp only [attachPendantPaths_adj_inr_inr] at hz
      obtain ⟨rfl, hz⟩ := hz
      change (L v - 1) + 1 = j.1 ∨ j.1 + 1 = L v - 1 at hz
      have hj : j.1 < L v := j.2
      have hval : L v - 2 = j.1 := by omega
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; exact hval.symm))))

private lemma attachPendantPaths_dist_inr_inr {I : Type v} {V : Type u} {T : SimpleGraph I}
    (hT : T.IsTree) (c : V → I) (L : V → ℕ) {u v : V} (huv : u ≠ v)
    (i : Fin (L u)) (j : Fin (L v)) :
    (attachPendantPaths T c L).dist (.inr ⟨u, i⟩) (.inr ⟨v, j⟩) =
      (i.1 + 1) + T.dist (c u) (c v) + (j.1 + 1) := by
  let T' := attachPendantPaths T c L
  have hT' := attachPendantPaths_isTree hT c L
  let p₁ : T'.Walk (.inr ⟨u, i⟩) (.inl (c u)) := (pendantPathWalk T c L u i.1 i.2).reverse
  let p₂ : T'.Walk (.inl (c u)) (.inl (c v)) :=
    (hT.uniquePath (c u) (c v)).map ⟨Sum.inl, fun h ↦ h⟩
  let p₃ : T'.Walk (.inl (c v)) (.inr ⟨v, j⟩) := pendantPathWalk T c L v j.1 j.2
  let q := p₁.append (p₂.append p₃)
  have hp₁_nodup : p₁.support.Nodup := by
    rw [Walk.support_reverse]
    exact List.nodup_reverse.mpr (pendantPathWalk_support_nodup T c L u i.1 i.2)
  have hp₂_nodup : p₂.support.Nodup :=
    ((hT.uniquePath_isPath (c u) (c v)).map Sum.inl_injective).support_nodup
  have hp₃_nodup : p₃.support.Nodup := pendantPathWalk_support_nodup T c L v j.1 j.2
  have hp₂₃_nodup : (p₂.append p₃).support.Nodup := by
    rw [Walk.support_append]
    refine hp₂_nodup.append hp₃_nodup.tail fun z hz₂ hz₃ ↦ ?_
    have hz₂' : ∃ x, z = .inl x := by
      simp only [p₂, Walk.support_map, List.mem_map] at hz₂
      obtain ⟨x, _, rfl⟩ := hz₂; exact ⟨x, rfl⟩
    rcases mem_support_pendantPathWalk T c L v j.1 j.2 z (List.mem_of_mem_tail hz₃) with
        rfl | ⟨_, rfl, _⟩
    · have hhd : p₃.support = .inl (c v) :: p₃.support.tail := by cases p₃; rfl
      rw [hhd, List.nodup_cons] at hp₃_nodup; exact hp₃_nodup.1 hz₃
    · rcases hz₂' with ⟨_, hcontra⟩; cases hcontra
  have hq_nodup : q.support.Nodup := by
    dsimp only [q]; rw [Walk.support_append]
    refine hp₁_nodup.append hp₂₃_nodup.tail fun z hz₁ hz₂₃ ↦ ?_
    have hz₁' : z ∈ (pendantPathWalk T c L u i.1 i.2).support := by
      simpa [p₁, Walk.support_reverse] using hz₁
    have hnot₁ : (.inl (c u) : I ⊕ (Σ w : V, Fin (L w))) ∉ (p₂.append p₃).support.tail := by
      have hhd : (p₂.append p₃).support = .inl (c u) :: (p₂.append p₃).support.tail := by
        cases p₂.append p₃; rfl
      rw [hhd, List.nodup_cons] at hp₂₃_nodup; exact hp₂₃_nodup.1
    rcases mem_support_pendantPathWalk T c L u i.1 i.2 z hz₁' with rfl | ⟨_, rfl, _⟩
    · exact hnot₁ hz₂₃
    · have hz₂₃' := List.mem_of_mem_tail hz₂₃
      rw [Walk.support_append, List.mem_append] at hz₂₃'
      rcases hz₂₃' with h2 | h3
      · simp only [p₂, Walk.support_map, List.mem_map] at h2
        rcases h2 with ⟨_, _, hc⟩; cases hc
      · rcases mem_support_pendantPathWalk T c L v j.1 j.2 _ (List.mem_of_mem_tail h3) with
            hcv | ⟨_, hc, _⟩
        · cases hcv
        · exact huv (congrArg Sigma.fst (Sum.inr.inj hc))
  have hq_isPath : q.IsPath := (Walk.isPath_def q).mpr hq_nodup
  rw [← hT'.uniquePath_length_eq_dist, ← hT'.uniquePath_eq_of_isPath hq_isPath]
  simp only [q, p₁, p₂, p₃, Walk.length_append, Walk.length_reverse, Walk.length_map,
    pendantPathWalk_length, hT.uniquePath_length_eq_dist]
  omega

private lemma leafSet_attachPendantPaths_unit {I : Type v} {V : Type u} {T : SimpleGraph I}
    (c : V → I) (hc_leaf : ∀ v, T.IsLeaf (c v)) (hc_surj : ∀ x, T.IsLeaf x → ∃ v, c v = x)
    (x : I ⊕ (Σ _ : V, Fin 1)) :
    (attachPendantPaths T c (fun _ ↦ 1)).IsLeaf x ↔ ∃ v : V, x = .inr ⟨v, 0⟩ := by
  let T' := attachPendantPaths T c (fun _ ↦ 1)
  rcases x with a | ⟨v, i⟩
  · simp only [reduceCtorEq, exists_false, iff_false]
    intro hleaf
    by_cases ha : T.IsLeaf a
    · obtain ⟨v, hv⟩ := hc_surj a ha
      obtain ⟨y, hay, _⟩ := ha
      have hcontra := hleaf.eq_of_adj (show T'.Adj (.inl a) (.inl y) from hay)
        (show T'.Adj (.inl a) (.inr ⟨v, 0⟩) by simp [T', hv])
      cases hcontra
    · apply ha
      obtain ⟨w, haw, huniq⟩ := hleaf
      rcases w with y | ⟨v, _⟩
      · exact ⟨y, haw, fun y' hy' ↦ Sum.inl.inj (huniq (.inl y') hy')⟩
      · simp only [attachPendantPaths_adj_inl_inr] at haw
        obtain ⟨rfl, _⟩ := haw; exact False.elim (ha (hc_leaf v))
  · obtain rfl : i = 0 := Fin.ext (by omega)
    exact iff_of_true (isLeaf_attachPendantPaths_last T c (fun _ ↦ 1) v le_rfl) ⟨v, rfl⟩

end PendantPaths

/-! ### 3. `k`-Leaf Roots and `k`-Leaf Powers -/

section LeafPowerDefs

variable {V : Type u} {I : Type v}

/-- `T` together with a bijection `τ : V ≃ T.leafSet` is a **`k`-leaf root** of `G` if
`1 ≤ k`, `T` is a tree, and distinct vertices `u ≠ v` are adjacent in `G` iff their corresponding
leaves have distance at most `k` in `T`. -/
def IsKLeafRoot (G : SimpleGraph V) (k : ℕ) (T : SimpleGraph I) (τ : V ≃ T.leafSet) : Prop :=
  1 ≤ k ∧ T.IsTree ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ T.dist (τ u).1 (τ v).1 ≤ k)

/-- Definitional characterization of `SimpleGraph.IsKLeafRoot`. -/
theorem isKLeafRoot_def (G : SimpleGraph V) (k : ℕ) (T : SimpleGraph I) (τ : V ≃ T.leafSet) :
    G.IsKLeafRoot k T τ =
      (1 ≤ k ∧ T.IsTree ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ T.dist (τ u).1 (τ v).1 ≤ k)) := by
  unfold IsKLeafRoot; rfl

/-- Characterization of `SimpleGraph.IsKLeafRoot` as a `simp` / `grind` normal form. -/
@[simp, grind =]
theorem isKLeafRoot_iff {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet} :
    G.IsKLeafRoot k T τ ↔
      1 ≤ k ∧ T.IsTree ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ T.dist (τ u).1 (τ v).1 ≤ k) := by
  rw [isKLeafRoot_def]

theorem IsKLeafRoot.one_le {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet}
    (h : G.IsKLeafRoot k T τ) : 1 ≤ k := (isKLeafRoot_iff.mp h).1

theorem IsKLeafRoot.isTree {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet}
    (h : G.IsKLeafRoot k T τ) : T.IsTree := (isKLeafRoot_iff.mp h).2.1

theorem IsKLeafRoot.adj_iff {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet}
    (h : G.IsKLeafRoot k T τ) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ T.dist (τ u).1 (τ v).1 ≤ k := (isKLeafRoot_iff.mp h).2.2 huv

theorem IsKLeafRoot.dist_le_of_adj {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) {u v : V} (hadj : G.Adj u v) :
    T.dist (τ u).1 (τ v).1 ≤ k := (h.adj_iff (G.ne_of_adj hadj)).mp hadj

theorem IsKLeafRoot.lt_dist_of_not_adj {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) : k < T.dist (τ u).1 (τ v).1 :=
  Nat.lt_of_not_le fun hle ↦ hnadj ((h.adj_iff hne).mpr hle)

/-- Transporting a `k`-leaf root along a tree isomorphism `T ≃g T'`. -/
theorem IsKLeafRoot.map_treeIso {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {I' : Type w} {T' : SimpleGraph I'} {τ : V ≃ T.leafSet}
    (h : G.IsKLeafRoot k T τ) (e : T ≃g T') :
    G.IsKLeafRoot k T' (τ.trans e.leafSetEquiv) := by
  refine isKLeafRoot_iff.mpr ⟨h.one_le, e.isTree_iff.mp h.isTree, fun u v huv ↦ ?_⟩
  rw [h.adj_iff huv]; simp [e.dist_eq]

/-- Pulling back a `k`-leaf root along a tree isomorphism `T' ≃g T`. -/
theorem IsKLeafRoot.comap_treeIso {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {I' : Type w} {T' : SimpleGraph I'} {τ : V ≃ T.leafSet}
    (h : G.IsKLeafRoot k T τ) (e : T' ≃g T) :
    G.IsKLeafRoot k T' (τ.trans e.leafSetEquiv.symm) :=
  h.map_treeIso e.symm

/-- Pushing forward a `k`-leaf root along a graph isomorphism `G ≃g H`. -/
theorem IsKLeafRoot.map_iso {G : SimpleGraph V} {W : Type w} {H : SimpleGraph W}
    {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) (e : G ≃g H) :
    H.IsKLeafRoot k T (e.symm.toEquiv.trans τ) := by
  refine isKLeafRoot_iff.mpr ⟨h.one_le, h.isTree, fun u v huv ↦ ?_⟩
  rw [← e.symm.map_adj_iff]
  exact h.adj_iff (e.symm.injective.ne huv)

/-- Graph isomorphisms preserve `IsKLeafRoot` after re-indexing the leaf bijection. -/
theorem Iso.isKLeafRoot_iff {G : SimpleGraph V} {W : Type w} {H : SimpleGraph W}
    {k : ℕ} {T : SimpleGraph I} {τ : V ≃ T.leafSet} (e : G ≃g H) :
    G.IsKLeafRoot k T τ ↔ H.IsKLeafRoot k T (e.symm.toEquiv.trans τ) := by
  refine ⟨fun h ↦ h.map_iso e, fun h ↦ ?_⟩
  convert h.map_iso e.symm using 1; ext v; simp

/-- Restricting a `k`-leaf root `(T, τ)` of `G` to any nontrivial subset `S : Set V` via the
subtree hull of `τ '' S` produces a `k`-leaf root of `G.induce S`. -/
theorem IsKLeafRoot.induce {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) {S : Set V} (hS : S.Nontrivial) :
    let A : Set I := Set.range (fun v : S ↦ (τ v.1).1)
    ∃ τ' : S ≃ (T.subtreeHull A).coe.leafSet,
      (G.induce S).IsKLeafRoot k (T.subtreeHull A).coe τ' ∧
        ∀ v : S, ((τ' v : (T.subtreeHull A).coe.leafSet) : (T.subtreeHull A).verts).1 =
          (τ v.1).1 := by
  intro A
  have hA : A.Nontrivial := by
    obtain ⟨u, hu, v, hv, huv⟩ := hS
    exact ⟨(τ u).1, ⟨⟨u, hu⟩, rfl⟩, (τ v).1, ⟨⟨v, hv⟩, rfl⟩,
      fun heq ↦ huv (τ.injective (Subtype.ext heq))⟩
  have hA_leaf : A ⊆ T.leafSet := by rintro _ ⟨v, rfl⟩; exact (τ v.1).2
  let H := T.subtreeHull A
  have hH : H.IsSubtree := h.isTree.isSubtree_subtreeHull hA.nonempty
  have hleaf_eq : H.coe.leafSet = {x : H.verts | x.1 ∈ A} :=
    h.isTree.leafSet_coe_subtreeHull_eq hA hA_leaf
  let toF : S → H.coe.leafSet := fun v ↦
    ⟨⟨(τ v.1).1, T.subset_verts_subtreeHull A ⟨v, rfl⟩⟩, by rw [hleaf_eq]; exact ⟨v, rfl⟩⟩
  have htoF_inj : Function.Injective toF := fun u v heq ↦
    Subtype.ext (τ.injective (Subtype.ext (congrArg (fun p : H.coe.leafSet ↦ p.1.1) heq)))
  have htoF_surj : Function.Surjective toF := fun x ↦ by
    obtain ⟨v, hv⟩ := (Set.ext_iff.mp hleaf_eq x.1).mp x.2
    exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
  let τ' : S ≃ H.coe.leafSet := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  refine ⟨τ', isKLeafRoot_iff.mpr ⟨h.one_le, hH.isTree, fun u v huv ↦ ?_⟩, fun _ ↦ rfl⟩
  change G.Adj u.1 v.1 ↔ H.coe.dist (τ' u).1 (τ' v).1 ≤ k
  rw [h.isTree.dist_coe hH (τ' u).1 (τ' v).1]
  exact h.adj_iff (Subtype.coe_ne_coe.mpr huv)

/-- `G : SimpleGraph V` is a **`k`-leaf power** if it admits a `k`-leaf root `(T, τ)` on some
vertex type `I : Type u` in the same universe as `V : Type u`. -/
def IsKLeafPower {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (τ : V ≃ T.leafSet), G.IsKLeafRoot k T τ

/-- Definitional characterization of `SimpleGraph.IsKLeafPower`. -/
theorem isKLeafPower_def {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    G.IsKLeafPower k =
      ∃ (I : Type u) (T : SimpleGraph I) (τ : V ≃ T.leafSet), G.IsKLeafRoot k T τ := by
  unfold IsKLeafPower; rfl

/-- Characterization of `SimpleGraph.IsKLeafPower` as a `simp` / `grind` normal form. -/
@[simp, grind =]
theorem isKLeafPower_iff {V : Type u} {G : SimpleGraph V} {k : ℕ} :
    G.IsKLeafPower k ↔
      ∃ (I : Type u) (T : SimpleGraph I) (τ : V ≃ T.leafSet), G.IsKLeafRoot k T τ := by
  rw [isKLeafPower_def]

theorem IsKLeafPower.one_le {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKLeafPower k) : 1 ≤ k := by
  obtain ⟨_, _, _, hr⟩ := SimpleGraph.isKLeafPower_iff.mp h; exact hr.one_le

theorem IsKLeafRoot.isKLeafPower {V I : Type u} {G : SimpleGraph V} {k : ℕ}
    {T : SimpleGraph I} {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) :
    G.IsKLeafPower k := SimpleGraph.isKLeafPower_iff.mpr ⟨I, T, τ, h⟩

/-- Every empty or singleton graph is a `k`-leaf power for every `1 ≤ k`, realized on
`⊥ : SimpleGraph PUnit.{u + 1}` (when empty) or `hasse ℕ` lifted to `Type u` (when singleton). -/
theorem isKLeafPower_of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : G.IsKLeafPower k := by
  by_cases hne : Nonempty V
  · have htree_nat : (hasse ℕ).IsTree :=
      ⟨⟨preconnected_hasse_of_succOrder ℕ⟩, isAcyclic_hasse_of_linearOrder ℕ⟩
    have hleaf_nat : (hasse ℕ).leafSet = {0} := by
      ext n; simp only [mem_leafSet_iff, Set.mem_singleton_iff]
      cases n with
      | zero =>
        refine iff_of_true ⟨1, by simp [hasse_adj, Order.covBy_iff_add_one_eq], fun m hm ↦ ?_⟩ rfl
        simp only [hasse_adj, Order.covBy_iff_add_one_eq] at hm; omega
      | succ m =>
        refine iff_of_false (fun h ↦ ?_) (Nat.succ_ne_zero m)
        have h1 : (hasse ℕ).Adj (m + 1) m := by simp [hasse_adj, Order.covBy_iff_add_one_eq]
        have h2 : (hasse ℕ).Adj (m + 1) (m + 2) := by simp [hasse_adj, Order.covBy_iff_add_one_eq]
        have := h.eq_of_adj h1 h2; omega
    let T₀ : SimpleGraph (ULift.{u} ℕ) := graphOfEquiv Equiv.ulift (hasse ℕ)
    let e₀ : T₀ ≃g hasse ℕ := graphOfEquivIso Equiv.ulift (hasse ℕ)
    have htree₀ : T₀.IsTree := e₀.isTree_iff.mpr htree_nat
    have hleaf₀ : T₀.leafSet = {ULift.up 0} := by
      ext x
      rw [mem_leafSet_iff, e₀.isLeaf_iff, ← mem_leafSet_iff, hleaf_nat, Set.mem_singleton_iff,
        Set.mem_singleton_iff, show e₀ x = x.down from rfl, ULift.ext_iff]
    obtain ⟨v₀⟩ := hne
    let τ : V ≃ T₀.leafSet :=
      { toFun := fun _ ↦ ⟨ULift.up 0, by rw [hleaf₀]; rfl⟩
        invFun := fun _ ↦ v₀
        left_inv := fun v ↦ Subsingleton.elim v₀ v
        right_inv := fun y ↦ Subtype.ext ((Set.ext_iff.mp hleaf₀ y.1).mp y.2).symm }
    refine SimpleGraph.isKLeafPower_iff.mpr
      ⟨ULift.{u} ℕ, T₀, τ, isKLeafRoot_iff.mpr ⟨hk, htree₀, fun u v huv ↦ ?_⟩⟩
    exact False.elim (huv (Subsingleton.elim u v))
  · have : IsEmpty V := not_nonempty_iff.mp hne
    let T₀ : SimpleGraph PUnit.{u + 1} := ⊥
    have htree₀ : T₀.IsTree := by
      refine ⟨⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩, fun _ c hc ↦ ?_⟩
      cases c with
      | nil => exact hc.not_nil Walk.Nil.nil
      | cons hadj _ => exact hadj
    have hleaf₀ : T₀.leafSet = ∅ := by
      ext x; simp only [mem_leafSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hy, _⟩; exact hy
    have : IsEmpty T₀.leafSet := Set.isEmpty_coe_sort.mpr hleaf₀
    refine SimpleGraph.isKLeafPower_iff.mpr ⟨PUnit.{u + 1}, T₀, Equiv.equivOfIsEmpty V T₀.leafSet,
      isKLeafRoot_iff.mpr ⟨hk, htree₀, fun u ↦ IsEmpty.elim' inferInstance u⟩⟩

/-- A `k`-leaf root of a finite graph `G` with tree vertex type in any universe `Type v`
witnesses `G.IsKLeafPower k` (with tree vertex type in `Type u`). -/
theorem IsKLeafRoot.isKLeafPower_of_finite {G : SimpleGraph V} [Finite V] {k : ℕ}
    {T : SimpleGraph I} {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) :
    G.IsKLeafPower k := by
  by_cases hnt : Nontrivial V
  · let A : Set I := Set.range (fun v : V ↦ (τ v).1)
    have hA : A.Nontrivial := by
      obtain ⟨u, v, huv⟩ := hnt
      exact ⟨(τ u).1, ⟨u, rfl⟩, (τ v).1, ⟨v, rfl⟩, fun heq ↦ huv (τ.injective (Subtype.ext heq))⟩
    have hA_leaf : A ⊆ T.leafSet := by rintro _ ⟨v, rfl⟩; exact (τ v).2
    let H := T.subtreeHull A
    have hH : H.IsSubtree := h.isTree.isSubtree_subtreeHull hA.nonempty
    have hfin_H : H.verts.Finite :=
      (h.isTree.finite_verts_subtreeHull_iff A).mpr (Set.finite_range _)
    have : Finite H.verts := hfin_H.to_subtype
    let I' := ULift.{u} (Fin (Nat.card H.verts))
    let e_verts : I' ≃ H.verts := Equiv.ulift.trans (Finite.equivFinOfCardEq rfl).symm
    let T' : SimpleGraph I' := graphOfEquiv e_verts H.coe
    let e_iso : T' ≃g H.coe := graphOfEquivIso e_verts H.coe
    have hleaf_eq : H.coe.leafSet = {x : H.verts | x.1 ∈ A} :=
      h.isTree.leafSet_coe_subtreeHull_eq hA hA_leaf
    let toF : V → H.coe.leafSet := fun v ↦
      ⟨⟨(τ v).1, T.subset_verts_subtreeHull A ⟨v, rfl⟩⟩, by rw [hleaf_eq]; exact ⟨v, rfl⟩⟩
    have htoF_inj : Function.Injective toF := fun u v heq ↦
      τ.injective (Subtype.ext (congrArg (fun p : H.coe.leafSet ↦ p.1.1) heq))
    have htoF_surj : Function.Surjective toF := fun x ↦ by
      obtain ⟨v, hv⟩ := (Set.ext_iff.mp hleaf_eq x.1).mp x.2
      exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
    let τH : V ≃ H.coe.leafSet := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
    have hH_root : G.IsKLeafRoot k H.coe τH := by
      refine isKLeafRoot_iff.mpr ⟨h.one_le, hH.isTree, fun u v huv ↦ ?_⟩
      rw [h.isTree.dist_coe hH (τH u).1 (τH v).1]
      exact h.adj_iff huv
    exact (hH_root.comap_treeIso e_iso).isKLeafPower
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isKLeafPower_of_subsingleton G h.one_le

/-- Every induced subgraph of a `k`-leaf power is a `k`-leaf power. -/
theorem IsKLeafPower.induce {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k) (S : Set V) :
    (G.induce S).IsKLeafPower k := by
  by_cases hS : S.Nontrivial
  · obtain ⟨_, _, _, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp h
    obtain ⟨_, hroot', _⟩ := hroot.induce hS
    exact hroot'.isKLeafPower
  · rw [Set.not_nontrivial_iff] at hS
    have : Subsingleton S := ⟨fun a b ↦ Subtype.ext (hS a.2 b.2)⟩
    exact isKLeafPower_of_subsingleton (G.induce S) h.one_le

/-- Induced embeddings pull back `k`-leaf powers. -/
theorem Embedding.isKLeafPower {W : Type u} {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (f : H ↪g G) (h : G.IsKLeafPower k) : H.IsKLeafPower k := by
  have hind := h.induce (Set.range f)
  let e : H ≃g G.induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := f.map_adj_iff }
  obtain ⟨_, _, _, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp hind
  exact (hroot.map_iso e.symm).isKLeafPower

/-- Graph isomorphisms preserve `IsKLeafPower`. -/
theorem Iso.isKLeafPower_iff {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) : G.IsKLeafPower k ↔ H.IsKLeafPower k :=
  ⟨fun h ↦ let ⟨_, _, _, hr⟩ := SimpleGraph.isKLeafPower_iff.mp h; (hr.map_iso e).isKLeafPower,
    fun h ↦
      let ⟨_, _, _, hr⟩ := SimpleGraph.isKLeafPower_iff.mp h; (hr.map_iso e.symm).isKLeafPower⟩

/-- Attaching a pendant edge at every leaf turns a `k`-leaf power into a `(k + 2)`-leaf power. -/
theorem IsKLeafPower.add_two {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k) :
    G.IsKLeafPower (k + 2) := by
  obtain ⟨I, T, τ, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp h
  let c : V → I := fun v ↦ (τ v).1
  let T' := attachPendantPaths T c (fun _ ↦ 1)
  have hT' : T'.IsTree := attachPendantPaths_isTree hroot.isTree c (fun _ ↦ 1)
  have hleaf_iff : ∀ z, T'.IsLeaf z ↔ ∃ v : V, z = .inr ⟨v, 0⟩ :=
    leafSet_attachPendantPaths_unit c (fun v ↦ (τ v).2)
      (fun x hx ↦ ⟨τ.symm ⟨x, hx⟩, congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩)⟩)
  let toF : V → T'.leafSet := fun v ↦ ⟨.inr ⟨v, 0⟩, (hleaf_iff _).mpr ⟨v, rfl⟩⟩
  have htoF_inj : Function.Injective toF := fun u v heq ↦
    congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val heq))
  have htoF_surj : Function.Surjective toF := fun z ↦ by
    obtain ⟨v, hv⟩ := (hleaf_iff z.1).mp z.2; exact ⟨v, Subtype.ext hv.symm⟩
  let τ' : V ≃ T'.leafSet := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  refine SimpleGraph.isKLeafPower_iff.mpr ⟨I ⊕ (Σ _ : V, Fin 1), T', τ',
    isKLeafRoot_iff.mpr ⟨by omega, hT', fun u v huv ↦ ?_⟩⟩
  change G.Adj u v ↔ T'.dist (.inr ⟨u, 0⟩) (.inr ⟨v, 0⟩) ≤ k + 2
  rw [attachPendantPaths_dist_inr_inr hroot.isTree c (fun _ ↦ 1) huv, hroot.adj_iff huv]
  dsimp [c]; omega

/-- Iterating `IsKLeafPower.add_two` yields `(k + 2 * d)`-leaf power realizations. -/
theorem IsKLeafPower.add_two_mul {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k)
    (d : ℕ) : G.IsKLeafPower (k + 2 * d) := by
  induction d with
  | zero => simpa using h
  | succ d ih => rw [Nat.mul_succ, ← add_assoc]; exact ih.add_two

/-- Subdividing every edge once doubles the distance threshold: `G.IsKLeafPower k` implies
`G.IsKLeafPower (2 * k)`. -/
theorem IsKLeafPower.two_mul {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k) :
    G.IsKLeafPower (2 * k) := by
  obtain ⟨I, T, τ, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp h
  let T' := T.oneSubdivision
  have hT' : T'.IsTree := hroot.isTree.oneSubdivision
  let toF : V → T'.leafSet := fun v ↦
    ⟨.inl (τ v).1, (isLeaf_oneSubdivision_iff T _).mpr ⟨(τ v).1, rfl, (τ v).2⟩⟩
  have htoF_inj : Function.Injective toF := fun u v heq ↦
    τ.injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val heq)))
  have htoF_surj : Function.Surjective toF := fun z ↦ by
    obtain ⟨x, hx, hxleaf⟩ := (isLeaf_oneSubdivision_iff T z.1).mp z.2
    refine ⟨τ.symm ⟨x, hxleaf⟩, Subtype.ext ?_⟩
    rw [hx]; exact congrArg (fun p : T.leafSet ↦ Sum.inl p.1) (τ.apply_symm_apply ⟨x, hxleaf⟩)
  let τ' : V ≃ T'.leafSet := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  refine SimpleGraph.isKLeafPower_iff.mpr ⟨OneSubdivVertex T, T', τ',
    isKLeafRoot_iff.mpr ⟨by have := hroot.one_le; omega, hT', fun u v huv ↦ ?_⟩⟩
  change G.Adj u v ↔ T'.dist (.inl (τ u).1) (.inl (τ v).1) ≤ 2 * k
  rw [hroot.isTree.dist_oneSubdivision_inl, hroot.adj_iff huv]; omega

/-- Every `k`-leaf power is an `m`-leaf power for every even `m ≥ 2 * k`. -/
theorem IsKLeafPower.even_ge {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k)
    {m : ℕ} (hle : 2 * k ≤ m) (hm : Even m) : G.IsKLeafPower m := by
  rcases hm with ⟨j, rfl⟩
  have hk : k ≤ j := by omega
  have heq : 2 * k + 2 * (j - k) = j + j := by omega
  rw [← heq]; exact h.two_mul.add_two_mul (j - k)

/-- `G : SimpleGraph V` is a **leaf power** if it is a `k`-leaf power for some `k : ℕ`. -/
def IsLeafPower {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, G.IsKLeafPower k

/-- Definitional characterization of `SimpleGraph.IsLeafPower`. -/
theorem isLeafPower_def {V : Type u} (G : SimpleGraph V) :
    G.IsLeafPower = ∃ k : ℕ, G.IsKLeafPower k := by
  unfold IsLeafPower; rfl

/-- Characterization of `SimpleGraph.IsLeafPower` as a `simp` / `grind` normal form. -/
@[simp, grind =]
theorem isLeafPower_iff {V : Type u} {G : SimpleGraph V} :
    G.IsLeafPower ↔ ∃ k : ℕ, G.IsKLeafPower k := by
  rw [isLeafPower_def]

theorem IsKLeafPower.isLeafPower {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k) :
    G.IsLeafPower := SimpleGraph.isLeafPower_iff.mpr ⟨k, h⟩

/-- Every empty or singleton graph is a leaf power. -/
theorem isLeafPower_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.IsLeafPower :=
  (isKLeafPower_of_subsingleton G le_rfl).isLeafPower

/-- Every induced subgraph of a leaf power is a leaf power. -/
theorem IsLeafPower.induce {G : SimpleGraph V} (h : G.IsLeafPower) (S : Set V) :
    (G.induce S).IsLeafPower :=
  let ⟨_, hk⟩ := SimpleGraph.isLeafPower_iff.mp h; (hk.induce S).isLeafPower

/-- Induced embeddings pull back leaf powers. -/
theorem Embedding.isLeafPower {W : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (h : G.IsLeafPower) : H.IsLeafPower :=
  let ⟨_, hk⟩ := SimpleGraph.isLeafPower_iff.mp h; (f.isKLeafPower hk).isLeafPower

/-- Graph isomorphisms preserve `IsLeafPower`. -/
theorem Iso.isLeafPower_iff {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsLeafPower ↔ H.IsLeafPower :=
  ⟨fun h ↦
      let ⟨_, hk⟩ := SimpleGraph.isLeafPower_iff.mp h; ((e.isKLeafPower_iff).mp hk).isLeafPower,
    fun h ↦
      let ⟨_, hk⟩ := SimpleGraph.isLeafPower_iff.mp h; ((e.isKLeafPower_iff).mpr hk).isLeafPower⟩

end LeafPowerDefs

/-! ### 4. Leaf Rank and Leaf Span -/

section LeafRankAndSpan

variable {V : Type u}

/-- The **leaf rank** of `G`, defined in `ℕ∞` as the infimum of all `k : ℕ` for which `G` is a
`k`-leaf power (`⊤` if `G` is not a leaf power). -/
noncomputable def leafRank {V : Type u} (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ G.IsKLeafPower m}

/-- Definitional unfolding of `SimpleGraph.leafRank`. -/
theorem leafRank_def (G : SimpleGraph V) :
    G.leafRank = sInf {k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ G.IsKLeafPower m} := by
  unfold leafRank; rfl

/-- The leaf rank of any graph is at least `1`. -/
theorem one_le_leafRank (G : SimpleGraph V) : 1 ≤ G.leafRank := by
  rw [leafRank_def]; refine le_sInf ?_; rintro k ⟨m, rfl, hm⟩; exact_mod_cast hm.one_le

/-- If `G` is a `k`-leaf power, then `G.leafRank ≤ k`. -/
theorem IsKLeafPower.leafRank_le {G : SimpleGraph V} {k : ℕ} (h : G.IsKLeafPower k) :
    G.leafRank ≤ k := by
  rw [leafRank_def]; exact sInf_le ⟨k, rfl, h⟩

/-- If `G` is not an `m`-leaf power for any `m < k`, then `(k : ℕ∞) ≤ G.leafRank`. -/
theorem le_leafRank_of_forall_not_isKLeafPower {G : SimpleGraph V} {k : ℕ}
    (h : ∀ m < k, ¬ G.IsKLeafPower m) : (k : ℕ∞) ≤ G.leafRank := by
  rw [leafRank_def]; refine le_sInf ?_; rintro x ⟨m, rfl, hm⟩
  exact_mod_cast Nat.le_of_not_lt fun hlt ↦ h m hlt hm

/-- Every leaf power attains its leaf rank as a finite `k`-leaf power. -/
theorem exists_isKLeafPower_leafRank {G : SimpleGraph V} (h : G.IsLeafPower) :
    ∃ m : ℕ, (m : ℕ∞) = G.leafRank ∧ G.IsKLeafPower m := by
  classical
  let m₀ : ℕ := sInf {m : ℕ | G.IsKLeafPower m}
  have hne : ({m : ℕ | G.IsKLeafPower m} : Set ℕ).Nonempty := SimpleGraph.isLeafPower_iff.mp h
  have hm₀ : G.IsKLeafPower m₀ := Nat.sInf_mem hne
  refine ⟨m₀, le_antisymm ?_ hm₀.leafRank_le, hm₀⟩
  rw [leafRank_def]; refine le_sInf ?_; rintro x ⟨m, rfl, hm⟩
  exact_mod_cast Nat.sInf_le hm

/-- A graph has leaf rank `⊤` iff it is not a leaf power. -/
theorem leafRank_eq_top_iff {G : SimpleGraph V} : G.leafRank = ⊤ ↔ ¬ G.IsLeafPower := by
  constructor
  · intro htop hlp
    obtain ⟨m, hm, _⟩ := exists_isKLeafPower_leafRank hlp
    rw [htop] at hm; exact ENat.natCast_ne_top m hm
  · intro hnot
    have hempty : {k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ G.IsKLeafPower m} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m _ hm; exact hnot hm.isLeafPower
    rw [leafRank_def, hempty, sInf_empty]

/-- A graph has finite leaf rank (`< ⊤`) iff it is a leaf power. -/
theorem leafRank_lt_top_iff {G : SimpleGraph V} : G.leafRank < ⊤ ↔ G.IsLeafPower := by
  rw [lt_top_iff_ne_top, ne_eq, leafRank_eq_top_iff, not_not]

/-- Graph isomorphisms preserve `leafRank`. -/
theorem Iso.leafRank_eq {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.leafRank = H.leafRank := by
  simp only [leafRank_def, e.isKLeafPower_iff]

/-- Passing to an induced subgraph does not increase leaf rank. -/
theorem leafRank_induce_le (G : SimpleGraph V) (S : Set V) :
    (G.induce S).leafRank ≤ G.leafRank := by
  rw [leafRank_def, leafRank_def]; refine le_sInf ?_; rintro x ⟨m, rfl, hm⟩
  exact sInf_le ⟨m, rfl, hm.induce S⟩

/-- Induced embeddings do not increase leaf rank. -/
theorem Embedding.leafRank_le {W : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : H.leafRank ≤ G.leafRank := by
  rw [leafRank_def, leafRank_def]; refine le_sInf ?_; rintro x ⟨m, rfl, hm⟩
  exact sInf_le ⟨m, rfl, f.isKLeafPower hm⟩

/-- The **leaf span** of a graph property `ℱ` on `Fin n` is the least `m : ℕ` (in `ℕ∞`) such
that every `n`-vertex graph satisfying `ℱ` is an `m`-leaf power. -/
noncomputable def leafSpan (ℱ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ ∀ G : SimpleGraph (Fin n), ℱ G → G.IsKLeafPower m}

/-- Definitional unfolding of `SimpleGraph.leafSpan`. -/
theorem leafSpan_def (ℱ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    leafSpan ℱ n = sInf
      {k : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = k ∧ ∀ G : SimpleGraph (Fin n), ℱ G → G.IsKLeafPower m} := by
  unfold leafSpan; rfl

/-- Leaf span is monotone under implication of graph classes. -/
theorem leafSpan_mono {ℱ₁ ℱ₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), ℱ₁ G → ℱ₂ G) (n : ℕ) :
    leafSpan ℱ₁ n ≤ leafSpan ℱ₂ n := by
  rw [leafSpan_def, leafSpan_def]; refine sInf_le_sInf ?_
  rintro k ⟨m, rfl, hm⟩; exact ⟨m, rfl, fun G hG ↦ hm G (h G hG)⟩

/-- Every `n`-vertex graph in `ℱ` has leaf rank at most `leafSpan ℱ n`. -/
theorem leafRank_le_leafSpan {ℱ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : ℱ G) : G.leafRank ≤ leafSpan ℱ n := by
  rw [leafRank_def, leafSpan_def]; refine le_sInf ?_; rintro k ⟨m, rfl, hm⟩
  exact sInf_le ⟨m, rfl, hm G hG⟩

/-- If every `n`-vertex graph in `ℱ` is a leaf power, then `leafSpan ℱ n < ⊤`. -/
theorem leafSpan_lt_top_of_forall_isLeafPower {ℱ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    {n : ℕ} (h : ∀ G : SimpleGraph (Fin n), ℱ G → G.IsLeafPower) : leafSpan ℱ n < ⊤ := by
  classical
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ heq ↦ SimpleGraph.ext heq
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (fun G ↦ ℱ G)
  let rank : SimpleGraph (Fin n) → ℕ := fun G ↦
    if hG : ℱ G then Classical.choose (SimpleGraph.isLeafPower_iff.mp (h G hG)) else 0
  let M : ℕ := S.sup rank
  let m : ℕ := 2 * (M + 1)
  have hm : ∀ G : SimpleGraph (Fin n), ℱ G → G.IsKLeafPower m := fun G hG ↦ by
    have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
    have hle : rank G ≤ M := Finset.le_sup (f := rank) hGS
    have hrank : G.IsKLeafPower (rank G) := by
      dsimp only [rank]; split_ifs
      exact Classical.choose_spec (SimpleGraph.isLeafPower_iff.mp (h G hG))
    exact hrank.even_ge (by omega) ⟨M + 1, by omega⟩
  have hle_top : leafSpan ℱ n ≤ (m : ℕ∞) := by rw [leafSpan_def]; exact sInf_le ⟨m, rfl, hm⟩
  exact lt_of_le_of_lt hle_top (ENat.natCast_lt_top m)

end LeafRankAndSpan

/-! ### 5. Radial Subtree Models and Equivalence with Leaf Powers -/

section RadialSubtreeModels

variable {V : Type u} {I : Type v}

/-- `(T, c, r)` is a **radial subtree model** (RS model) of `G` if `T` is a tree and distinct
vertices `u ≠ v` are adjacent in `G` iff the closed balls `B_T(c u, r u)` and `B_T(c v, r v)`
intersect. -/
def IsRSModel (G : SimpleGraph V) (T : SimpleGraph I) (c : V → I) (r : V → ℕ) : Prop :=
  T.IsTree ∧
    ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ z : I, T.dist z (c u) ≤ r u ∧ T.dist z (c v) ≤ r v)

/-- Definitional characterization of `SimpleGraph.IsRSModel`. -/
theorem isRSModel_def (G : SimpleGraph V) (T : SimpleGraph I) (c : V → I) (r : V → ℕ) :
    G.IsRSModel T c r = (T.IsTree ∧ ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ ∃ z : I, T.dist z (c u) ≤ r u ∧ T.dist z (c v) ≤ r v)) := by
  unfold IsRSModel; rfl

/-- Characterization of `SimpleGraph.IsRSModel` as a `simp` / `grind` normal form. -/
@[simp, grind =]
theorem isRSModel_iff {G : SimpleGraph V} {T : SimpleGraph I} {c : V → I} {r : V → ℕ} :
    G.IsRSModel T c r ↔ T.IsTree ∧ ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ ∃ z : I, T.dist z (c u) ≤ r u ∧ T.dist z (c v) ≤ r v) := by
  rw [isRSModel_def]

theorem IsRSModel.isTree {G : SimpleGraph V} {T : SimpleGraph I} {c : V → I} {r : V → ℕ}
    (h : G.IsRSModel T c r) : T.IsTree := (isRSModel_iff.mp h).1

/-- `G : SimpleGraph V` admits a radial subtree model if `G.IsRSModel T c r` holds for some tree
`T` on a type `I : Type u` in the same universe as `V : Type u`. -/
def HasRSModel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (c : V → I) (r : V → ℕ), G.IsRSModel T c r

/-- Definitional characterization of `SimpleGraph.HasRSModel`. -/
theorem hasRSModel_def {V : Type u} (G : SimpleGraph V) :
    G.HasRSModel =
      ∃ (I : Type u) (T : SimpleGraph I) (c : V → I) (r : V → ℕ), G.IsRSModel T c r := by
  unfold HasRSModel; rfl

/-- Characterization of `SimpleGraph.HasRSModel` as a `simp` / `grind` normal form. -/
@[simp, grind =]
theorem hasRSModel_iff {V : Type u} {G : SimpleGraph V} :
    G.HasRSModel ↔
      ∃ (I : Type u) (T : SimpleGraph I) (c : V → I) (r : V → ℕ), G.IsRSModel T c r := by
  rw [hasRSModel_def]

theorem IsRSModel.hasRSModel {V I : Type u} {G : SimpleGraph V} {T : SimpleGraph I}
    {c : V → I} {r : V → ℕ} (h : G.IsRSModel T c r) : G.HasRSModel :=
  SimpleGraph.hasRSModel_iff.mpr ⟨I, T, c, r, h⟩

/-- Distance-sum characterization of adjacency in a radial subtree model. -/
theorem IsRSModel.adj_iff_dist_le {G : SimpleGraph V} {T : SimpleGraph I} {c : V → I}
    {r : V → ℕ} (h : G.IsRSModel T c r) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ T.dist (c u) (c v) ≤ r u + r v :=
  ((isRSModel_iff.mp h).2 huv).trans h.isTree.exists_dist_le_and_dist_le_iff

/-- Every closed ball `B_T(c v, r v)` in a radial subtree model induces a tree. -/
theorem IsRSModel.isTree_ball {G : SimpleGraph V} {T : SimpleGraph I} {c : V → I}
    {r : V → ℕ} (h : G.IsRSModel T c r) (v : V) :
    (T.induce {z : I | T.dist z (c v) ≤ r v}).IsTree :=
  h.isTree.isTree_induce_ball (c v) (r v)

/-- Every closed ball `B_T(c v, r v)` in a radial subtree model is a subtree of `T`. -/
theorem IsRSModel.isSubtree_ball {G : SimpleGraph V} {T : SimpleGraph I} {c : V → I}
    {r : V → ℕ} (h : G.IsRSModel T c r) (v : V) :
    ((⊤ : T.Subgraph).induce {z : I | T.dist z (c v) ≤ r v}).IsSubtree :=
  h.isTree.isSubtree_induce_ball (c v) (r v)

/-- A `k`-leaf root `(T, τ)` of `G` yields a radial subtree model of `G` on `T.oneSubdivision`
with every radius at most `k`. -/
theorem IsKLeafRoot.exists_isRSModel {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph I}
    {τ : V ≃ T.leafSet} (h : G.IsKLeafRoot k T τ) :
    ∃ (T' : SimpleGraph (OneSubdivVertex T)) (c : V → OneSubdivVertex T) (r : V → ℕ),
      G.IsRSModel T' c r ∧ ∀ v : V, r v ≤ k := by
  let T' := T.oneSubdivision
  let c : V → OneSubdivVertex T := fun v ↦ .inl (τ v).1
  let r : V → ℕ := fun _ ↦ k
  refine ⟨T', c, r, isRSModel_iff.mpr ⟨h.isTree.oneSubdivision, fun u v huv ↦ ?_⟩, fun _ ↦ le_rfl⟩
  rw [h.isTree.oneSubdivision.exists_dist_le_and_dist_le_iff]
  dsimp [T', c, r]
  rw [h.isTree.dist_oneSubdivision_inl, h.adj_iff huv]; omega

/-- Any `k`-leaf power `G : SimpleGraph V` admits a radial subtree model on a tree in `Type u`
with all radii at most `k`. -/
theorem IsKLeafPower.exists_isRSModel {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKLeafPower k) :
    ∃ (I' : Type u) (T' : SimpleGraph I') (c : V → I') (r : V → ℕ),
      G.IsRSModel T' c r ∧ ∀ v : V, r v ≤ k := by
  obtain ⟨_, T, _, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp h
  obtain ⟨T', c, r, hrs, hrle⟩ := hroot.exists_isRSModel
  exact ⟨OneSubdivVertex T, T', c, r, hrs, hrle⟩

/-- If every radial subtree model of `G` requires some vertex radius at least `k`, then
`(k : ℕ∞) ≤ G.leafRank`. -/
theorem le_leafRank_of_forall_isRSModel {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ {I : Type u} {T : SimpleGraph I} {c : V → I} {r : V → ℕ},
      G.IsRSModel T c r → ∃ v : V, k ≤ r v) : (k : ℕ∞) ≤ G.leafRank := by
  refine le_leafRank_of_forall_not_isKLeafPower fun m hm hmk ↦ ?_
  obtain ⟨I', T', c, r, hrs, hrle⟩ := hmk.exists_isRSModel
  obtain ⟨v, hkv⟩ := h hrs
  have := hrle v; omega

/-- If a finite graph `G` admits a radial subtree model with all radii bounded by `k`, then `G`
is a `(2 * k + 2)`-leaf power. -/
theorem IsRSModel.isKLeafPower_of_le [Finite V] {G : SimpleGraph V} {T : SimpleGraph I}
    {c : V → I} {r : V → ℕ} (h : G.IsRSModel T c r) {k : ℕ} (hr : ∀ v : V, r v ≤ k) :
    G.IsKLeafPower (2 * k + 2) := by
  by_cases hnt : Nontrivial V
  · let L : V → ℕ := fun v ↦ k + 1 - r v
    have hL : ∀ v : V, 1 ≤ L v := fun v ↦ by have := hr v; dsimp [L]; omega
    let T' := attachPendantPaths T c L
    have hT' : T'.IsTree := attachPendantPaths_isTree h.isTree c L
    let leaf : V → I ⊕ (Σ v : V, Fin (L v)) := fun v ↦
      .inr ⟨v, ⟨L v - 1, by have := hL v; omega⟩⟩
    have hleaf_inj : Function.Injective leaf := fun u v heq ↦
      congrArg Sigma.fst (Sum.inr.inj heq)
    let A := Set.range leaf
    have hA_nt : A.Nontrivial := by
      obtain ⟨u, v, huv⟩ := hnt
      exact ⟨leaf u, ⟨u, rfl⟩, leaf v, ⟨v, rfl⟩, hleaf_inj.ne huv⟩
    have hA_leaf : A ⊆ T'.leafSet := by
      rintro _ ⟨v, rfl⟩; exact isLeaf_attachPendantPaths_last T c L v (hL v)
    let H := T'.subtreeHull A
    have hH : H.IsSubtree := hT'.isSubtree_subtreeHull hA_nt.nonempty
    have hleaf_eq : H.coe.leafSet = {x : H.verts | x.1 ∈ A} :=
      hT'.leafSet_coe_subtreeHull_eq hA_nt hA_leaf
    let toF : V → H.coe.leafSet := fun v ↦
      ⟨⟨leaf v, T'.subset_verts_subtreeHull A ⟨v, rfl⟩⟩, by rw [hleaf_eq]; exact ⟨v, rfl⟩⟩
    have htoF_inj : Function.Injective toF := fun u v heq ↦
      hleaf_inj (congrArg (fun p : H.coe.leafSet ↦ p.1.1) heq)
    have htoF_surj : Function.Surjective toF := fun x ↦ by
      obtain ⟨v, hv⟩ := (Set.ext_iff.mp hleaf_eq x.1).mp x.2
      exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
    let τ : V ≃ H.coe.leafSet := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
    have hroot : G.IsKLeafRoot (2 * k + 2) H.coe τ := by
      refine isKLeafRoot_iff.mpr ⟨by omega, hH.isTree, fun u v huv ↦ ?_⟩
      change G.Adj u v ↔ H.coe.dist (τ u).1 (τ v).1 ≤ 2 * k + 2
      rw [hT'.dist_coe hH (τ u).1 (τ v).1]
      change G.Adj u v ↔ T'.dist (leaf u) (leaf v) ≤ 2 * k + 2
      rw [attachPendantPaths_dist_inr_inr h.isTree c L huv, h.adj_iff_dist_le huv]
      change T.dist (c u) (c v) ≤ r u + r v ↔
        ((k + 1 - r u - 1) + 1) + T.dist (c u) (c v) + ((k + 1 - r v - 1) + 1) ≤ 2 * k + 2
      have hru := hr u; have hrv := hr v; omega
    exact hroot.isKLeafPower_of_finite
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isKLeafPower_of_subsingleton G (by omega)

/-- Every finite graph admitting a radial subtree model is a leaf power. -/
theorem IsRSModel.isLeafPower [Finite V] {G : SimpleGraph V} {T : SimpleGraph I}
    {c : V → I} {r : V → ℕ} (h : G.IsRSModel T c r) : G.IsLeafPower := by
  let _ : Fintype V := Fintype.ofFinite V
  let k : ℕ := Finset.univ.sup r
  exact (h.isKLeafPower_of_le fun v ↦ Finset.le_sup (Finset.mem_univ v)).isLeafPower

/-- A finite graph is a leaf power iff it admits a radial subtree model. -/
theorem hasRSModel_iff_isLeafPower {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.HasRSModel ↔ G.IsLeafPower :=
  ⟨fun h ↦ let ⟨_, _, _, _, hrs⟩ := SimpleGraph.hasRSModel_iff.mp h; hrs.isLeafPower,
    fun h ↦ let ⟨_, hk⟩ := SimpleGraph.isLeafPower_iff.mp h
      let ⟨_, _, _, _, hrs, _⟩ := hk.exists_isRSModel; hrs.hasRSModel⟩

end RadialSubtreeModels

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every complete graph `⊤ : SimpleGraph V` is a `2`-leaf power. -/
theorem isKLeafPower_top_two {V : Type u} : (⊤ : SimpleGraph V).IsKLeafPower 2 := by
  by_cases hnt : Nontrivial V
  · let T : SimpleGraph (Option V) := starGraph (none : Option V)
    have htree : T.IsTree := (isCaterpillar_starGraph (none : Option V)).isTree
    have hleaf : T.leafSet = Set.range some := by
      ext x; simp only [mem_leafSet_iff, Set.mem_range]
      cases x with
      | none =>
        refine iff_of_false (fun h ↦ ?_) (by simp)
        obtain ⟨u, v, huv⟩ := hnt
        have h1 : T.Adj none (some u) := starGraph_center_adj (Option.some_ne_none u).symm
        have h2 : T.Adj none (some v) := starGraph_center_adj (Option.some_ne_none v).symm
        exact huv (Option.some.inj (h.eq_of_adj h1 h2))
      | some v =>
        refine iff_of_true
          ⟨none, starGraph_center_adj' (Option.some_ne_none v).symm, fun z hz ↦ ?_⟩ ⟨v, rfl⟩
        exact (starGraph_adj.mp hz).2.resolve_left (Option.some_ne_none v)
    let toF : V → T.leafSet := fun v ↦ ⟨some v, by rw [hleaf]; exact ⟨v, rfl⟩⟩
    have hbij : Function.Bijective toF :=
      ⟨fun _ _ h ↦ Option.some.inj (congrArg Subtype.val h), fun z ↦ by
        obtain ⟨v, hv⟩ := (Set.ext_iff.mp hleaf z.1).mp z.2
        exact ⟨v, Subtype.ext hv⟩⟩
    let τ : V ≃ T.leafSet := Equiv.ofBijective toF hbij
    refine SimpleGraph.isKLeafPower_iff.mpr
      ⟨Option V, T, τ, isKLeafRoot_iff.mpr ⟨by decide, htree, fun u v huv ↦ ?_⟩⟩
    rw [top_adj]; refine iff_of_true huv ?_
    change T.dist (some u) (some v) ≤ 2
    exact dist_le (Walk.cons
      (show T.Adj (some u) none from starGraph_center_adj' (Option.some_ne_none u).symm)
      (Walk.cons (show T.Adj none (some v) from starGraph_center_adj (Option.some_ne_none v).symm)
        .nil))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isKLeafPower_of_subsingleton (⊤ : SimpleGraph V) (by decide)

/-- Positive witness: `completeGraph (Fin 3)` is a `2`-leaf power. -/
theorem isKLeafPower_completeGraph_fin_three : (completeGraph (Fin 3)).IsKLeafPower 2 :=
  isKLeafPower_top_two

/-- Positive witness: `completeGraph (Fin 3)` is a leaf power. -/
theorem isLeafPower_completeGraph_fin_three : (completeGraph (Fin 3)).IsLeafPower :=
  isKLeafPower_completeGraph_fin_three.isLeafPower

/-- `completeGraph (Fin 3)` is not a `1`-leaf power (no three leaves in a tree can be
pairwise at distance at most `1`). -/
theorem not_isKLeafPower_completeGraph_fin_three_one :
    ¬ (completeGraph (Fin 3)).IsKLeafPower 1 := by
  intro h
  obtain ⟨_, T, τ, hroot⟩ := SimpleGraph.isKLeafPower_iff.mp h
  have hd01 : T.dist (τ 0).1 (τ 1).1 ≤ 1 := hroot.dist_le_of_adj (by decide)
  have hd02 : T.dist (τ 0).1 (τ 2).1 ≤ 1 := hroot.dist_le_of_adj (by decide)
  have hne01 : (τ 0).1 ≠ (τ 1).1 := fun h ↦
    (by decide : (0 : Fin 3) ≠ 1) (τ.injective (Subtype.ext h))
  have hne02 : (τ 0).1 ≠ (τ 2).1 := fun h ↦
    (by decide : (0 : Fin 3) ≠ 2) (τ.injective (Subtype.ext h))
  have hne12 : (τ 1).1 ≠ (τ 2).1 := fun h ↦
    (by decide : (1 : Fin 3) ≠ 2) (τ.injective (Subtype.ext h))
  have hpos01 : 0 < T.dist (τ 0).1 (τ 1).1 := hroot.isTree.connected.pos_dist_of_ne hne01
  have hpos02 : 0 < T.dist (τ 0).1 (τ 2).1 := hroot.isTree.connected.pos_dist_of_ne hne02
  have ha01 : T.Adj (τ 0).1 (τ 1).1 := dist_eq_one_iff_adj.mp (by omega)
  have ha02 : T.Adj (τ 0).1 (τ 2).1 := dist_eq_one_iff_adj.mp (by omega)
  exact hne12 ((τ 0).2.eq_of_adj ha01 ha02)

/-- The complete graph `completeGraph (Fin 3)` has leaf rank `2`. -/
theorem leafRank_completeGraph_fin_three : (completeGraph (Fin 3)).leafRank = 2 := by
  refine le_antisymm isKLeafPower_completeGraph_fin_three.leafRank_le ?_
  refine le_leafRank_of_forall_not_isKLeafPower (k := 2) fun m hm hmk ↦ ?_
  have h1 := hmk.one_le
  obtain rfl : m = 1 := by omega
  exact not_isKLeafPower_completeGraph_fin_three_one hmk

/-- Negative witness: `cycleGraph 4` admits no radial subtree model. -/
theorem not_isRSModel_cycleGraph_four {I : Type v} {T : SimpleGraph I} {c : Fin 4 → I}
    {r : Fin 4 → ℕ} : ¬ (cycleGraph 4).IsRSModel T c r := by
  intro h
  have h01 : T.dist (c 0) (c 1) ≤ r 0 + r 1 := (h.adj_iff_dist_le (by decide)).mp (by decide)
  have h12 : T.dist (c 1) (c 2) ≤ r 1 + r 2 := (h.adj_iff_dist_le (by decide)).mp (by decide)
  have h23 : T.dist (c 2) (c 3) ≤ r 2 + r 3 := (h.adj_iff_dist_le (by decide)).mp (by decide)
  have h03 : T.dist (c 0) (c 3) ≤ r 0 + r 3 := (h.adj_iff_dist_le (by decide)).mp (by decide)
  have h02 : r 0 + r 2 < T.dist (c 0) (c 2) := by
    by_contra hle; push Not at hle
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2) ((h.adj_iff_dist_le (by decide)).mpr hle)
  have h13 : r 1 + r 3 < T.dist (c 1) (c 3) := by
    by_contra hle; push Not at hle
    exact (by decide : ¬ (cycleGraph 4).Adj 1 3) ((h.adj_iff_dist_le (by decide)).mpr hle)
  have h4pt := h.isTree.dist_add_dist_le_max_of_four (c 0) (c 1) (c 2) (c 3)
  omega

/-- Negative witness: `cycleGraph 4` does not admit any radial subtree model. -/
theorem not_hasRSModel_cycleGraph_four : ¬ (cycleGraph 4).HasRSModel := by
  intro h
  obtain ⟨_, _, _, _, hrs⟩ := SimpleGraph.hasRSModel_iff.mp h
  exact not_isRSModel_cycleGraph_four hrs

/-- Negative witness: `cycleGraph 4` is not a leaf power. -/
theorem not_isLeafPower_cycleGraph_four : ¬ (cycleGraph 4).IsLeafPower := by
  rw [← hasRSModel_iff_isLeafPower]; exact not_hasRSModel_cycleGraph_four

/-- The `4`-cycle `cycleGraph 4` has leaf rank `⊤`. -/
theorem leafRank_cycleGraph_four : (cycleGraph 4).leafRank = ⊤ :=
  leafRank_eq_top_iff.mpr not_isLeafPower_cycleGraph_four

end Witnesses

end SimpleGraph
