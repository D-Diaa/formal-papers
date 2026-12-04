module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Dominators, Immediate Dominators, Dominator Trees, and Iterated Dominator Depth

This module develops the theory of vertex dominance, immediate dominators, dominator trees, and
iterated dominator paths/depths in arbitrary and finite directed graphs (`Digraph V`, permitting
self-loops and arbitrary cycle structure), building on
`PaperLib.Combinatorics.Digraph.DirectedPathCycle`, `PaperLib.Combinatorics.Digraph.InTree`,
and `PaperLib.Combinatorics.Digraph.OutForest`:

1. **Dominance and strict dominance on arbitrary vertex types (`PaperLib.Digraph.Dominates`,
   `PaperLib.Digraph.StrictDominates`)**:
   characterizations via all `TauCeti.ArrowWalk`s
   (`PaperLib.Digraph.dominates_iff_forall_arrowWalk`) and vertex-deletion reachability
   (`PaperLib.Digraph.dominates_iff_not_reflTransGen_deleteVertex`), unconditional transitivity
   (`PaperLib.Digraph.Dominates.trans`), reachability-guarded antisymmetry
   (`PaperLib.Digraph.Dominates.eq_of_dominates`), comparability of co-dominators
   (`PaperLib.Digraph.Dominates.comparable_left`), partial/strict order instances on globally
   reachable digraphs (`PaperLib.Digraph.isPartialOrder_dominates`,
   `PaperLib.Digraph.isStrictOrder_strictDominates`), the between-interval path-avoidance lemma
   (`PaperLib.Digraph.exists_isDirectedPathFromTo_avoiding_of_strictDominates`), and digraph
   isomorphism invariance (`PaperLib.Digraph.Iso.dominates_iff`,
   `PaperLib.Digraph.Iso.strictDominates_iff`).
2. **Immediate dominators and dominator trees on finite vertex types (`PaperLib.Digraph.idom`,
   `PaperLib.Digraph.domTree`)**:
   existence and uniqueness of immediate dominators (`PaperLib.Digraph.existsUnique_idom`,
   `PaperLib.Digraph.idom_eq_iff`), the dominator tree `PaperLib.Digraph.domTree D r` as an
   out-forest (`PaperLib.Digraph.isOutForest_domTree`) whose reachability recovers
   `PaperLib.Digraph.Dominates D r` and `PaperLib.Digraph.StrictDominates D r`
   (`PaperLib.Digraph.reflTransGen_domTree_iff`, `PaperLib.Digraph.transGen_domTree_iff`),
   rooted out-arborescence and converse strict rooted in-tree structure on globally reachable
   digraphs (`PaperLib.Digraph.isRootedTree_domTree`,
   `PaperLib.Digraph.isStrictRootedInTree_reverse_domTree`), arc-avoiding bypass paths
   (`PaperLib.Digraph.domTree_adj_avoiding`), and the unique-child arc theorem
   (`PaperLib.Digraph.adj_of_unique_domTree_child`).
3. **Iterated immediate dominators, dominator paths, and dominator depth (`PaperLib.Digraph.dom`,
   `PaperLib.Digraph.domPath`, `PaperLib.Digraph.domDepth`)**:
   iteration `dom D r v k = (idom D r)^[k] v`, canonical root-to-vertex dominator tree path
   `domPath D r v`, dominator depth `domDepth D r v`, walk-length correspondences
   (`PaperLib.Digraph.dom_eq_of_arrowWalk_domTree`,
   `PaperLib.Digraph.exists_arrowWalk_domTree_of_dom_le_domDepth`,
   `PaperLib.Digraph.exists_arrowWalk_domTree_length_eq_of_dom`), and root-stabilization
   characterizations (`PaperLib.Digraph.dom_domDepth_eq_root`,
   `PaperLib.Digraph.dom_eq_root_of_domDepth_le`,
   `PaperLib.Digraph.dom_le_domDepth_iff_of_eq_root`).
4. **Non-vacuity and boundary witnesses (`PaperLib.Digraph.cycDomFinFour`,
   `PaperLib.Digraph.discSymFinThree`)**:
   a cyclic self-looped `Fin 4` digraph with nontrivial rooted dominator tree and a disconnected
   symmetric `Fin 3` witness violating antisymmetry of `Dominates discSymFinThree 0`.

## Main definitions

- `PaperLib.Digraph.Dominates`, `PaperLib.Digraph.StrictDominates`
- `PaperLib.Digraph.idom`, `PaperLib.Digraph.domTree`
- `PaperLib.Digraph.dom`, `PaperLib.Digraph.domPath`, `PaperLib.Digraph.domDepth`
- `PaperLib.Digraph.cycDomFinFour`, `PaperLib.Digraph.discSymFinThree`

## Main results

- `PaperLib.Digraph.dominates_iff_forall_arrowWalk`,
  `PaperLib.Digraph.dominates_iff_not_reflTransGen_deleteVertex`,
  `PaperLib.Digraph.Dominates.trans`, `PaperLib.Digraph.Dominates.eq_of_dominates`,
  `PaperLib.Digraph.Dominates.comparable_left`, `PaperLib.Digraph.isPartialOrder_dominates`,
  `PaperLib.Digraph.isStrictOrder_strictDominates`,
  `PaperLib.Digraph.exists_isDirectedPathFromTo_avoiding_of_strictDominates`,
  `PaperLib.Digraph.Iso.dominates_iff`, `PaperLib.Digraph.Iso.strictDominates_iff`
- `PaperLib.Digraph.existsUnique_idom`, `PaperLib.Digraph.idom_strictDominates`,
  `PaperLib.Digraph.dominates_idom`, `PaperLib.Digraph.idom_eq_iff`,
  `PaperLib.Digraph.Dominates.exists_strictDominates_eq_idom`
- `PaperLib.Digraph.isSource_root_domTree`, `PaperLib.Digraph.isOutForest_domTree`,
  `PaperLib.Digraph.reflTransGen_domTree_iff`, `PaperLib.Digraph.transGen_domTree_iff`,
  `PaperLib.Digraph.isRootedTree_domTree`,
  `PaperLib.Digraph.isStrictRootedInTree_reverse_domTree`,
  `PaperLib.Digraph.domTree_adj_avoiding`, `PaperLib.Digraph.adj_of_unique_domTree_child`
- `PaperLib.Digraph.dominates_dom`, `PaperLib.Digraph.isDirectedPathFromTo_domPath`,
  `PaperLib.Digraph.mem_domPath_iff`, `PaperLib.Digraph.domDepth_lt_of_strictDominates`,
  `PaperLib.Digraph.dom_domDepth_eq_root`, `PaperLib.Digraph.dom_eq_of_arrowWalk_domTree`,
  `PaperLib.Digraph.dom_eq_root_of_domDepth_le`,
  `PaperLib.Digraph.exists_arrowWalk_domTree_of_dom_le_domDepth`,
  `PaperLib.Digraph.exists_arrowWalk_domTree_length_eq_of_dom`
- `PaperLib.Digraph.isRootedTree_domTree_cycDomFinFour`,
  `PaperLib.Digraph.not_isPartialOrder_dominates_discSymFinThree`

## References

- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, CRC Press, 2015,
  doi:10.1201/b19731.
- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  doi:10.1007/978-3-642-24488-9.
- P. Rosenstiehl and R. E. Tarjan, *Rectilinear planar layouts and bipolar orientations of planar
  graphs*, Discrete & Computational Geometry 1(4) (1986), 343–353, doi:10.1007/bf02187706.
- H. Perfect, *Applications of Menger's graph theorem*, J. Math. Anal. Appl. 22(1) (1968),
  96–111, doi:10.1016/0022-247x(68)90163-7.
- J. Starzyk and A. Konczykowska, *Flowgraph analysis of large electronic networks*, IEEE Trans.
  Circuits and Systems 33(3) (1986), 302–315, doi:10.1109/tcs.1986.1085914.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph Function Relation

/-! ### Section 1: Dominance and Strict Dominance on Arbitrary Vertex Types -/

section Dominance
variable {V : Type*}

private lemma arrowWalk_isDirectedPathFromTo {D : _root_.Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    D.IsDirectedPathFromTo p.vertices u v :=
  ⟨⟨@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p, (TauCeti.ArrowWalk.isPath_def p).mp hp,
      D.isChain_vertices p⟩,
    @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u v p, TauCeti.ArrowWalk.vertices_getLast? p⟩

private lemma exists_isPath_vertices_subset {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) :
    ∃ p' : TauCeti.ArrowWalk Q u v, p'.IsPath ∧ p'.vertices ⊆ p.vertices := by
  obtain ⟨p', hp', harr⟩ := p.exists_isPath_arrows_subset
  refine ⟨p', hp', fun x hx ↦ ?_⟩
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p', List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact @Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p, List.mem_cons]
    exact .inr (List.mem_map_of_mem (harr ha))

private lemma arrowWalk_vertices_subset_comp_left {Q : V → V → Type*} {u v w : V}
    (p₁ : TauCeti.ArrowWalk Q u v) (p₂ : TauCeti.ArrowWalk Q v w) :
    p₁.vertices ⊆ (p₁.comp p₂).vertices := by
  let _ : Quiver V := ⟨Q⟩
  intro x hx
  have hdrop : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v p₁
  rw [← hdrop, List.mem_append, List.mem_singleton] at hx
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p₂)

private lemma start_mem_dropLast_of_ne {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) (hne : u ≠ v) : u ∈ p.vertices.dropLast := by
  let _ : Quiver V := ⟨Q⟩
  have hlen : 0 < p.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ u v p h0)
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨Q⟩ u v p
  have hdne : p.vertices.dropLast ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
  have hhead : p.vertices.dropLast.head? = some u := by
    have h1 : (p.vertices.dropLast ++ [v]).head? = some u := by
      rw [@Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v p]
      exact @Quiver.Path.vertices_head? V ⟨Q⟩ u v p
    rwa [List.head?_append_of_ne_nil _ hdne] at h1
  exact List.mem_of_head? hhead

/-- Vertex `u` dominates vertex `v` from root `r` in `D` if every simple directed path from `r`
to `v` in `D` passes through `u`. -/
@[expose] def Dominates (D : _root_.Digraph V) (r u v : V) : Prop :=
  ∀ P : List V, D.IsDirectedPathFromTo P r v → u ∈ P

/-- Definitional unfolding of `PaperLib.Digraph.Dominates`. -/
lemma dominates_def (D : _root_.Digraph V) (r u v : V) :
    Dominates D r u v = ∀ P : List V, D.IsDirectedPathFromTo P r v → u ∈ P := rfl

/-- Characterization of `PaperLib.Digraph.Dominates` via simple directed paths from `r` to `v`. -/
@[grind =] theorem dominates_iff {D : _root_.Digraph V} {r u v : V} :
    Dominates D r u v ↔ ∀ P : List V, D.IsDirectedPathFromTo P r v → u ∈ P := .rfl

/-- Vertex `u` strictly dominates vertex `v` from root `r` in `D` if `u` dominates `v` from `r`
and `u ≠ v`. -/
@[expose] def StrictDominates (D : _root_.Digraph V) (r u v : V) : Prop :=
  Dominates D r u v ∧ u ≠ v

/-- Definitional unfolding of `PaperLib.Digraph.StrictDominates`. -/
lemma strictDominates_def (D : _root_.Digraph V) (r u v : V) :
    StrictDominates D r u v = (Dominates D r u v ∧ u ≠ v) := rfl

/-- Characterization of `PaperLib.Digraph.StrictDominates`. -/
@[grind =] theorem strictDominates_iff {D : _root_.Digraph V} {r u v : V} :
    StrictDominates D r u v ↔ Dominates D r u v ∧ u ≠ v := .rfl

/-- Every vertex dominates itself from any root `r`. -/
@[simp] theorem dominates_self (D : _root_.Digraph V) (r v : V) : Dominates D r v v :=
  fun _ hP ↦ List.mem_of_getLast? hP.getLast?_eq

/-- The root `r` dominates every vertex `v` in `D`. -/
@[simp] theorem dominates_root (D : _root_.Digraph V) (r v : V) : Dominates D r r v :=
  fun _ hP ↦ List.mem_of_head? hP.head?_eq

/-- `u` dominates `v` from `r` if and only if `u` appears on every directed walk from `r` to `v`
along `D.AdjHom`. -/
theorem dominates_iff_forall_arrowWalk {D : _root_.Digraph V} {r u v : V} :
    Dominates D r u v ↔ ∀ p : TauCeti.ArrowWalk D.AdjHom r v, u ∈ p.vertices := by
  constructor
  · intro huv p
    obtain ⟨p', hp', hsub⟩ := exists_isPath_vertices_subset p
    exact hsub (huv p'.vertices (arrowWalk_isDirectedPathFromTo hp'))
  · intro h P hP
    let p : TauCeti.ArrowWalk D.AdjHom r v :=
      (D.arrowWalkEquiv r v).symm ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩
    have hp : p.vertices = P := vertices_arrowWalkEquiv_symm_apply _
    exact hp ▸ h p

/-- Non-dominance witnessed by a simple directed path avoiding `u`. -/
theorem not_dominates_iff_exists_isDirectedPathFromTo {D : _root_.Digraph V} {r u v : V} :
    ¬ Dominates D r u v ↔ ∃ P : List V, D.IsDirectedPathFromTo P r v ∧ u ∉ P := by
  simp only [dominates_iff, not_forall, exists_prop]

/-- Non-dominance witnessed by an arrow walk avoiding `u`. -/
theorem not_dominates_iff_exists_arrowWalk {D : _root_.Digraph V} {r u v : V} :
    ¬ Dominates D r u v ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom r v, u ∉ p.vertices := by
  simp [dominates_iff_forall_arrowWalk]

private lemma reflTransGen_deleteVertex_of_notMem {D : _root_.Digraph V} {u x y : V}
    (p : TauCeti.ArrowWalk D.AdjHom x y) (hnot : u ∉ p.vertices) :
    ReflTransGen (D.deleteVertex u).Adj x y := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => exact .refl
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or] at hnot
    have hw_mem : w ∈ q.vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ x w q
    have hwu : w ≠ u := fun h ↦ hnot.1 (h ▸ hw_mem)
    have hzu : z ≠ u := fun h ↦ hnot.2 h.symm
    exact (ih hnot.1).tail ((D.deleteVertex_adj u w z).mpr ⟨e.down, hwu, hzu⟩)

private lemma notMem_of_arrowWalk_deleteVertex {D : _root_.Digraph V} {u x y : V}
    (p : TauCeti.ArrowWalk (D.deleteVertex u).AdjHom x y) (hx : x ≠ u) : u ∉ p.vertices := by
  induction p with
  | nil => simpa using hx.symm
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or]
    have hzu : z ≠ u := ((D.deleteVertex_adj u w z).mp e.down).2.2
    exact ⟨ih, hzu.symm⟩

/-- Vertex `u` dominates `v` from `r` if and only if `u = r`, `u = v`, or `v` is unreachable
from `r` after deleting `u`. -/
theorem dominates_iff_not_reflTransGen_deleteVertex {D : _root_.Digraph V} {r u v : V} :
    Dominates D r u v ↔
      u = r ∨ u = v ∨ ¬ Relation.ReflTransGen (D.deleteVertex u).Adj r v := by
  by_cases hur : u = r
  · subst hur; simp
  by_cases huv : u = v
  · subst huv; simp
  simp only [hur, huv, false_or]
  rw [dominates_iff_forall_arrowWalk]
  constructor
  · intro h hdel
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hdel
    let φ : (D.deleteVertex u).Hom D := ⟨id, fun hab ↦ (D.deleteVertex_le u) hab⟩
    let q : TauCeti.ArrowWalk D.AdjHom r v := φ.mapArrowWalk p
    have hq : q.vertices = p.vertices := by simp [q, φ]
    have hnot : u ∉ p.vertices := notMem_of_arrowWalk_deleteVertex p (Ne.symm hur)
    exact hnot (hq ▸ h q)
  · intro h p
    by_contra hnot
    exact h (reflTransGen_deleteVertex_of_notMem p hnot)

/-- Dominance from a fixed root `r` is unconditionally transitive. -/
theorem Dominates.trans {D : _root_.Digraph V} {r u v w : V} (huv : Dominates D r u v)
    (hvw : Dominates D r v w) : Dominates D r u w := by
  rw [dominates_iff_forall_arrowWalk] at huv hvw ⊢
  intro p
  obtain ⟨p₁, p₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r w p v (hvw p)
  exact arrowWalk_vertices_subset_comp_left p₁ p₂ (huv p₁)

/-- If `u` dominates `v` from `r` and `v` is reachable from `r`, then `r` reaches `u` and `u`
reaches `v`. -/
theorem Dominates.reflTransGen_of_reflTransGen {D : _root_.Digraph V} {r u v : V}
    (huv : Dominates D r u v) (hrv : Relation.ReflTransGen D.Adj r v) :
    Relation.ReflTransGen D.Adj r u ∧ Relation.ReflTransGen D.Adj u v := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrv
  obtain ⟨p₁, p₂, _⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r v p u
      (dominates_iff_forall_arrowWalk.mp huv p)
  exact ⟨nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
    nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩

/-- Dominance from `r` is antisymmetric on vertices reachable from `r`. -/
theorem Dominates.eq_of_dominates {D : _root_.Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) (huv : Dominates D r u v)
    (hvu : Dominates D r v u) : u = v := by
  obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrv
  obtain ⟨p, hp, -⟩ := exists_isPath_vertices_subset p0
  obtain ⟨p₁, p₂, hp_eq⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r v p u
      (dominates_iff_forall_arrowWalk.mp huv p)
  change TauCeti.ArrowWalk D.AdjHom r u at p₁
  change TauCeti.ArrowWalk D.AdjHom u v at p₂
  have hv₁ : v ∈ p₁.vertices := dominates_iff_forall_arrowWalk.mp hvu p₁
  have hdrop : p₁.vertices.dropLast ++ [u] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ r u p₁
  rw [← hdrop, List.mem_append, List.mem_singleton] at hv₁
  rcases hv₁ with hv_drop | rfl
  · have hnd : (p₁.vertices.dropLast ++ p₂.vertices).Nodup := by
      have h : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
      have hveq : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
        rw [hp_eq]; exact @Quiver.Path.vertices_comp V ⟨D.AdjHom⟩ _ _ _ p₁ p₂
      rwa [hveq] at h
    have hv₂ : v ∈ p₂.vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u v p₂
    exact ((List.nodup_append.mp hnd).2.2 v hv_drop v hv₂ rfl).elim
  · rfl

/-- Only the root `r` can dominate `r` from `r`. -/
theorem Dominates.eq_root_of_dominates_root {D : _root_.Digraph V} {r u : V}
    (h : Dominates D r u r) : u = r := by
  have hmem := dominates_iff_forall_arrowWalk.mp h (TauCeti.ArrowWalk.nil r)
  simpa using hmem

/-- No vertex strictly dominates the root `r` from `r`. -/
theorem StrictDominates.not_dominates_root {D : _root_.Digraph V} {r u : V} :
    ¬ StrictDominates D r u r :=
  fun ⟨h, hne⟩ ↦ hne h.eq_root_of_dominates_root

/-- Mixed transitivity: `Dominates` followed by `StrictDominates` yields `StrictDominates` when the
target is reachable from `r`. -/
theorem Dominates.strictDominates_trans {D : _root_.Digraph V} {r u v w : V}
    (hrw : Relation.ReflTransGen D.Adj r w) (huv : Dominates D r u v)
    (hvw : StrictDominates D r v w) : StrictDominates D r u w :=
  ⟨huv.trans hvw.1, fun hwu ↦ hvw.2 (hvw.1.eq_of_dominates hrw (hwu ▸ huv))⟩

/-- Mixed transitivity: `StrictDominates` followed by `Dominates` yields `StrictDominates` when
the target is reachable from `r`. -/
theorem StrictDominates.trans_dominates {D : _root_.Digraph V} {r u v w : V}
    (hrw : Relation.ReflTransGen D.Adj r w) (huv : StrictDominates D r u v)
    (hvw : Dominates D r v w) : StrictDominates D r u w :=
  ⟨huv.1.trans hvw, fun hwu ↦
    huv.2 (huv.1.eq_of_dominates (hvw.reflTransGen_of_reflTransGen hrw).1 (hwu ▸ hvw))⟩

/-- Transitivity of strict dominance when the target is reachable from `r`. -/
theorem StrictDominates.trans {D : _root_.Digraph V} {r u v w : V}
    (hrw : Relation.ReflTransGen D.Adj r w) (huv : StrictDominates D r u v)
    (hvw : StrictDominates D r v w) : StrictDominates D r u w :=
  huv.trans_dominates hrw hvw.1

/-- **Dominator tree comparability**: any two dominators of a reachable vertex `w` are comparable
under `Dominates D r`. -/
theorem Dominates.comparable_left {D : _root_.Digraph V} {r u v w : V}
    (hrw : Relation.ReflTransGen D.Adj r w) (huw : Dominates D r u w)
    (hvw : Dominates D r v w) : Dominates D r u v ∨ Dominates D r v u := by
  by_cases huv : Dominates D r u v
  · exact .inl huv
  · right
    by_contra hvu
    have huv_ne : u ≠ v := fun h ↦ huv (h ▸ dominates_self D r v)
    obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrw
    obtain ⟨p, hp, -⟩ := exists_isPath_vertices_subset p0
    obtain ⟨p₁, p₂, hp_eq⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r w p u
        (dominates_iff_forall_arrowWalk.mp huw p)
    change TauCeti.ArrowWalk D.AdjHom r u at p₁
    change TauCeti.ArrowWalk D.AdjHom u w at p₂
    by_cases hv2 : v ∈ p₂.vertices
    · obtain ⟨q₁, q₂, hq_eq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w p₂ v hv2
      change TauCeti.ArrowWalk D.AdjHom u v at q₁
      change TauCeti.ArrowWalk D.AdjHom v w at q₂
      have hp₂_path : p₂.IsPath := by
        rw [hp_eq] at hp
        exact hp.of_comp_right
      have hq_nodup : (q₁.vertices.dropLast ++ q₂.vertices).Nodup := by
        have h : p₂.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p₂).mp hp₂_path
        have hveq : p₂.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
          rw [hq_eq]; exact @Quiver.Path.vertices_comp V ⟨D.AdjHom⟩ _ _ _ q₁ q₂
        rwa [hveq] at h
      have hu_q1 : u ∈ q₁.vertices.dropLast := start_mem_dropLast_of_ne q₁ huv_ne
      have hu_not_q2 : u ∉ q₂.vertices :=
        fun h ↦ (List.nodup_append.mp hq_nodup).2.2 u hu_q1 u h rfl
      obtain ⟨pP, hu_not_pP⟩ := not_dominates_iff_exists_arrowWalk.mp huv
      have hu_comp : u ∈ (pP.comp q₂).vertices :=
        dominates_iff_forall_arrowWalk.mp huw (pP.comp q₂)
      rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hu_comp
      exact hu_comp.elim (fun h ↦ hu_not_pP (List.dropLast_subset _ h)) hu_not_q2
    · obtain ⟨pQ, hv_not_pQ⟩ := not_dominates_iff_exists_arrowWalk.mp hvu
      have hv_comp : v ∈ (pQ.comp p₂).vertices :=
        dominates_iff_forall_arrowWalk.mp hvw (pQ.comp p₂)
      rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hv_comp
      exact hv_comp.elim (fun h ↦ hv_not_pQ (List.dropLast_subset _ h)) hv2

/-- When every vertex is reachable from `r`, `Dominates D r` is a partial order on `V`. -/
theorem isPartialOrder_dominates {D : _root_.Digraph V} {r : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) :
    IsPartialOrder V (Dominates D r) where
  refl _ := dominates_self D r _
  trans _ _ _ := Dominates.trans
  antisymm _ v huv hvu := huv.eq_of_dominates (hreach v) hvu

/-- When every vertex is reachable from `r`, `StrictDominates D r` is a strict partial order on
`V`. -/
theorem isStrictOrder_strictDominates {D : _root_.Digraph V} {r : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) :
    IsStrictOrder V (StrictDominates D r) where
  irrefl _ h := h.2 rfl
  trans _ _ w := StrictDominates.trans (hreach w)

/-- **Between-interval path avoidance**: if `w` is reachable from `r`, `u` strictly dominates `w`,
and `x ∉ {u, w}` does not lie strictly between `u` and `w` in the dominance order, then some
simple directed path from `u` to `w` avoids `x`. -/
theorem exists_isDirectedPathFromTo_avoiding_of_strictDominates {D : _root_.Digraph V}
    {r u w x : V} (hrw : Relation.ReflTransGen D.Adj r w) (huw : StrictDominates D r u w)
    (hxu : x ≠ u) (hxw : x ≠ w) (hnot : ¬ (StrictDominates D r u x ∧ StrictDominates D r x w)) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q u w ∧ x ∉ Q := by
  by_cases hxw_dom : Dominates D r x w
  · have hxw_sdom : StrictDominates D r x w := ⟨hxw_dom, hxw⟩
    have hux_not : ¬ Dominates D r u x := fun hux ↦ hnot ⟨⟨hux, hxu.symm⟩, hxw_sdom⟩
    have hxu_dom : Dominates D r x u :=
      (huw.1.comparable_left hrw hxw_dom).resolve_left hux_not
    obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrw
    obtain ⟨p, hp, -⟩ := exists_isPath_vertices_subset p0
    obtain ⟨p₁, p₂, hp_eq⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r w p u
        (dominates_iff_forall_arrowWalk.mp huw.1 p)
    change TauCeti.ArrowWalk D.AdjHom r u at p₁
    change TauCeti.ArrowWalk D.AdjHom u w at p₂
    have hx_p1 : x ∈ p₁.vertices := dominates_iff_forall_arrowWalk.mp hxu_dom p₁
    have hdrop : p₁.vertices.dropLast ++ [u] = p₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ r u p₁
    rw [← hdrop, List.mem_append, List.mem_singleton] at hx_p1
    have hx_drop : x ∈ p₁.vertices.dropLast := hx_p1.resolve_right hxu
    have hp_nd : (p₁.vertices.dropLast ++ p₂.vertices).Nodup := by
      have h : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
      have hveq : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
        rw [hp_eq]; exact @Quiver.Path.vertices_comp V ⟨D.AdjHom⟩ _ _ _ p₁ p₂
      rwa [hveq] at h
    have hx_not_p2 : x ∉ p₂.vertices :=
      fun hx2 ↦ (List.nodup_append.mp hp_nd).2.2 x hx_drop x hx2 rfl
    exact ⟨p₂.vertices,
      arrowWalk_isDirectedPathFromTo (by rw [hp_eq] at hp; exact hp.of_comp_right), hx_not_p2⟩
  · obtain ⟨p, hx_not_p⟩ := not_dominates_iff_exists_arrowWalk.mp hxw_dom
    obtain ⟨p₁, p₂, hp_eq⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ r w p u
        (dominates_iff_forall_arrowWalk.mp huw.1 p)
    change TauCeti.ArrowWalk D.AdjHom u w at p₂
    have hx_not_p2 : x ∉ p₂.vertices := fun hx2 ↦ hx_not_p <| by
      rw [hp_eq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact .inr hx2
    obtain ⟨q, hq, hqsub⟩ := exists_isPath_vertices_subset p₂
    exact ⟨q.vertices, arrowWalk_isDirectedPathFromTo hq, fun hx ↦ hx_not_p2 (hqsub hx)⟩

private lemma map_isDirectedPathFromTo {W : Type*} {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Hom E) (hinj : Injective φ) {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) : E.IsDirectedPathFromTo (P.map φ) (φ u) (φ v) := by
  refine ⟨⟨fun h ↦ hP.isDirectedPath.ne_nil (List.map_eq_nil_iff.mp h),
      hP.isDirectedPath.nodup.map hinj, ?_⟩,
    by rw [List.head?_map, hP.head?_eq]; rfl,
    by rw [List.getLast?_map, hP.getLast?_eq]; rfl⟩
  rw [List.isChain_map]
  exact hP.isDirectedPath.isChain.imp fun _ _ hadj ↦ φ.map_rel hadj

/-- Digraph isomorphisms preserve and reflect dominance. -/
theorem Iso.dominates_iff {W : Type*} {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : _root_.Digraph.Iso D E) {r u v : V} :
    Dominates E (φ r) (φ u) (φ v) ↔ Dominates D r u v := by
  constructor
  · intro h P hP
    have hmem := h (P.map φ) (map_isDirectedPathFromTo φ.toRelEmbedding.toRelHom φ.injective hP)
    obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hmem
    exact (φ.injective hw_eq) ▸ hw
  · intro h Q hQ
    have hQ' : D.IsDirectedPathFromTo (Q.map φ.symm) r v := by
      simpa [RelIso.symm_apply_apply] using
        map_isDirectedPathFromTo φ.symm.toRelEmbedding.toRelHom φ.symm.injective hQ
    obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp (h (Q.map φ.symm) hQ')
    have hweq : φ u = w := (φ.symm.injective (hw_eq.trans (φ.symm_apply_apply u).symm)).symm
    exact hweq ▸ hw

/-- Digraph isomorphisms preserve and reflect strict dominance. -/
theorem Iso.strictDominates_iff {W : Type*} {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : _root_.Digraph.Iso D E) {r u v : V} :
    StrictDominates E (φ r) (φ u) (φ v) ↔ StrictDominates D r u v := by
  rw [PaperLib.Digraph.strictDominates_iff, PaperLib.Digraph.strictDominates_iff,
    Iso.dominates_iff φ, φ.injective.ne_iff]

end Dominance

/-! ### Section 2: Immediate Dominators, Dominator Trees, and Iterated Depth -/

section DominatorTree
variable {V : Type*} [Finite V]

/-- **Existence and uniqueness of the immediate dominator**: every reachable non-root vertex `v ≠ r`
in a finite digraph admits a unique greatest strict dominator. -/
theorem existsUnique_idom {D : _root_.Digraph V} {r v : V} (hne : v ≠ r)
    (hrv : Relation.ReflTransGen D.Adj r v) :
    ∃! m : V,
      StrictDominates D r m v ∧ ∀ u : V, StrictDominates D r u v → Dominates D r u m := by
  let _ : LE V := ⟨Dominates D r⟩
  let _ : IsTrans V LE.le := ⟨fun _ _ _ ↦ Dominates.trans⟩
  let S : Set V := {u : V | StrictDominates D r u v}
  obtain ⟨m, hmS, hmmax⟩ :=
    (Set.toFinite S).exists_maximal ⟨r, dominates_root D r v, hne.symm⟩
  refine ⟨m, ⟨hmS, fun u hu ↦ ?_⟩, fun m' ⟨hm'S, hm'max⟩ ↦ ?_⟩
  · rcases hu.1.comparable_left hrv hmS.1 with hum | hmu
    · exact hum
    · exact hmmax hu hmu
  · have hm_reach : Relation.ReflTransGen D.Adj r m :=
      (hmS.1.reflTransGen_of_reflTransGen hrv).1
    exact Dominates.eq_of_dominates hm_reach (hmmax hm'S (hm'max m hmS)) (hm'max m hmS)

/-- The immediate dominator `idom D r v` of `v` with respect to root `r` in a finite digraph `D`:
the unique strict dominator of `v` dominated by every strict dominator of `v` when `v ≠ r` is
reachable from `r`, defaulting to `r` otherwise. -/
noncomputable def idom (D : _root_.Digraph V) (r v : V) : V := by
  classical
  exact if h : v ≠ r ∧ Relation.ReflTransGen D.Adj r v then
    (existsUnique_idom h.1 h.2).exists.choose
  else r

/-- The immediate dominator of the root `r` is `r`. -/
@[simp] theorem idom_self (D : _root_.Digraph V) (r : V) : idom D r r = r := by
  classical
  rw [idom, dite_eq_right fun h ↦ absurd rfl h.1]

/-- For an unreachable vertex `v`, `idom D r v` defaults to `r`. -/
theorem idom_of_not_reflTransGen {D : _root_.Digraph V} {r v : V}
    (h : ¬ Relation.ReflTransGen D.Adj r v) : idom D r v = r := by
  classical
  rw [idom, dite_eq_right fun hv ↦ absurd hv.2 h]

/-- Every reachable non-root vertex `v ≠ r` is strictly dominated by `idom D r v`. -/
theorem idom_strictDominates {D : _root_.Digraph V} {r v : V} (hne : v ≠ r)
    (hrv : Relation.ReflTransGen D.Adj r v) : StrictDominates D r (idom D r v) v := by
  classical
  rw [idom, dite_eq_left ⟨hne, hrv⟩]
  exact (existsUnique_idom hne hrv).exists.choose_spec.1

/-- Every strict dominator of a reachable non-root vertex `v ≠ r` dominates `idom D r v`. -/
theorem dominates_idom {D : _root_.Digraph V} {r u v : V} (hne : v ≠ r)
    (hrv : Relation.ReflTransGen D.Adj r v) (hu : StrictDominates D r u v) :
    Dominates D r u (idom D r v) := by
  classical
  rw [idom, dite_eq_left ⟨hne, hrv⟩]
  exact (existsUnique_idom hne hrv).exists.choose_spec.2 u hu

/-- Characterization of `idom D r v = m` for a reachable non-root vertex `v ≠ r`. -/
theorem idom_eq_iff {D : _root_.Digraph V} {r v m : V} (hne : v ≠ r)
    (hrv : Relation.ReflTransGen D.Adj r v) :
    idom D r v = m ↔
      StrictDominates D r m v ∧ ∀ u : V, StrictDominates D r u v → Dominates D r u m := by
  constructor
  · rintro rfl
    exact ⟨idom_strictDominates hne hrv, fun _ hu ↦ dominates_idom hne hrv hu⟩
  · rintro ⟨hm, hmax⟩
    have hm_reach : Relation.ReflTransGen D.Adj r m :=
      (hm.1.reflTransGen_of_reflTransGen hrv).1
    exact Dominates.eq_of_dominates hm_reach
      (hmax (idom D r v) (idom_strictDominates hne hrv)) (dominates_idom hne hrv hm)

/-- Every strict dominator `u` of a reachable vertex `v` dominates `idom D r v` (without needing
`v ≠ r` separately). -/
theorem Dominates.exists_strictDominates_eq_idom {D : _root_.Digraph V} {r u v : V}
    (hu : StrictDominates D r u v) (hrv : Relation.ReflTransGen D.Adj r v) :
    Dominates D r u (idom D r v) :=
  dominates_idom (fun h ↦ StrictDominates.not_dominates_root (h ▸ hu)) hrv hu

/-- The dominator tree `domTree D r` of a finite digraph `D` rooted at `r`, with arcs
`idom D r v → v` for every reachable non-root vertex `v ≠ r`. -/
@[expose] noncomputable def domTree (D : _root_.Digraph V) (r : V) : _root_.Digraph V where
  Adj u v := v ≠ r ∧ Relation.ReflTransGen D.Adj r v ∧ u = idom D r v

/-- Definitional unfolding of `PaperLib.Digraph.domTree`. -/
lemma domTree_def (D : _root_.Digraph V) (r : V) :
    domTree D r = ⟨fun u v ↦ v ≠ r ∧ Relation.ReflTransGen D.Adj r v ∧ u = idom D r v⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.domTree`. -/
@[simp, grind =] theorem domTree_adj (D : _root_.Digraph V) (r u v : V) :
    (domTree D r).Adj u v ↔ v ≠ r ∧ Relation.ReflTransGen D.Adj r v ∧ u = idom D r v := .rfl

/-- Simplified adjacency characterization in `domTree D r` when all vertices are reachable from
`r`. -/
theorem domTree_adj_iff_of_reach {D : _root_.Digraph V} {r : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) (u v : V) :
    (domTree D r).Adj u v ↔ v ≠ r ∧ u = idom D r v := by
  simp [hreach v]

/-- The root `r` is always a source in `domTree D r`. -/
theorem isSource_root_domTree (D : _root_.Digraph V) (r : V) : (domTree D r).IsSource r :=
  fun _ h ↦ h.1 rfl

private lemma strictDominates_and_reach_of_transGen_domTree {D : _root_.Digraph V} {r u v : V}
    (huv : Relation.TransGen (domTree D r).Adj u v) :
    StrictDominates D r u v ∧ Relation.ReflTransGen D.Adj r v := by
  induction huv with
  | single hadj =>
    rcases (domTree_adj D r _ _).mp hadj with ⟨hvne, hrv, rfl⟩
    exact ⟨idom_strictDominates hvne hrv, hrv⟩
  | @tail x y hux hxy ih =>
    rcases (domTree_adj D r _ _).mp hxy with ⟨hyne, hry, rfl⟩
    exact ⟨ih.1.trans hry (idom_strictDominates hyne hry), hry⟩

/-- The dominator tree `domTree D r` is an out-forest (`Digraph.IsOutForest`). -/
theorem isOutForest_domTree (D : _root_.Digraph V) (r : V) : (domTree D r).IsOutForest := by
  refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · exact (strictDominates_and_reach_of_transGen_domTree hv).1.2 rfl
  · exact h₁.2.2.trans h₂.2.2.symm

/-- For any vertex `v` reachable from `r`, `u` reaches `v` in `domTree D r` if and only if `u`
dominates `v` from `r` in `D`. -/
theorem reflTransGen_domTree_iff {D : _root_.Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) :
    Relation.ReflTransGen (domTree D r).Adj u v ↔ Dominates D r u v := by
  constructor
  · intro h
    clear hrv
    induction h with
    | refl => exact dominates_self D r u
    | @tail x y _ hxy ih =>
      rcases (domTree_adj D r x y).mp hxy with ⟨hyne, hry, rfl⟩
      exact ih.trans (idom_strictDominates hyne hry).1
  · have hwf : WellFounded (TransGen (domTree D r).Adj) := by
      have : IsTrans V (TransGen (domTree D r).Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
      have : Std.Irrefl (TransGen (domTree D r).Adj) := ⟨(isOutForest_domTree D r).isAcyclic⟩
      exact Finite.wellFounded_of_trans_of_irrefl (TransGen (domTree D r).Adj)
    intro huv
    revert hrv huv
    induction v using hwf.induction with
    | h v ih =>
      intro hrv huv
      by_cases heq : u = v
      · exact heq ▸ .refl
      · have hsdom : StrictDominates D r u v := ⟨huv, heq⟩
        have hvne : v ≠ r := fun h ↦ StrictDominates.not_dominates_root (h ▸ hsdom)
        have hadj : (domTree D r).Adj (idom D r v) v := ⟨hvne, hrv, rfl⟩
        have hm_reach : Relation.ReflTransGen D.Adj r (idom D r v) :=
          ((idom_strictDominates hvne hrv).1.reflTransGen_of_reflTransGen hrv).1
        exact (ih (idom D r v) (.single hadj) hm_reach (dominates_idom hvne hrv hsdom)).tail hadj

/-- For any vertex `v` reachable from `r`, `u` reaches `v` in one or more steps in `domTree D r`
if and only if `u` strictly dominates `v` from `r` in `D`. -/
theorem transGen_domTree_iff {D : _root_.Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) :
    Relation.TransGen (domTree D r).Adj u v ↔ StrictDominates D r u v := by
  refine ⟨fun h ↦ (strictDominates_and_reach_of_transGen_domTree h).1, fun h ↦ ?_⟩
  exact (reflTransGen_iff_eq_or_transGen.mp
    ((reflTransGen_domTree_iff hrv).mpr h.1)).resolve_left h.2.symm

/-- When every vertex is reachable from `r`, `(domTree D r).reverse` is a strict rooted in-tree
at `r`. -/
theorem isStrictRootedInTree_reverse_domTree {D : _root_.Digraph V} {r : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) :
    (domTree D r).reverse.IsStrictRootedInTree r := by
  refine isStrictRootedInTree_of_parentMap (domTree D r).reverse r (idom D r)
    (fun u ↦ {w : V | StrictDominates D r w u}.ncard) ?_ ?_
  · intro u v
    rw [reverse_adj, domTree_adj_iff_of_reach hreach, eq_comm]
  · intro u hu
    have hm : StrictDominates D r (idom D r u) u := idom_strictDominates hu (hreach u)
    have hssub : {w : V | StrictDominates D r w (idom D r u)} ⊂
        {w : V | StrictDominates D r w u} := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ hw.trans (hreach u) hm, fun heq ↦ ?_⟩
      have hmem : idom D r u ∈ {w : V | StrictDominates D r w u} := hm
      rw [← heq] at hmem
      exact hmem.2 rfl
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)

/-- When every vertex is reachable from `r`, `domTree D r` is a rooted tree (out-arborescence). -/
theorem isRootedTree_domTree {D : _root_.Digraph V} {r : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) : (domTree D r).IsRootedTree := by
  change (domTree D r).reverse.reverse.IsRootedTree
  exact (isStrictRootedInTree_reverse_domTree hreach).isRootedTree_reverse

/-- If `u` is the immediate dominator of `v` in `domTree D r` and `x ∉ {u, v}`, then some simple
directed path from `u` to `v` in `D` avoids `x`. -/
theorem domTree_adj_avoiding {D : _root_.Digraph V} {r u v x : V} (huv : (domTree D r).Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : ∃ Q : List V, D.IsDirectedPathFromTo Q u v ∧ x ∉ Q := by
  rcases (domTree_adj D r u v).mp huv with ⟨hvne, hrv, rfl⟩
  have hm := idom_strictDominates hvne hrv
  refine exists_isDirectedPathFromTo_avoiding_of_strictDominates hrv hm hxu hxv ?_
  rintro ⟨hmx, hxv_dom⟩
  have hxm := dominates_idom hvne hrv hxv_dom
  have hx_reach := (hxv_dom.1.reflTransGen_of_reflTransGen hrv).1
  exact hxu (Dominates.eq_of_dominates hx_reach hmx.1 hxm).symm

/-- **Unique-child arc theorem**: if every vertex is reachable from `r` and `v` is the unique
child of `u` in `domTree D r`, then `(u, v)` is an arc of `D` itself. -/
theorem adj_of_unique_domTree_child {D : _root_.Digraph V} {r u v : V}
    (hreach : ∀ z : V, Relation.ReflTransGen D.Adj r z)
    (huv : (domTree D r).Adj u v) (huniq : ∀ z : V, (domTree D r).Adj u z → z = v) :
    D.Adj u v := by
  rcases (domTree_adj D r u v).mp huv with ⟨hvne, hrv, rfl⟩
  have hm := idom_strictDominates hvne hrv
  obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrv
  obtain ⟨p, hp, -⟩ := exists_isPath_vertices_subset p0
  cases p with
  | nil => exact (hvne rfl).elim
  | @cons x _ q e =>
    change TauCeti.ArrowWalk D.AdjHom r x at q
    change D.AdjHom x v at e
    have hv_not_q : v ∉ q.vertices := hp.target_notMem_vertices_of_cons
    by_cases hmx : Dominates D r (idom D r v) x
    · by_cases heq : idom D r v = x
      · exact heq ▸ e.down
      · have htree : Relation.ReflTransGen (domTree D r).Adj (idom D r v) x :=
          (reflTransGen_domTree_iff (hreach x)).mpr hmx
        rcases ReflTransGen.cases_head htree with rfl | ⟨z, hmz, hzx⟩
        · exact (heq rfl).elim
        · have hzv : z = v := huniq z hmz
          rw [hzv] at hzx
          have hvx : Dominates D r v x := (reflTransGen_domTree_iff (hreach x)).mp hzx
          exact (hv_not_q (dominates_iff_forall_arrowWalk.mp hvx q)).elim
    · obtain ⟨q', hm_not_q'⟩ := not_dominates_iff_exists_arrowWalk.mp hmx
      have hm_in : idom D r v ∈ (q'.cons e).vertices :=
        dominates_iff_forall_arrowWalk.mp hm.1 (q'.cons e)
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hm_in
      exact (hm_in.elim hm_not_q' hm.2).elim

/-- The `k`-th iterated immediate dominator `(idom D r)^[k] v` of `v` in `D` with respect to root
`r`. -/
@[expose] noncomputable def dom (D : _root_.Digraph V) (r v : V) (k : ℕ) : V :=
  (idom D r)^[k] v

/-- Definitional unfolding of `PaperLib.Digraph.dom`. -/
lemma dom_def (D : _root_.Digraph V) (r v : V) (k : ℕ) : dom D r v k = (idom D r)^[k] v := rfl

/-- Zero iterations of `idom D r` return the starting vertex `v`. -/
@[simp] theorem dom_zero (D : _root_.Digraph V) (r v : V) : dom D r v 0 = v := rfl

/-- One iteration of `idom D r` is `idom D r v`. -/
theorem dom_one (D : _root_.Digraph V) (r v : V) : dom D r v 1 = idom D r v := rfl

/-- Successor recurrence on the outside of `dom`. -/
theorem dom_succ (D : _root_.Digraph V) (r v : V) (k : ℕ) :
    dom D r v (k + 1) = idom D r (dom D r v k) :=
  iterate_succ_apply' (idom D r) k v

/-- Successor recurrence on the starting vertex of `dom`. -/
theorem dom_succ_right (D : _root_.Digraph V) (r v : V) (k : ℕ) :
    dom D r v (k + 1) = dom D r (idom D r v) k :=
  iterate_succ_apply (idom D r) k v

/-- Iterated immediate dominators fix the root `r`. -/
@[simp] theorem dom_root (D : _root_.Digraph V) (r : V) (k : ℕ) : dom D r r k = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dom_succ, ih, idom_self]

/-- Every iterated immediate dominator `dom D r v k` of a reachable vertex `v` dominates `v` from
`r`. -/
theorem dominates_dom {D : _root_.Digraph V} {r v : V} (hrv : Relation.ReflTransGen D.Adj r v)
    (k : ℕ) : Dominates D r (dom D r v k) v := by
  induction k with
  | zero => exact dominates_self D r v
  | succ k ih =>
    rw [dom_succ]
    by_cases hw : dom D r v k = r
    · rw [hw, idom_self]; exact dominates_root D r v
    · have hrw := (ih.reflTransGen_of_reflTransGen hrv).1
      exact (idom_strictDominates hw hrw).1.trans ih

/-- The canonical root-to-`v` vertex list in `domTree D r` when `v` is reachable from `r`,
defaulting to `[v]` when `v` is unreachable from `r`. -/
noncomputable def domPath (D : _root_.Digraph V) (r v : V) : List V := by
  classical
  exact if hrv : Relation.ReflTransGen D.Adj r v then
    (nonempty_arrowWalk_iff_reflTransGen.mpr
      ((reflTransGen_domTree_iff hrv).mpr (dominates_root D r v))).some.vertices
  else [v]

private lemma reach_of_arrowWalk_domTree_root {D : _root_.Digraph V} {r v : V}
    (p : TauCeti.ArrowWalk (domTree D r).AdjHom r v) : Relation.ReflTransGen D.Adj r v := by
  cases p with
  | nil => exact .refl
  | cons _ e => exact e.down.2.1

private lemma domPath_eq_vertices_of_arrowWalk {D : _root_.Digraph V} {r v : V}
    (p : TauCeti.ArrowWalk (domTree D r).AdjHom r v) : domPath D r v = p.vertices := by
  classical
  have hrv := reach_of_arrowWalk_domTree_root p
  rw [domPath, dite_eq_left hrv]
  congr 1
  exact (isOutForest_domTree D r).eq_of_arrowWalk _ p

/-- For an unreachable vertex `v`, the canonical dominator path `domPath D r v` is `[v]`. -/
theorem domPath_of_not_reflTransGen {D : _root_.Digraph V} {r v : V}
    (h : ¬ Relation.ReflTransGen D.Adj r v) : domPath D r v = [v] := by
  classical
  rw [domPath, dite_eq_right h]

/-- For every reachable vertex `v`, `domPath D r v` is a simple directed path from `r` to `v` in
`domTree D r`. -/
theorem isDirectedPathFromTo_domPath {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) :
    (domTree D r).IsDirectedPathFromTo (domPath D r v) r v := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff hrv).mpr (dominates_root D r v))
  rw [domPath_eq_vertices_of_arrowWalk p]
  exact arrowWalk_isDirectedPathFromTo ((isOutForest_domTree D r).isAcyclic.isPath_arrowWalk p)

/-- For every reachable vertex `v`, `u` lies on `domPath D r v` if and only if `u` dominates `v`
from `r` in `D`. -/
theorem mem_domPath_iff {D : _root_.Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) : u ∈ domPath D r v ↔ Dominates D r u v := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff hrv).mpr (dominates_root D r v))
  rw [domPath_eq_vertices_of_arrowWalk p]
  constructor
  · intro hu
    obtain ⟨_, p₂, _⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨(domTree D r).AdjHom⟩ r v p u hu
    exact (reflTransGen_domTree_iff hrv).mp (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩)
  · intro huv
    have hru := (huv.reflTransGen_of_reflTransGen hrv).1
    obtain ⟨p₁⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
      ((reflTransGen_domTree_iff hru).mpr (dominates_root D r u))
    obtain ⟨p₂⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr ((reflTransGen_domTree_iff hrv).mpr huv)
    rw [(isOutForest_domTree D r).eq_of_arrowWalk p (p₁.comp p₂), TauCeti.ArrowWalk.vertices_comp,
      List.mem_append]
    exact .inr (@Quiver.Path.start_mem_vertices V ⟨(domTree D r).AdjHom⟩ u v p₂)

/-- `domPath D r v` never repeats a vertex. -/
theorem nodup_domPath (D : _root_.Digraph V) (r v : V) : (domPath D r v).Nodup := by
  by_cases hrv : Relation.ReflTransGen D.Adj r v
  · exact (isDirectedPathFromTo_domPath hrv).isDirectedPath.nodup
  · rw [domPath_of_not_reflTransGen hrv]
    exact List.nodup_singleton v

/-- The canonical dominator path `domPath D r v` is never empty. -/
theorem domPath_ne_nil (D : _root_.Digraph V) (r v : V) : domPath D r v ≠ [] := by
  by_cases hrv : Relation.ReflTransGen D.Adj r v
  · exact (isDirectedPathFromTo_domPath hrv).isDirectedPath.ne_nil
  · rw [domPath_of_not_reflTransGen hrv]
    exact List.cons_ne_nil _ _

/-- At the root `r`, `domPath D r r = [r]`. -/
@[simp] theorem domPath_root (D : _root_.Digraph V) (r : V) : domPath D r r = [r] := by
  simpa using domPath_eq_vertices_of_arrowWalk (TauCeti.ArrowWalk.nil (Q := (domTree D r).AdjHom) r)

/-- Extending along a dominator-tree arc `(u, v)` appends `v` to `domPath D r u`. -/
theorem domPath_of_domTree_adj {D : _root_.Digraph V} {r u v : V} (huv : (domTree D r).Adj u v) :
    domPath D r v = domPath D r u ++ [v] := by
  rcases (domTree_adj D r u v).mp huv with ⟨hvne, hrv, rfl⟩
  have hru : Relation.ReflTransGen D.Adj r (idom D r v) :=
    ((idom_strictDominates hvne hrv).1.reflTransGen_of_reflTransGen hrv).1
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff hru).mpr (dominates_root D r (idom D r v)))
  rw [domPath_eq_vertices_of_arrowWalk (p.cons ⟨huv⟩), domPath_eq_vertices_of_arrowWalk p,
    TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

/-- The dominator-tree depth of `v` from root `r`, defined as `(domPath D r v).length - 1`. -/
@[expose] noncomputable def domDepth (D : _root_.Digraph V) (r v : V) : ℕ :=
  (domPath D r v).length - 1

/-- Definitional unfolding of `PaperLib.Digraph.domDepth`. -/
lemma domDepth_def (D : _root_.Digraph V) (r v : V) :
    domDepth D r v = (domPath D r v).length - 1 := rfl

/-- The root `r` has dominator depth `0`. -/
@[simp] theorem domDepth_root (D : _root_.Digraph V) (r : V) : domDepth D r r = 0 := by
  simp [domDepth_def]

/-- Each arc `(u, v)` in `domTree D r` increments dominator depth by `1`. -/
theorem domDepth_of_domTree_adj {D : _root_.Digraph V} {r u v : V} (huv : (domTree D r).Adj u v) :
    domDepth D r v = domDepth D r u + 1 := by
  rcases (domTree_adj D r u v).mp huv with ⟨hvne, hrv, hmeq⟩
  have hru : Relation.ReflTransGen D.Adj r u :=
    hmeq ▸ ((idom_strictDominates hvne hrv).1.reflTransGen_of_reflTransGen hrv).1
  have hpos : 0 < (domPath D r u).length :=
    (isDirectedPathFromTo_domPath hru).isDirectedPath.length_pos
  rw [domDepth_def, domDepth_def, domPath_of_domTree_adj huv, List.length_append,
    List.length_singleton]
  omega

/-- Strict dominance strictly increases dominator depth on reachable vertices. -/
theorem domDepth_lt_of_strictDominates {D : _root_.Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) (huv : StrictDominates D r u v) :
    domDepth D r u < domDepth D r v := by
  have htr : Relation.TransGen (domTree D r).Adj u v :=
    (transGen_domTree_iff hrv).mpr huv
  clear hrv huv
  induction htr with
  | single h => rw [domDepth_of_domTree_adj h]; omega
  | tail _ h ih => rw [domDepth_of_domTree_adj h]; exact ih.trans (Nat.lt_succ_self _)

/-- **Walk-length identity in `domTree D r`**: a dominator-tree walk of length `l` from `u` to `v`
identifies `u` with `dom D r v l` and satisfies `domDepth D r v = domDepth D r u + l`. -/
theorem dom_eq_of_arrowWalk_domTree {D : _root_.Digraph V} {r u v : V}
    (p : TauCeti.ArrowWalk (domTree D r).AdjHom u v) :
    dom D r v p.length = u ∧ domDepth D r v = domDepth D r u + p.length := by
  let _ : Quiver V := ⟨(domTree D r).AdjHom⟩
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons w z q e ih =>
    change TauCeti.ArrowWalk (domTree D r).AdjHom u w at q
    change (domTree D r).AdjHom w z at e
    have hweq : w = idom D r z := ((domTree_adj D r w z).mp e.down).2.2
    have hlen : (q.cons e).length = q.length + 1 := rfl
    have hdom : dom D r z (q.cons e).length = u := by
      rw [hlen, dom_succ_right, ← hweq, ih.1]
    have hdep : domDepth D r z = domDepth D r u + (q.cons e).length := by
      rw [hlen, domDepth_of_domTree_adj e.down, ih.2, Nat.add_assoc]
    exact ⟨hdom, hdep⟩

/-- Iterating `idom D r` exactly `domDepth D r v` times from a reachable vertex `v` reaches `r`. -/
theorem dom_domDepth_eq_root {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) : dom D r v (domDepth D r v) = r := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff hrv).mpr (dominates_root D r v))
  have hlen : domDepth D r v = p.length := by
    rw [domDepth_def, domPath_eq_vertices_of_arrowWalk p,
      @Quiver.Path.vertices_length V ⟨(domTree D r).AdjHom⟩ r v p, Nat.add_sub_cancel]
  rw [hlen]
  exact (dom_eq_of_arrowWalk_domTree p).1

/-- Once `k ≥ domDepth D r v` for a reachable vertex `v`, `dom D r v k = r`. -/
theorem dom_eq_root_of_domDepth_le {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (hk : domDepth D r v ≤ k) :
    dom D r v k = r := by
  have hadd : k = (k - domDepth D r v) + domDepth D r v := by omega
  rw [hadd, dom_def, Function.iterate_add_apply, ← dom_def, ← dom_def,
    dom_domDepth_eq_root hrv, dom_root]

/-- If `dom D r v k ≠ r` for a reachable vertex `v`, then `k < domDepth D r v`. -/
theorem lt_domDepth_of_dom_ne_root {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (hneq : dom D r v k ≠ r) :
    k < domDepth D r v :=
  lt_of_not_ge fun hk ↦ hneq (dom_eq_root_of_domDepth_le hrv hk)

omit [Finite V] in
private def castWalkStart {Q : V → V → Type*} {u u' v : V} (h : u = u')
    (p : TauCeti.ArrowWalk Q u v) : TauCeti.ArrowWalk Q u' v :=
  h ▸ p

omit [Finite V] in
private lemma length_castWalkStart {Q : V → V → Type*} {u u' v : V} (h : u = u')
    (p : TauCeti.ArrowWalk Q u v) : (castWalkStart h p).length = p.length := by
  subst h; rfl

/-- For any `k ≤ domDepth D r v` at a reachable vertex `v`, there exists a dominator-tree walk of
length `k` from `dom D r v k` to `v`. -/
theorem exists_arrowWalk_domTree_of_dom_le_domDepth {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (hk : k ≤ domDepth D r v) :
    ∃ p : TauCeti.ArrowWalk (domTree D r).AdjHom (dom D r v k) v, p.length = k := by
  induction k generalizing v with
  | zero => exact ⟨TauCeti.ArrowWalk.nil v, rfl⟩
  | succ k ih =>
    have hvne : v ≠ r := fun h ↦ by subst h; simp at hk
    have hadj : (domTree D r).Adj (idom D r v) v := ⟨hvne, hrv, rfl⟩
    have hm_reach : Relation.ReflTransGen D.Adj r (idom D r v) :=
      ((idom_strictDominates hvne hrv).1.reflTransGen_of_reflTransGen hrv).1
    have hk' : k ≤ domDepth D r (idom D r v) := by
      have hdep := domDepth_of_domTree_adj hadj
      omega
    obtain ⟨q, hqlen⟩ := ih hm_reach hk'
    refine ⟨castWalkStart (dom_succ_right D r v k).symm (q.cons ⟨hadj⟩), ?_⟩
    rw [length_castWalkStart]
    exact congrArg (· + 1) hqlen

/-- Whenever `dom D r v k ≠ r` for a reachable vertex `v`, there exists a dominator-tree walk of
length `k` from `dom D r v k` to `v`. -/
theorem exists_arrowWalk_domTree_length_eq_of_dom {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (hneq : dom D r v k ≠ r) :
    ∃ p : TauCeti.ArrowWalk (domTree D r).AdjHom (dom D r v k) v, p.length = k :=
  exists_arrowWalk_domTree_of_dom_le_domDepth hrv (lt_domDepth_of_dom_ne_root hrv hneq).le

/-- Every positive iterate `dom D r v k` (`0 < k`) strictly dominates any reachable non-root vertex
`v ≠ r`. -/
theorem strictDominates_dom_of_pos {D : _root_.Digraph V} {r v : V} (hne : v ≠ r)
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (hk : 0 < k) :
    StrictDominates D r (dom D r v k) v := by
  by_cases hle : k ≤ domDepth D r v
  · obtain ⟨p, hplen⟩ := exists_arrowWalk_domTree_of_dom_le_domDepth hrv hle
    generalize hu : dom D r v k = u at p hplen ⊢
    have htr : Relation.TransGen (domTree D r).Adj u v := by
      cases p with
      | nil => exact absurd hplen.symm hk.ne'
      | cons q e =>
        exact Relation.TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩) e.down
    exact (transGen_domTree_iff hrv).mp htr
  · rw [dom_eq_root_of_domDepth_le hrv (Nat.le_of_not_ge hle)]
    exact ⟨dominates_root D r v, hne.symm⟩

/-- When `dom D r v k = r` at a reachable vertex `v`, `k ≤ domDepth D r v` holds if and only if
`k = 0` or the previous iterate `dom D r v (k - 1)` is distinct from `r`. -/
theorem dom_le_domDepth_iff_of_eq_root {D : _root_.Digraph V} {r v : V}
    (hrv : Relation.ReflTransGen D.Adj r v) {k : ℕ} (heq : dom D r v k = r) :
    k ≤ domDepth D r v ↔ k = 0 ∨ dom D r v (k - 1) ≠ r := by
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact .inl rfl
    · right
      intro hprev
      obtain ⟨p, hplen⟩ :=
        exists_arrowWalk_domTree_of_dom_le_domDepth hrv (Nat.le_trans (Nat.sub_le k 1) hk)
      have hdep := (dom_eq_of_arrowWalk_domTree (castWalkStart hprev p)).2
      rw [domDepth_root, zero_add, length_castWalkStart, hplen] at hdep
      omega
  · rintro (rfl | hprev)
    · exact Nat.zero_le _
    · have hlt := lt_domDepth_of_dom_ne_root hrv hprev
      omega

end DominatorTree

/-! ### Section 3: Non-Vacuity and Boundary Witnesses on `Fin 4` and `Fin 3` -/

section Witnesses

/-- Cyclic self-looped digraph on `Fin 4` with arcs `0 → 1`, `1 → 1`, `1 ↔ 2`, `1 → 3`, `2 → 3`.
-/
@[expose] def cycDomFinFour : _root_.Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `PaperLib.Digraph.cycDomFinFour`. -/
lemma cycDomFinFour_def :
    cycDomFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.cycDomFinFour`. -/
@[simp, grind =] theorem cycDomFinFour_adj (u v : Fin 4) :
    cycDomFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := .rfl

/-- Every vertex of `cycDomFinFour` is reachable from `0`. -/
theorem reflTransGen_cycDomFinFour (v : Fin 4) : Relation.ReflTransGen cycDomFinFour.Adj 0 v := by
  have h01 : cycDomFinFour.Adj 0 1 := by simp
  have h12 : cycDomFinFour.Adj 1 2 := by simp
  have h13 : cycDomFinFour.Adj 1 3 := by simp
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h01).tail h13

/-- The dominator tree `domTree cycDomFinFour 0` is a rooted tree (out-arborescence). -/
theorem isRootedTree_domTree_cycDomFinFour : (domTree cycDomFinFour 0).IsRootedTree :=
  isRootedTree_domTree reflTransGen_cycDomFinFour

/-- The converse of `domTree cycDomFinFour 0` is a strict rooted in-tree at `0`. -/
theorem isStrictRootedInTree_reverse_domTree_cycDomFinFour :
    (domTree cycDomFinFour 0).reverse.IsStrictRootedInTree 0 :=
  isStrictRootedInTree_reverse_domTree reflTransGen_cycDomFinFour

private lemma dominates_cycDomFinFour_one {v : Fin 4} (hv0 : v ≠ 0) :
    Dominates cycDomFinFour 0 1 v := by
  intro P hP
  cases P with
  | nil => exact absurd rfl hP.isDirectedPath.ne_nil
  | cons x t =>
    have hx : x = 0 := by simpa using hP.head?_eq
    subst hx
    cases t with
    | nil =>
      have hv : v = 0 := (by simpa using hP.getLast?_eq : (0 : Fin 4) = v).symm
      exact (hv0 hv).elim
    | cons y t' =>
      have h0y : cycDomFinFour.Adj 0 y :=
        (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
      have hy : y = 1 := by
        simp only [cycDomFinFour_adj] at h0y
        fin_cases y <;> simp at h0y ⊢
      subst hy
      simp

private lemma not_dominates_cycDomFinFour_of_mem_out {v u : Fin 4} (hv : v = 1 ∨ v = 2 ∨ v = 3)
    (hu : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ v) : ¬ Dominates cycDomFinFour 0 u v := by
  rw [not_dominates_iff_exists_isDirectedPathFromTo]
  rcases hv with rfl | rfl | rfl
  · refine ⟨[0, 1], ⟨⟨by simp, by decide, by simp [List.isChain_cons_cons]⟩, rfl, rfl⟩, ?_⟩
    simp [hu.1, hu.2.1]
  · refine ⟨[0, 1, 2], ⟨⟨by simp, by decide, by simp [List.isChain_cons_cons]⟩, rfl, rfl⟩, ?_⟩
    simp [hu.1, hu.2.1, hu.2.2]
  · refine ⟨[0, 1, 3], ⟨⟨by simp, by decide, by simp [List.isChain_cons_cons]⟩, rfl, rfl⟩, ?_⟩
    simp [hu.1, hu.2.1, hu.2.2]

/-- In `cycDomFinFour`, the immediate dominator of `1` from `0` is `0`. -/
theorem idom_cycDomFinFour_one : idom cycDomFinFour 0 1 = 0 := by
  rw [idom_eq_iff (by decide) (reflTransGen_cycDomFinFour 1)]
  refine ⟨⟨dominates_root _ _ _, by decide⟩, fun u hu ↦ ?_⟩
  fin_cases u
  · exact dominates_self _ _ _
  · exact (hu.2 rfl).elim
  · exact (not_dominates_cycDomFinFour_of_mem_out (.inl rfl) (by decide) hu.1).elim
  · exact (not_dominates_cycDomFinFour_of_mem_out (.inl rfl) (by decide) hu.1).elim

/-- In `cycDomFinFour`, the immediate dominator of `2` from `0` is `1`. -/
theorem idom_cycDomFinFour_two : idom cycDomFinFour 0 2 = 1 := by
  rw [idom_eq_iff (by decide) (reflTransGen_cycDomFinFour 2)]
  refine ⟨⟨dominates_cycDomFinFour_one (by decide), by decide⟩, fun u hu ↦ ?_⟩
  fin_cases u
  · exact dominates_root _ _ _
  · exact dominates_self _ _ _
  · exact (hu.2 rfl).elim
  · exact (not_dominates_cycDomFinFour_of_mem_out (.inr (.inl rfl)) (by decide) hu.1).elim

/-- In `cycDomFinFour`, the immediate dominator of `3` from `0` is `1`. -/
theorem idom_cycDomFinFour_three : idom cycDomFinFour 0 3 = 1 := by
  rw [idom_eq_iff (by decide) (reflTransGen_cycDomFinFour 3)]
  refine ⟨⟨dominates_cycDomFinFour_one (by decide), by decide⟩, fun u hu ↦ ?_⟩
  fin_cases u
  · exact dominates_root _ _ _
  · exact dominates_self _ _ _
  · exact (not_dominates_cycDomFinFour_of_mem_out (.inr (.inr rfl)) (by decide) hu.1).elim
  · exact (hu.2 rfl).elim

/-- Disconnected symmetric boundary digraph on `Fin 3` with `1 ↔ 2` and isolated root `0`. -/
@[expose] def discSymFinThree : _root_.Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `PaperLib.Digraph.discSymFinThree`. -/
lemma discSymFinThree_def :
    discSymFinThree = ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.discSymFinThree`. -/
@[simp, grind =] theorem discSymFinThree_adj (u v : Fin 3) :
    discSymFinThree.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

private lemma not_isDirectedPathFromTo_discSymFinThree_zero {v : Fin 3} (hv : v ≠ 0)
    (P : List (Fin 3)) : ¬ discSymFinThree.IsDirectedPathFromTo P 0 v := by
  intro hP
  cases P with
  | nil => exact hP.isDirectedPath.ne_nil rfl
  | cons x t =>
    have hx : x = 0 := by simpa using hP.head?_eq
    subst hx
    cases t with
    | nil =>
      have hv0 : v = 0 := (by simpa using hP.getLast?_eq : (0 : Fin 3) = v).symm
      exact hv hv0
    | cons y t' =>
      have h0y : discSymFinThree.Adj 0 y :=
        (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
      simp at h0y

/-- In `discSymFinThree`, the unreachable vertices `1` and `2` mutually dominate each other from
`0`. -/
theorem dominates_discSymFinThree_one_two_and_two_one :
    Dominates discSymFinThree 0 1 2 ∧ Dominates discSymFinThree 0 2 1 :=
  ⟨fun P hP ↦ (not_isDirectedPathFromTo_discSymFinThree_zero (by decide) P hP).elim,
    fun P hP ↦ (not_isDirectedPathFromTo_discSymFinThree_zero (by decide) P hP).elim⟩

/-- Because unreachable vertices mutually dominate each other, `Dominates discSymFinThree 0` is
not a partial order on `Fin 3`. -/
theorem not_isPartialOrder_dominates_discSymFinThree :
    ¬ IsPartialOrder (Fin 3) (Dominates discSymFinThree 0) := by
  intro hpo
  have h12 : (1 : Fin 3) = 2 :=
    hpo.antisymm 1 2 dominates_discSymFinThree_one_two_and_two_one.1
      dominates_discSymFinThree_one_two_and_two_one.2
  exact absurd h12 (by decide)

end Witnesses

end PaperLib.Digraph
