module

public import PaperLib.Combinatorics.Digraph.DominatorTree.Basic

/-!
# $s$-$t$ Graphs, Converse Dominance Duality, and Interval Order Reversal

This module extends `PaperLib.Combinatorics.Digraph.DominatorTree.Basic` with the theory of $s$-$t$
graphs, converse dominance rooted at the sink $t$, $s$-$t$ immediate-dominance duality, and
order-reversal duality on open dominator intervals (in arbitrary and finite directed graphs,
permitting directed cycles and self-loops):

1. **$s$-$t$ graphs and $t$-dominance on arbitrary vertex types (`PaperLib.Digraph.IsSTGraph`,
   `PaperLib.Digraph.tDominates`, `PaperLib.Digraph.tStrictDominates`)**:
   the standing $s$-$t$ graph predicate (`s ≠ t`, unique source `s`, unique sink `t`, and global
   reachability from `s` and to `t`), converse invariance
   (`PaperLib.Digraph.isSTGraph_reverse_iff`), isomorphism transport
   (`PaperLib.Digraph.Iso.isSTGraph_iff`), path and walk characterizations of $t$-dominance
   (`PaperLib.Digraph.tDominates_iff_forall_isDirectedPathFromTo`,
   `PaperLib.Digraph.tDominates_iff_forall_arrowWalk`), order properties, and sink/source
   exclusions.
2. **Open-interval order-reversal duality (`PaperLib.Digraph.IsSTGraph.openDomInterval_s_eq_t`,
   `PaperLib.Digraph.IsSTGraph.strictDominates_iff_tStrictDominates_on_interval`)**:
   for `u, w` with `StrictDominates G s u w` and `tStrictDominates G t w u`, the open intervals
   `{x | u ≺_s x ≺_s w}` and `{x | w ≺_t x ≺_t u}` coincide and carry reverse linear orders.
3. **Finite $t$-dominator trees, extensions, and $s$-$t$ duality (`PaperLib.Digraph.tidom`,
   `PaperLib.Digraph.tdom`, `PaperLib.Digraph.tDomTree`, `PaperLib.Digraph.tdomPath`,
   `PaperLib.Digraph.tdomDepth`, `PaperLib.Digraph.domExt`)**:
   dual APIs under `G.reverse`, the $s$-$t$ immediate-dominance relation
   (`PaperLib.Digraph.IsSTGraph.st_dom_immediate_relation`), coincidence of unique $u$-$w$ paths in
   `domTree G s` and `tDomTree G t`, and extension equality `domExt G s t u = domExt G s t w`.
4. **Cyclic $s$-$t$ graph witness on `Fin 5` (`PaperLib.Digraph.cyclicUnivocalFinFive`)**:
   a non-DAG cyclic $s$-$t$ graph witnessing `IsSTGraph`, `st_dom_immediate_relation`, and
   `domExt` equality across a non-unitig univocal path.

## Main definitions

- `PaperLib.Digraph.IsSTGraph`, `PaperLib.Digraph.tDominates`, `PaperLib.Digraph.tStrictDominates`
- `PaperLib.Digraph.tidom`, `PaperLib.Digraph.tdom`, `PaperLib.Digraph.tDomTree`,
  `PaperLib.Digraph.tdomPath`, `PaperLib.Digraph.tdomDepth`, `PaperLib.Digraph.domExt`
- `PaperLib.Digraph.cyclicUnivocalFinFive`

## Main results

- `PaperLib.Digraph.isSTGraph_iff`, `PaperLib.Digraph.isSTGraph_reverse_iff`,
  `PaperLib.Digraph.Iso.isSTGraph_iff`,
  `PaperLib.Digraph.tDominates_iff_forall_isDirectedPathFromTo`,
  `PaperLib.Digraph.tDominates_iff_forall_arrowWalk`,
  `PaperLib.Digraph.tDominates.eq_of_tDominates`,
  `PaperLib.Digraph.tDominates.comparable_left`
- `PaperLib.Digraph.IsSTGraph.openDomInterval_s_eq_t`,
  `PaperLib.Digraph.IsSTGraph.strictDominates_iff_tStrictDominates_on_interval`,
  `PaperLib.Digraph.IsSTGraph.dominates_iff_tDominates_on_interval`
- `PaperLib.Digraph.domExt_reverse`, `PaperLib.Digraph.mem_domExt_iff`,
  `PaperLib.Digraph.IsSTGraph.st_dom_immediate_relation`,
  `PaperLib.Digraph.IsSTGraph.tDominates_tdom_of_le_domDepth`,
  `PaperLib.Digraph.IsSTGraph.domTree_arrowWalk_vertices_eq_tDomTree`,
  `PaperLib.Digraph.IsSTGraph.domExt_eq_of_strictDominates_tStrictDominates`
- `PaperLib.Digraph.isSTGraph_cyclicUnivocalFinFive`,
  `PaperLib.Digraph.domExt_cyclicUnivocalFinFive_one_eq_two`

## References

- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, CRC Press, 2015,
  doi:10.1201/b19731.
- R. Diestel, *Graph Theory*, Springer, 2017, doi:10.1007/978-3-662-53622-3.
- P. Rosenstiehl and R. E. Tarjan, *Rectilinear planar layouts and bipolar orientations of planar
  graphs*, Discrete & Computational Geometry 1(4) (1986), 343–353, doi:10.1007/bf02187706.
- H. de Fraysseix, P. Ossona de Mendez, and P. Rosenstiehl, *Bipolar orientations revisited*,
  Discrete Applied Mathematics 56(2–3) (1995), 157–179, doi:10.1016/0166-218x(94)00085-r.
- H. Perfect, *Applications of Menger's graph theorem*, J. Math. Anal. Appl. 22(1) (1968),
  96–111, doi:10.1016/0022-247x(68)90163-7.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph Function Relation

/-! ### Section 1: $s$-$t$ Graphs and $t$-Dominance on Arbitrary Vertex Types -/

section STGraph
variable {V : Type*}

private lemma arrowWalk_isDirectedPathFromTo_st {D : _root_.Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    D.IsDirectedPathFromTo p.vertices u v :=
  ⟨⟨@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p, (TauCeti.ArrowWalk.isPath_def p).mp hp,
      D.isChain_vertices p⟩,
    @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u v p, TauCeti.ArrowWalk.vertices_getLast? p⟩

private lemma exists_isPath_vertices_subset_st {Q : V → V → Type*} {u v : V}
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

/-- An `$s$-$t$ graph` is a digraph `G` with distinct vertices `s ≠ t` such that `s` is the unique
source, `t` is the unique sink, and every vertex is reachable from `s` and reaches `t`. -/
@[expose] def IsSTGraph (G : _root_.Digraph V) (s t : V) : Prop :=
  s ≠ t ∧
    G.IsSource s ∧ (∀ x : V, G.IsSource x → x = s) ∧
    G.IsSink t ∧ (∀ x : V, G.IsSink x → x = t) ∧
    (∀ v : V, Relation.ReflTransGen G.Adj s v) ∧
    (∀ v : V, Relation.ReflTransGen G.Adj v t)

/-- Definitional unfolding of `PaperLib.Digraph.IsSTGraph`. -/
lemma isSTGraph_def (G : _root_.Digraph V) (s t : V) :
    IsSTGraph G s t =
      (s ≠ t ∧
        G.IsSource s ∧ (∀ x : V, G.IsSource x → x = s) ∧
        G.IsSink t ∧ (∀ x : V, G.IsSink x → x = t) ∧
        (∀ v : V, Relation.ReflTransGen G.Adj s v) ∧
        (∀ v : V, Relation.ReflTransGen G.Adj v t)) := rfl

/-- Characterization of `PaperLib.Digraph.IsSTGraph`. -/
@[grind =] theorem isSTGraph_iff {G : _root_.Digraph V} {s t : V} :
    IsSTGraph G s t ↔
      s ≠ t ∧
        G.IsSource s ∧ (∀ x : V, G.IsSource x → x = s) ∧
        G.IsSink t ∧ (∀ x : V, G.IsSink x → x = t) ∧
        (∀ v : V, Relation.ReflTransGen G.Adj s v) ∧
        (∀ v : V, Relation.ReflTransGen G.Adj v t) := .rfl

namespace IsSTGraph

theorem ne {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) : s ≠ t := h.1

theorem isSource {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) : G.IsSource s := h.2.1

theorem eq_source_of_isSource {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) {x : V}
    (hx : G.IsSource x) : x = s := h.2.2.1 x hx

theorem isSink {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) : G.IsSink t := h.2.2.2.1

theorem eq_sink_of_isSink {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) {x : V}
    (hx : G.IsSink x) : x = t := h.2.2.2.2.1 x hx

theorem reachable_from_source {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) (v : V) :
    Relation.ReflTransGen G.Adj s v := h.2.2.2.2.2.1 v

theorem reachable_to_sink {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) (v : V) :
    Relation.ReflTransGen G.Adj v t := h.2.2.2.2.2.2 v

end IsSTGraph

/-- Converse duality for `$s$-$t$ graphs`: `(G.reverse, t, s)` is an `$s$-$t$ graph` if and only if
`(G, s, t)` is. -/
@[simp] theorem isSTGraph_reverse_iff {G : _root_.Digraph V} {s t : V} :
    IsSTGraph G.reverse t s ↔ IsSTGraph G s t := by
  simp only [isSTGraph_iff, ne_comm, isSource_reverse_iff, isSink_reverse_iff,
    reflTransGen_reverse_iff]
  tauto

/-- Reversing an `$s$-$t$ graph` swaps `s` and `t`. -/
theorem IsSTGraph.reverse {G : _root_.Digraph V} {s t : V} (h : IsSTGraph G s t) :
    IsSTGraph G.reverse t s :=
  isSTGraph_reverse_iff.mpr h

private lemma iso_reflTransGen_iff {W : Type*} {G : _root_.Digraph V} {H : _root_.Digraph W}
    (φ : _root_.Digraph.Iso G H) {u v : V} :
    Relation.ReflTransGen H.Adj (φ u) (φ v) ↔ Relation.ReflTransGen G.Adj u v := by
  constructor
  · intro h
    have hmap : ∀ {x y : W}, Relation.ReflTransGen H.Adj x y →
        Relation.ReflTransGen G.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa using hmap h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms preserve and reflect `$s$-$t$ graphs`. -/
theorem Iso.isSTGraph_iff {W : Type*} {G : _root_.Digraph V} {H : _root_.Digraph W}
    (φ : _root_.Digraph.Iso G H) {s t : V} : IsSTGraph H (φ s) (φ t) ↔ IsSTGraph G s t := by
  rw [PaperLib.Digraph.isSTGraph_iff, PaperLib.Digraph.isSTGraph_iff]
  constructor
  · rintro ⟨hne, hsrc, hsrc_u, hsnk, hsnk_u, hs_reach, ht_reach⟩
    refine ⟨mt (fun h ↦ congrArg φ h) hne, (φ.isSource_iff).mp hsrc,
      fun x hx ↦ φ.injective (hsrc_u (φ x) ((φ.isSource_iff).mpr hx)),
      (φ.isSink_iff).mp hsnk,
      fun x hx ↦ φ.injective (hsnk_u (φ x) ((φ.isSink_iff).mpr hx)),
      fun v ↦ (iso_reflTransGen_iff φ).mp (hs_reach (φ v)),
      fun v ↦ (iso_reflTransGen_iff φ).mp (ht_reach (φ v))⟩
  · rintro ⟨hne, hsrc, hsrc_u, hsnk, hsnk_u, hs_reach, ht_reach⟩
    refine ⟨φ.injective.ne hne, (φ.isSource_iff).mpr hsrc, fun y hy ↦ ?_,
      (φ.isSink_iff).mpr hsnk, fun y hy ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := φ.surjective y
      exact congrArg φ (hsrc_u x ((φ.isSource_iff).mp hy))
    · obtain ⟨x, rfl⟩ := φ.surjective y
      exact congrArg φ (hsnk_u x ((φ.isSink_iff).mp hy))
    · obtain ⟨v, rfl⟩ := φ.surjective w
      exact (iso_reflTransGen_iff φ).mpr (hs_reach v)
    · obtain ⟨v, rfl⟩ := φ.surjective w
      exact (iso_reflTransGen_iff φ).mpr (ht_reach v)

/-- Simple directed paths reverse under `G ↦ G.reverse`. -/
theorem isDirectedPathFromTo_reverse_iff {G : _root_.Digraph V} {P : List V} {u v : V} :
    G.reverse.IsDirectedPathFromTo P u v ↔ G.IsDirectedPathFromTo P.reverse v u := by
  simp only [isDirectedPathFromTo_iff, isDirectedPath_iff, ne_eq, List.reverse_eq_nil_iff,
    List.nodup_reverse, List.isChain_reverse, List.head?_reverse, List.getLast?_reverse]
  tauto

/-- Vertex `u` `$t$-dominates` `v` from sink `t` in `G` if `u` dominates `v` from `t` in the
converse digraph `G.reverse` (equivalently, every simple `v`-`t` path visits `u`). -/
@[expose] def tDominates (G : _root_.Digraph V) (t u v : V) : Prop :=
  Dominates G.reverse t u v

/-- Definitional unfolding of `PaperLib.Digraph.tDominates`. -/
lemma tDominates_def (G : _root_.Digraph V) (t u v : V) :
    tDominates G t u v = Dominates G.reverse t u v := rfl

/-- Characterization of `PaperLib.Digraph.tDominates` via dominance in `G.reverse`. -/
theorem tDominates_iff {G : _root_.Digraph V} {t u v : V} :
    tDominates G t u v ↔ Dominates G.reverse t u v := .rfl

/-- Vertex `u` strictly `$t$-dominates` `v` from sink `t` in `G` if `u` `$t$-dominates` `v` and
`u ≠ v`. -/
@[expose] def tStrictDominates (G : _root_.Digraph V) (t u v : V) : Prop :=
  StrictDominates G.reverse t u v

/-- Definitional unfolding of `PaperLib.Digraph.tStrictDominates`. -/
lemma tStrictDominates_def (G : _root_.Digraph V) (t u v : V) :
    tStrictDominates G t u v = StrictDominates G.reverse t u v := rfl

/-- Characterization of `PaperLib.Digraph.tStrictDominates`. -/
@[grind =] theorem tStrictDominates_iff {G : _root_.Digraph V} {t u v : V} :
    tStrictDominates G t u v ↔ tDominates G t u v ∧ u ≠ v := .rfl

/-- Dominance in `G.reverse` equals `$t$-dominance` in `G`. -/
theorem dominates_reverse_iff {G : _root_.Digraph V} {t u v : V} :
    Dominates G.reverse t u v ↔ tDominates G t u v := .rfl

/-- `$t$-dominance` in `G.reverse` equals dominance in `G`. -/
theorem tDominates_reverse_iff {G : _root_.Digraph V} {s u v : V} :
    tDominates G.reverse s u v ↔ Dominates G s u v := .rfl

/-- Strict dominance in `G.reverse` equals strict `$t$-dominance` in `G`. -/
theorem strictDominates_reverse_iff {G : _root_.Digraph V} {t u v : V} :
    StrictDominates G.reverse t u v ↔ tStrictDominates G t u v := .rfl

/-- Strict `$t$-dominance` in `G.reverse` equals strict dominance in `G`. -/
theorem tStrictDominates_reverse_iff {G : _root_.Digraph V} {s u v : V} :
    tStrictDominates G.reverse s u v ↔ StrictDominates G s u v := .rfl

/-- Every vertex `$t$-dominates` itself. -/
@[simp] theorem tDominates_self (G : _root_.Digraph V) (t v : V) : tDominates G t v v :=
  dominates_self G.reverse t v

/-- The sink `t` `$t$-dominates` every vertex `v`. -/
@[simp] theorem tDominates_sink (G : _root_.Digraph V) (t v : V) : tDominates G t t v :=
  dominates_root G.reverse t v

/-- Vertex `u` `$t$-dominates` `v` from `t` if and only if every simple directed path from `v` to
`t` in `G` visits `u`. -/
theorem tDominates_iff_forall_isDirectedPathFromTo {G : _root_.Digraph V} {t u v : V} :
    tDominates G t u v ↔ ∀ P : List V, G.IsDirectedPathFromTo P v t → u ∈ P := by
  rw [tDominates_iff, dominates_iff]
  constructor
  · intro h P hP
    have hmem := h P.reverse (isDirectedPathFromTo_reverse_iff.mpr (by simpa using hP))
    simpa using hmem
  · intro h P hP
    have hmem := h P.reverse (isDirectedPathFromTo_reverse_iff.mp hP)
    simpa using hmem

/-- Reversing an `ArrowWalk` along `G.reverse.AdjHom` into an `ArrowWalk` along `G.AdjHom`. -/
private noncomputable def arrowWalkOfReverse {G : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.reverse.AdjHom u v) : TauCeti.ArrowWalk G.AdjHom v u :=
  (G.arrowWalkEquiv v u).symm
    ⟨p.vertices.reverse,
      List.isChain_reverse.mpr ((G.reverse.isChain_vertices p).imp fun _ _ h ↦ h),
      by simp [TauCeti.ArrowWalk.vertices_getLast?],
      by simp [@Quiver.Path.vertices_head? V ⟨G.reverse.AdjHom⟩ u v p]⟩

private lemma vertices_arrowWalkOfReverse {G : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.reverse.AdjHom u v) :
    (arrowWalkOfReverse p).vertices = p.vertices.reverse :=
  vertices_arrowWalkEquiv_symm_apply _

private noncomputable def arrowWalkToReverse {G : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) : TauCeti.ArrowWalk G.reverse.AdjHom v u :=
  (G.reverse.arrowWalkEquiv v u).symm
    ⟨p.vertices.reverse, List.isChain_reverse.mpr ((G.isChain_vertices p).imp fun _ _ h ↦ h),
      by simp [TauCeti.ArrowWalk.vertices_getLast?],
      by simp [@Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ u v p]⟩

private lemma vertices_arrowWalkToReverse {G : _root_.Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    (arrowWalkToReverse p).vertices = p.vertices.reverse :=
  vertices_arrowWalkEquiv_symm_apply _

/-- Vertex `u` `$t$-dominates` `v` from `t` if and only if `u` appears on every directed walk from
`v` to `t` in `G`. -/
theorem tDominates_iff_forall_arrowWalk {G : _root_.Digraph V} {t u v : V} :
    tDominates G t u v ↔ ∀ p : TauCeti.ArrowWalk G.AdjHom v t, u ∈ p.vertices := by
  rw [tDominates_iff, dominates_iff_forall_arrowWalk]
  constructor
  · intro h p
    have hmem := h (arrowWalkToReverse p)
    rwa [vertices_arrowWalkToReverse, List.mem_reverse] at hmem
  · intro h p
    have hmem := h (arrowWalkOfReverse p)
    rwa [vertices_arrowWalkOfReverse, List.mem_reverse] at hmem

/-- Non-`$t$-dominance` witnessed by a directed walk from `v` to `t` avoiding `u`. -/
theorem not_tDominates_iff_exists_arrowWalk {G : _root_.Digraph V} {t u v : V} :
    ¬ tDominates G t u v ↔ ∃ p : TauCeti.ArrowWalk G.AdjHom v t, u ∉ p.vertices := by
  simp [tDominates_iff_forall_arrowWalk]

/-- Unconditional transitivity of `$t$-dominance`. -/
theorem tDominates.trans {G : _root_.Digraph V} {t u v w : V} (huv : tDominates G t u v)
    (hvw : tDominates G t v w) : tDominates G t u w :=
  Dominates.trans huv hvw

/-- If `u` `$t$-dominates` `v` and `v` reaches `t`, then `u` reaches `t` and `v` reaches `u`. -/
theorem tDominates.reflTransGen_of_reflTransGen {G : _root_.Digraph V} {t u v : V}
    (huv : tDominates G t u v) (hvt : Relation.ReflTransGen G.Adj v t) :
    Relation.ReflTransGen G.Adj u t ∧ Relation.ReflTransGen G.Adj v u := by
  have h := Dominates.reflTransGen_of_reflTransGen huv (reflTransGen_reverse_iff.mpr hvt)
  exact ⟨reflTransGen_reverse_iff.mp h.1, reflTransGen_reverse_iff.mp h.2⟩

/-- `$t$-dominance` is antisymmetric on vertices reaching `t`. -/
theorem tDominates.eq_of_tDominates {G : _root_.Digraph V} {t u v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) (huv : tDominates G t u v)
    (hvu : tDominates G t v u) : u = v :=
  Dominates.eq_of_dominates (reflTransGen_reverse_iff.mpr hvt) huv hvu

/-- Transitivity of strict `$t$-dominance` when the target reaches `t`. -/
theorem tStrictDominates.trans {G : _root_.Digraph V} {t u v w : V}
    (hwt : Relation.ReflTransGen G.Adj w t) (huv : tStrictDominates G t u v)
    (hvw : tStrictDominates G t v w) : tStrictDominates G t u w :=
  StrictDominates.trans (reflTransGen_reverse_iff.mpr hwt) huv hvw

/-- Comparability of `$t$-dominators` of any vertex reaching `t`. -/
theorem tDominates.comparable_left {G : _root_.Digraph V} {t u v w : V}
    (hwt : Relation.ReflTransGen G.Adj w t) (huw : tDominates G t u w)
    (hvw : tDominates G t v w) : tDominates G t u v ∨ tDominates G t v u :=
  Dominates.comparable_left (reflTransGen_reverse_iff.mpr hwt) huw hvw

/-- When every vertex reaches `t`, `tDominates G t` is a partial order on `V`. -/
theorem isPartialOrder_tDominates {G : _root_.Digraph V} {t : V}
    (hreach : ∀ v : V, Relation.ReflTransGen G.Adj v t) :
    IsPartialOrder V (tDominates G t) :=
  isPartialOrder_dominates fun v ↦ reflTransGen_reverse_iff.mpr (hreach v)

/-- When every vertex reaches `t`, `tStrictDominates G t` is a strict partial order on `V`. -/
theorem isStrictOrder_tStrictDominates {G : _root_.Digraph V} {t : V}
    (hreach : ∀ v : V, Relation.ReflTransGen G.Adj v t) :
    IsStrictOrder V (tStrictDominates G t) :=
  isStrictOrder_strictDominates fun v ↦ reflTransGen_reverse_iff.mpr (hreach v)

/-- Dual between-interval path avoidance for `$t$-dominance`: if `w` reaches `t`, `u` strictly
`$t$-dominates` `w`, and `x ∉ {u, w}` is not strictly `$t$-between` `w` and `u`, then some simple
directed path from `w` to `u` in `G` avoids `x`. -/
theorem exists_isDirectedPathFromTo_avoiding_of_tStrictDominates {G : _root_.Digraph V}
    {t u w x : V} (hwt : Relation.ReflTransGen G.Adj w t) (huw : tStrictDominates G t u w)
    (hxu : x ≠ u) (hxw : x ≠ w)
    (hnot : ¬ (tStrictDominates G t u x ∧ tStrictDominates G t x w)) :
    ∃ Q : List V, G.IsDirectedPathFromTo Q w u ∧ x ∉ Q := by
  obtain ⟨Q, hQ, hxQ⟩ := exists_isDirectedPathFromTo_avoiding_of_strictDominates
    (reflTransGen_reverse_iff.mpr hwt) huw hxu hxw hnot
  exact ⟨Q.reverse, isDirectedPathFromTo_reverse_iff.mp (by simpa using hQ),
    by simpa using hxQ⟩

/-- In an `$s$-$t$ graph`, the sink `t` never strictly `$s$-dominates` any vertex `v`. -/
theorem IsSTGraph.not_strictDominates_sink {G : _root_.Digraph V} {s t : V} (hG : IsSTGraph G s t)
    (v : V) : ¬ StrictDominates G s t v := by
  rintro ⟨htv, htv_ne⟩
  obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hG.reachable_from_source v)
  obtain ⟨p, -, -⟩ := exists_isPath_vertices_subset_st p0
  obtain ⟨_, p₂, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s v p t
    (dominates_iff_forall_arrowWalk.mp htv p)
  change TauCeti.ArrowWalk G.AdjHom t v at p₂
  cases p₂ with
  | nil => exact htv_ne rfl
  | @cons w _ q e =>
    have hreach : Relation.TransGen G.Adj t v :=
      Relation.TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩) e.down
    obtain ⟨y, hty, -⟩ := Relation.TransGen.head'_iff.mp hreach
    exact hG.isSink y hty

/-- Every strict `$s$-dominator` in an `$s$-$t$ graph` is distinct from `t`. -/
theorem IsSTGraph.ne_sink_of_strictDominates {G : _root_.Digraph V} {s t u v : V}
    (hG : IsSTGraph G s t) (huv : StrictDominates G s u v) : u ≠ t :=
  fun h ↦ hG.not_strictDominates_sink v (h ▸ huv)

/-- In an `$s$-$t$ graph`, the source `s` never strictly `$t$-dominates` any vertex `v`. -/
theorem IsSTGraph.not_tStrictDominates_source {G : _root_.Digraph V} {s t : V}
    (hG : IsSTGraph G s t) (v : V) : ¬ tStrictDominates G t s v :=
  hG.reverse.not_strictDominates_sink v

/-- Every strict `$t$-dominator` in an `$s$-$t$ graph` is distinct from `s`. -/
theorem IsSTGraph.ne_source_of_tStrictDominates {G : _root_.Digraph V} {s t u v : V}
    (hG : IsSTGraph G s t) (huv : tStrictDominates G t u v) : u ≠ s :=
  hG.reverse.ne_sink_of_strictDominates huv

end STGraph

/-! ### Section 2: Open-Interval Order-Reversal Duality on Arbitrary Vertex Types -/

section IntervalDuality
variable {V : Type*}

private lemma arrowWalk_vertices_subset_comp_right {Q : V → V → Type*} {u v w : V}
    (p₁ : TauCeti.ArrowWalk Q u v) (p₂ : TauCeti.ArrowWalk Q v w) :
    p₂.vertices ⊆ (p₁.comp p₂).vertices := by
  intro x hx
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  exact .inr hx

private lemma arrowWalk_vertices_subset_comp_left_st {Q : V → V → Type*} {u v w : V}
    (p₁ : TauCeti.ArrowWalk Q u v) (p₂ : TauCeti.ArrowWalk Q v w) :
    p₁.vertices ⊆ (p₁.comp p₂).vertices := by
  intro x hx
  have hdrop : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v p₁
  rw [← hdrop, List.mem_append, List.mem_singleton] at hx
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p₂)

/-- One inclusion of open-interval duality: if `u ≺_s x ≺_s w` and `w ≺_t u` in an `$s$-$t$ graph`,
then `x` lies strictly `$t$-between` `w` and `u`. -/
theorem IsSTGraph.tStrictDominates_of_strictDominates_between {G : _root_.Digraph V} {s t u w x : V}
    (hG : IsSTGraph G s t) (hwu : tStrictDominates G t w u)
    (hux : StrictDominates G s u x) (hxw : StrictDominates G s x w) :
    tStrictDominates G t w x ∧ tStrictDominates G t x u := by
  have hx_ne_u : x ≠ u := hux.2.symm
  have hx_ne_w : x ≠ w := hxw.2
  have hxu_not : ¬ Dominates G s x u := fun hxu ↦
    hx_ne_u (hux.1.eq_of_dominates (hG.reachable_from_source x) hxu).symm
  obtain ⟨p₀, hx_not_p0⟩ := not_dominates_iff_exists_arrowWalk.mp hxu_not
  have htxu : tDominates G t x u := by
    rw [tDominates_iff_forall_arrowWalk]
    intro q
    by_contra hx_not_q
    obtain ⟨q₁, q₂, hq_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ u t q w
      (tDominates_iff_forall_arrowWalk.mp hwu.1 q)
    change TauCeti.ArrowWalk G.AdjHom u w at q₁
    have hx_not_q1 : x ∉ q₁.vertices := fun hx1 ↦ hx_not_q <| by
      rw [hq_eq]
      exact arrowWalk_vertices_subset_comp_left_st q₁ q₂ hx1
    have hx_in : x ∈ (p₀.comp q₁).vertices :=
      dominates_iff_forall_arrowWalk.mp hxw.1 (p₀.comp q₁)
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hx_in
    exact hx_in.elim (fun h ↦ hx_not_p0 (List.dropLast_subset _ h)) hx_not_q1
  have htwx : tDominates G t w x := by
    rw [tDominates_iff_forall_arrowWalk]
    intro r_walk
    by_contra hw_not_r
    obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hG.reachable_from_source w)
    obtain ⟨p', hp', -⟩ := p0.exists_isPath_arrows_subset
    have hp_path : p'.IsPath := hp'
    obtain ⟨p₁, p₂, hp_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s w p' x
      (dominates_iff_forall_arrowWalk.mp hxw.1 p')
    change TauCeti.ArrowWalk G.AdjHom s x at p₁
    change TauCeti.ArrowWalk G.AdjHom x w at p₂
    have hp_nd : (p₁.vertices.dropLast ++ p₂.vertices).Nodup := by
      have h : p'.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p').mp hp_path
      have hveq : p'.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
        rw [hp_eq]; exact @Quiver.Path.vertices_comp V ⟨G.AdjHom⟩ _ _ _ p₁ p₂
      rwa [hveq] at h
    have hw_not_p1 : w ∉ p₁.vertices := by
      have hdrop : p₁.vertices.dropLast ++ [x] = p₁.vertices :=
        @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ s x p₁
      rw [← hdrop, List.mem_append, List.mem_singleton]
      rintro (hw_drop | rfl)
      · exact (List.nodup_append.mp hp_nd).2.2 w hw_drop w
          (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ x w p₂) rfl
      · exact hx_ne_w rfl
    obtain ⟨r₁, r₂, hr_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s x p₁ u
      (dominates_iff_forall_arrowWalk.mp hux.1 p₁)
    change TauCeti.ArrowWalk G.AdjHom u x at r₂
    have hw_not_r2 : w ∉ r₂.vertices := fun hw2 ↦ hw_not_p1 <| by
      rw [hr_eq]
      exact arrowWalk_vertices_subset_comp_right r₁ r₂ hw2
    have hw_in : w ∈ (r₂.comp r_walk).vertices :=
      tDominates_iff_forall_arrowWalk.mp hwu.1 (r₂.comp r_walk)
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hw_in
    exact hw_in.elim (fun h ↦ hw_not_r2 (List.dropLast_subset _ h)) hw_not_r
  exact ⟨⟨htwx, hx_ne_w.symm⟩, ⟨htxu, hx_ne_u⟩⟩

/-- **Open-interval equality**: whenever `u ≺_s w` and `w ≺_t u` in an `$s$-$t$ graph`, the open
`$s$-dominance` interval from `u` to `w` equals the open `$t$-dominance` interval from `w` to `u`.
-/
theorem IsSTGraph.openDomInterval_s_eq_t {G : _root_.Digraph V} {s t u w : V} (hG : IsSTGraph G s t)
    (huw : StrictDominates G s u w) (hwu : tStrictDominates G t w u) :
    {x : V | StrictDominates G s u x ∧ StrictDominates G s x w} =
      {x : V | tStrictDominates G t w x ∧ tStrictDominates G t x u} := by
  ext x
  constructor
  · rintro ⟨hux, hxw⟩
    exact hG.tStrictDominates_of_strictDominates_between hwu hux hxw
  · rintro ⟨hwx, hxu⟩
    have hdual := hG.reverse.tStrictDominates_of_strictDominates_between
      (tStrictDominates_reverse_iff.mpr huw) (strictDominates_reverse_iff.mpr hwx)
      (strictDominates_reverse_iff.mpr hxu)
    exact ⟨tStrictDominates_reverse_iff.mp hdual.1, tStrictDominates_reverse_iff.mp hdual.2⟩

/-- **Order-reversal duality on the closed interval**: on `I ∪ {u, w}` where `u ≺_s w` and
`w ≺_t u`, strict `$s$-dominance` and strict `$t$-dominance` are mutual reverses. -/
theorem IsSTGraph.strictDominates_iff_tStrictDominates_on_interval {G : _root_.Digraph V}
    {s t u w x y : V} (hG : IsSTGraph G s t) (huw : StrictDominates G s u w)
    (hwu : tStrictDominates G t w u)
    (hx : x = u ∨ x = w ∨ (StrictDominates G s u x ∧ StrictDominates G s x w))
    (hy : y = u ∨ y = w ∨ (StrictDominates G s u y ∧ StrictDominates G s y w)) :
    StrictDominates G s x y ↔ tStrictDominates G t y x := by
  have hfwd : ∀ (H : _root_.Digraph V) (a b p q c d : V),
      IsSTGraph H a b → StrictDominates H a p q → tStrictDominates H b q p →
      (c = p ∨ c = q ∨ (StrictDominates H a p c ∧ StrictDominates H a c q)) →
      (d = p ∨ d = q ∨ (StrictDominates H a p d ∧ StrictDominates H a d q)) →
      StrictDominates H a c d → tStrictDominates H b d c := by
    intro H a b p q c d hH hpq hqp hc hd hcd
    rcases hc with hcp | hcq | ⟨hpc, hcq⟩
    · rcases hd with hdp | hdq | ⟨_, hdq⟩
      · exact (hcd.2 (hcp.trans hdp.symm)).elim
      · exact hcp ▸ hdq ▸ hqp
      · exact hcp ▸ (hH.tStrictDominates_of_strictDominates_between hqp (hcp ▸ hcd) hdq).2
    · rcases hd with hdp | hdq | ⟨_, hdq⟩
      · exact (hpq.2 (hpq.1.eq_of_dominates (hH.reachable_from_source q)
          (hcq ▸ hdp ▸ hcd.1))).elim
      · exact (hcd.2 (hcq.trans hdq.symm)).elim
      · exact (hdq.2 (hdq.1.eq_of_dominates (hH.reachable_from_source q)
          (hcq ▸ hcd.1))).elim
    · rcases hd with hdp | hdq | ⟨_, hdq⟩
      · exact (hpc.2 (hpc.1.eq_of_dominates (hH.reachable_from_source c) (hdp ▸ hcd.1))).elim
      · exact hdq ▸ (hH.tStrictDominates_of_strictDominates_between hqp hpc hcq).1
      · have hqc := (hH.tStrictDominates_of_strictDominates_between hqp hpc hcq).1
        exact (hH.tStrictDominates_of_strictDominates_between hqc hcd hdq).2
  refine ⟨hfwd G s t u w x y hG huw hwu hx hy, ?_⟩
  intro hyx
  have hx' : x = w ∨ x = u ∨ (tStrictDominates G t w x ∧ tStrictDominates G t x u) := by
    rcases hx with rfl | rfl | ⟨hux, hxw⟩
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (hG.tStrictDominates_of_strictDominates_between hwu hux hxw))
  have hy' : y = w ∨ y = u ∨ (tStrictDominates G t w y ∧ tStrictDominates G t y u) := by
    rcases hy with rfl | rfl | ⟨huy, hyw⟩
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (hG.tStrictDominates_of_strictDominates_between hwu huy hyw))
  exact tStrictDominates_reverse_iff.mp <|
    hfwd G.reverse t s w u y x hG.reverse
      (strictDominates_reverse_iff.mpr hwu) (tStrictDominates_reverse_iff.mpr huw) hy' hx' hyx

/-- Order-reversal duality for non-strict dominance on `I ∪ {u, w}`. -/
theorem IsSTGraph.dominates_iff_tDominates_on_interval {G : _root_.Digraph V} {s t u w x y : V}
    (hG : IsSTGraph G s t) (huw : StrictDominates G s u w) (hwu : tStrictDominates G t w u)
    (hx : x = u ∨ x = w ∨ (StrictDominates G s u x ∧ StrictDominates G s x w))
    (hy : y = u ∨ y = w ∨ (StrictDominates G s u y ∧ StrictDominates G s y w)) :
    Dominates G s x y ↔ tDominates G t y x := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simpa [strictDominates_iff, tStrictDominates_iff, hxy, Ne.symm hxy] using
      hG.strictDominates_iff_tStrictDominates_on_interval huw hwu hx hy

end IntervalDuality

/-! ### Section 3: Finite $t$-Dominator Trees, Extensions, and $s$-$t$ Duality -/

section FiniteDuality
variable {V : Type*} [Finite V]

/-- The immediate `$t$-dominator` of `v` in `G` with respect to sink `t`, defined as
`idom G.reverse t v`. -/
@[expose] noncomputable def tidom (G : _root_.Digraph V) (t v : V) : V :=
  idom G.reverse t v

lemma tidom_def (G : _root_.Digraph V) (t v : V) : tidom G t v = idom G.reverse t v := rfl

@[simp] theorem tidom_self (G : _root_.Digraph V) (t : V) : tidom G t t = t :=
  idom_self G.reverse t

theorem tidom_of_not_reflTransGen {G : _root_.Digraph V} {t v : V}
    (h : ¬ Relation.ReflTransGen G.Adj v t) : tidom G t v = t :=
  idom_of_not_reflTransGen (mt reflTransGen_reverse_iff.mp h)

theorem tidom_strictDominates {G : _root_.Digraph V} {t v : V} (hne : v ≠ t)
    (hvt : Relation.ReflTransGen G.Adj v t) : tStrictDominates G t (tidom G t v) v :=
  idom_strictDominates hne (reflTransGen_reverse_iff.mpr hvt)

theorem tDominates_tidom {G : _root_.Digraph V} {t u v : V} (hne : v ≠ t)
    (hvt : Relation.ReflTransGen G.Adj v t) (hu : tStrictDominates G t u v) :
    tDominates G t u (tidom G t v) :=
  dominates_idom hne (reflTransGen_reverse_iff.mpr hvt) hu

theorem tidom_eq_iff {G : _root_.Digraph V} {t v m : V} (hne : v ≠ t)
    (hvt : Relation.ReflTransGen G.Adj v t) :
    tidom G t v = m ↔
      tStrictDominates G t m v ∧ ∀ u : V, tStrictDominates G t u v → tDominates G t u m :=
  idom_eq_iff hne (reflTransGen_reverse_iff.mpr hvt)

@[simp] theorem tidom_reverse (G : _root_.Digraph V) (r v : V) :
    tidom G.reverse r v = idom G r v := rfl

@[simp] theorem idom_reverse (G : _root_.Digraph V) (t v : V) :
    idom G.reverse t v = tidom G t v := rfl

/-- The `k`-th iterated immediate `$t$-dominator` `tdom G t v k = (tidom G t)^[k] v`. -/
@[expose] noncomputable def tdom (G : _root_.Digraph V) (t v : V) (k : ℕ) : V :=
  dom G.reverse t v k

lemma tdom_def (G : _root_.Digraph V) (t v : V) (k : ℕ) : tdom G t v k = dom G.reverse t v k := rfl

@[simp] theorem tdom_zero (G : _root_.Digraph V) (t v : V) : tdom G t v 0 = v := rfl

theorem tdom_one (G : _root_.Digraph V) (t v : V) : tdom G t v 1 = tidom G t v := rfl

theorem tdom_succ (G : _root_.Digraph V) (t v : V) (k : ℕ) :
    tdom G t v (k + 1) = tidom G t (tdom G t v k) :=
  dom_succ G.reverse t v k

theorem tdom_succ_right (G : _root_.Digraph V) (t v : V) (k : ℕ) :
    tdom G t v (k + 1) = tdom G t (tidom G t v) k :=
  dom_succ_right G.reverse t v k

@[simp] theorem tdom_sink (G : _root_.Digraph V) (t : V) (k : ℕ) : tdom G t t k = t :=
  dom_root G.reverse t k

theorem tDominates_tdom {G : _root_.Digraph V} {t v : V} (hvt : Relation.ReflTransGen G.Adj v t)
    (k : ℕ) : tDominates G t (tdom G t v k) v :=
  dominates_dom (reflTransGen_reverse_iff.mpr hvt) k

@[simp] theorem tdom_reverse (G : _root_.Digraph V) (r v : V) (k : ℕ) :
    tdom G.reverse r v k = dom G r v k := rfl

@[simp] theorem dom_reverse (G : _root_.Digraph V) (t v : V) (k : ℕ) :
    dom G.reverse t v k = tdom G t v k := rfl

/-- The `$t$-dominator tree` `tDomTree G t := (domTree G.reverse t).reverse`, whose arcs point
toward the sink `t` (`u → tidom G t u`). -/
@[expose] noncomputable def tDomTree (G : _root_.Digraph V) (t : V) : _root_.Digraph V :=
  (domTree G.reverse t).reverse

lemma tDomTree_def (G : _root_.Digraph V) (t : V) :
    tDomTree G t = (domTree G.reverse t).reverse := rfl

@[simp, grind =] theorem tDomTree_adj (G : _root_.Digraph V) (t u v : V) :
    (tDomTree G t).Adj u v ↔ u ≠ t ∧ Relation.ReflTransGen G.Adj u t ∧ v = tidom G t u := by
  simp only [tDomTree_def, reverse_adj, domTree_adj, reflTransGen_reverse_iff, tidom_def]

theorem tDomTree_adj_iff_of_reach {G : _root_.Digraph V} {t : V}
    (hreach : ∀ v : V, Relation.ReflTransGen G.Adj v t) (u v : V) :
    (tDomTree G t).Adj u v ↔ u ≠ t ∧ v = tidom G t u := by
  simp [hreach u]

@[simp] theorem domTree_reverse (G : _root_.Digraph V) (t : V) :
    domTree G.reverse t = (tDomTree G t).reverse := rfl

@[simp] theorem tDomTree_reverse (G : _root_.Digraph V) (s : V) :
    tDomTree G.reverse s = (domTree G s).reverse := rfl

theorem isStrictRootedInTree_tDomTree {G : _root_.Digraph V} {t : V}
    (hreach : ∀ v : V, Relation.ReflTransGen G.Adj v t) :
    (tDomTree G t).IsStrictRootedInTree t :=
  isStrictRootedInTree_reverse_domTree fun v ↦ reflTransGen_reverse_iff.mpr (hreach v)

theorem reflTransGen_tDomTree_iff {G : _root_.Digraph V} {t u v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) :
    Relation.ReflTransGen (tDomTree G t).Adj v u ↔ tDominates G t u v := by
  rw [tDomTree_def, reflTransGen_reverse_iff]
  exact reflTransGen_domTree_iff (reflTransGen_reverse_iff.mpr hvt)

theorem transGen_tDomTree_iff {G : _root_.Digraph V} {t u v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) :
    Relation.TransGen (tDomTree G t).Adj v u ↔ tStrictDominates G t u v := by
  rw [tDomTree_def, transGen_reverse_iff]
  exact transGen_domTree_iff (reflTransGen_reverse_iff.mpr hvt)

/-- Along every `$t$-dominator tree` arc `(u, v)`, any vertex `x ∉ {u, v}` admits a simple
directed path from `u` to `v` in `G` avoiding `x`. -/
theorem tDomTree_adj_avoiding {G : _root_.Digraph V} {t u v x : V} (huv : (tDomTree G t).Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : ∃ Q : List V, G.IsDirectedPathFromTo Q u v ∧ x ∉ Q := by
  obtain ⟨Q, hQ, hxQ⟩ := domTree_adj_avoiding (D := G.reverse) (r := t) huv hxv hxu
  exact ⟨Q.reverse, isDirectedPathFromTo_reverse_iff.mp hQ, by simpa using hxQ⟩

/-- The canonical `v`-to-`t` vertex list `tdomPath G t v := (domPath G.reverse t v).reverse` in
`tDomTree G t`. -/
@[expose] noncomputable def tdomPath (G : _root_.Digraph V) (t v : V) : List V :=
  (domPath G.reverse t v).reverse

lemma tdomPath_def (G : _root_.Digraph V) (t v : V) :
    tdomPath G t v = (domPath G.reverse t v).reverse := rfl

@[simp] theorem tdomPath_reverse (G : _root_.Digraph V) (s v : V) :
    (tdomPath G.reverse s v).reverse = domPath G s v := by
  simp [tdomPath_def]

theorem domPath_reverse (G : _root_.Digraph V) (t v : V) :
    (domPath G.reverse t v).reverse = tdomPath G t v := rfl

theorem isDirectedPathFromTo_tdomPath {G : _root_.Digraph V} {t v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) :
    (tDomTree G t).IsDirectedPathFromTo (tdomPath G t v) v t := by
  rw [tdomPath_def, tDomTree_def, isDirectedPathFromTo_reverse_iff, List.reverse_reverse]
  exact isDirectedPathFromTo_domPath (reflTransGen_reverse_iff.mpr hvt)

theorem mem_tdomPath_iff {G : _root_.Digraph V} {t u v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) : u ∈ tdomPath G t v ↔ tDominates G t u v := by
  rw [tdomPath_def, List.mem_reverse]
  exact mem_domPath_iff (reflTransGen_reverse_iff.mpr hvt)

theorem nodup_tdomPath (G : _root_.Digraph V) (t v : V) : (tdomPath G t v).Nodup :=
  List.nodup_reverse.mpr (nodup_domPath G.reverse t v)

@[simp] theorem tdomPath_sink (G : _root_.Digraph V) (t : V) : tdomPath G t t = [t] := by
  simp [tdomPath_def]

theorem tdomPath_of_tDomTree_adj {G : _root_.Digraph V} {t u v : V} (huv : (tDomTree G t).Adj u v) :
    tdomPath G t u = u :: tdomPath G t v := by
  rw [tdomPath_def, domPath_of_domTree_adj (D := G.reverse) (r := t) huv, List.reverse_append,
    List.reverse_singleton, List.singleton_append, tdomPath_def]

/-- The `$t$-dominator tree` depth `tdomDepth G t v := domDepth G.reverse t v`. -/
@[expose] noncomputable def tdomDepth (G : _root_.Digraph V) (t v : V) : ℕ :=
  domDepth G.reverse t v

lemma tdomDepth_def (G : _root_.Digraph V) (t v : V) :
    tdomDepth G t v = domDepth G.reverse t v := rfl

@[simp] theorem tdomDepth_sink (G : _root_.Digraph V) (t : V) : tdomDepth G t t = 0 :=
  domDepth_root G.reverse t

@[simp] theorem tdomDepth_reverse (G : _root_.Digraph V) (s v : V) :
    tdomDepth G.reverse s v = domDepth G s v := rfl

@[simp] theorem domDepth_reverse (G : _root_.Digraph V) (t v : V) :
    domDepth G.reverse t v = tdomDepth G t v := rfl

theorem tdomDepth_of_tDomTree_adj {G : _root_.Digraph V} {t u v : V}
    (huv : (tDomTree G t).Adj u v) : tdomDepth G t u = tdomDepth G t v + 1 :=
  domDepth_of_domTree_adj (D := G.reverse) (r := t) huv

theorem tdomDepth_lt_of_tStrictDominates {G : _root_.Digraph V} {t u v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) (huv : tStrictDominates G t u v) :
    tdomDepth G t u < tdomDepth G t v :=
  domDepth_lt_of_strictDominates (reflTransGen_reverse_iff.mpr hvt) huv

theorem tdom_tdomDepth_eq_sink {G : _root_.Digraph V} {t v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) : tdom G t v (tdomDepth G t v) = t :=
  dom_domDepth_eq_root (reflTransGen_reverse_iff.mpr hvt)

theorem tdom_eq_sink_of_tdomDepth_le {G : _root_.Digraph V} {t v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) {k : ℕ} (hk : tdomDepth G t v ≤ k) :
    tdom G t v k = t :=
  dom_eq_root_of_domDepth_le (reflTransGen_reverse_iff.mpr hvt) hk

theorem tStrictDominates_tdom_of_pos {G : _root_.Digraph V} {t v : V} (hne : v ≠ t)
    (hvt : Relation.ReflTransGen G.Adj v t) {k : ℕ} (hk : 0 < k) :
    tStrictDominates G t (tdom G t v k) v :=
  strictDominates_dom_of_pos hne (reflTransGen_reverse_iff.mpr hvt) hk

private noncomputable def arrowWalkOfReverseTDomTree {G : _root_.Digraph V} {t u v : V}
    (p : TauCeti.ArrowWalk (tDomTree G t).AdjHom u v) :
    TauCeti.ArrowWalk (domTree G.reverse t).AdjHom v u :=
  ((domTree G.reverse t).arrowWalkEquiv v u).symm
    ⟨p.vertices.reverse,
      List.isChain_reverse.mpr (((tDomTree G t).isChain_vertices p).imp fun _ _ h ↦ h),
      by simp [TauCeti.ArrowWalk.vertices_getLast?],
      by simp [@Quiver.Path.vertices_head? V ⟨(tDomTree G t).AdjHom⟩ u v p]⟩

private lemma vertices_arrowWalkOfReverseTDomTree {G : _root_.Digraph V} {t u v : V}
    (p : TauCeti.ArrowWalk (tDomTree G t).AdjHom u v) :
    (arrowWalkOfReverseTDomTree p).vertices = p.vertices.reverse :=
  vertices_arrowWalkEquiv_symm_apply _

theorem tdom_eq_of_arrowWalk_tDomTree {G : _root_.Digraph V} {t u v : V}
    (p : TauCeti.ArrowWalk (tDomTree G t).AdjHom u v) :
    tdom G t u p.length = v ∧ tdomDepth G t u = tdomDepth G t v + p.length := by
  let q := arrowWalkOfReverseTDomTree p
  have h := dom_eq_of_arrowWalk_domTree q
  have hlen : q.length = p.length := by
    have hq := vertices_arrowWalkOfReverseTDomTree p
    have h1 : (arrowWalkOfReverseTDomTree p).vertices.length = q.length + 1 :=
      @Quiver.Path.vertices_length V ⟨(domTree G.reverse t).AdjHom⟩ v u q
    have h2 : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨(tDomTree G t).AdjHom⟩ u v p
    rw [hq, List.length_reverse] at h1
    omega
  rw [hlen] at h
  exact h

/-- The canonical extension sequence `domExt G s t v` obtained by concatenating the unique
`s`-`v` path in `domTree G s` with the unique `v`-`t` path in `tDomTree G t` (omitting the
duplicate occurrence of `v`). -/
@[expose] noncomputable def domExt (G : _root_.Digraph V) (s t v : V) : List V :=
  domPath G s v ++ (tdomPath G t v).tail

lemma domExt_def (G : _root_.Digraph V) (s t v : V) :
    domExt G s t v = domPath G s v ++ (tdomPath G t v).tail := rfl

omit [Finite V] in
private lemma dropLast_append_singleton_of_getLast? {L : List V} (hne : L ≠ []) {v : V}
    (hv : L.getLast? = some v) : L.dropLast ++ [v] = L := by
  have hlast : L.getLast hne = v := by
    simpa [List.getLast?_eq_some_getLast hne] using hv
  have h := List.dropLast_append_getLast hne
  rwa [hlast] at h

/-- Converse duality for `domExt`: reversing `domExt G s t v` equals `domExt G.reverse t s v`. -/
theorem domExt_reverse (G : _root_.Digraph V) (s t v : V) :
    (domExt G s t v).reverse = domExt G.reverse t s v := by
  have hdrop_rev (L : List V) (hne : L ≠ []) {x : V} (hx : L.getLast? = some x) :
      L.reverse.tail = L.dropLast.reverse := by
    conv_lhs => rw [← dropLast_append_singleton_of_getLast? hne hx, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.tail_cons]
  by_cases h1 : Relation.ReflTransGen G.Adj s v <;>
    by_cases h2 : Relation.ReflTransGen G.Adj v t
  · have hd1 := isDirectedPathFromTo_domPath h1
    have hd2 := isDirectedPathFromTo_tdomPath h2
    have hdrop := dropLast_append_singleton_of_getLast? hd1.isDirectedPath.ne_nil hd1.getLast?_eq
    have hcons : v :: (tdomPath G t v).tail = tdomPath G t v :=
      (List.eq_cons_of_mem_head? hd2.head?_eq).symm
    have htail := hdrop_rev (domPath G s v) hd1.isDirectedPath.ne_nil hd1.getLast?_eq
    calc
      (domExt G s t v).reverse
          = (domPath G s v ++ (tdomPath G t v).tail).reverse := rfl
      _ = ((domPath G s v).dropLast ++ ([v] ++ (tdomPath G t v).tail)).reverse := by
        rw [← List.append_assoc, hdrop]
      _ = ((domPath G s v).dropLast ++ tdomPath G t v).reverse := by
        rw [List.singleton_append, hcons]
      _ = (tdomPath G t v).reverse ++ ((domPath G s v).dropLast).reverse := List.reverse_append
      _ = domPath G.reverse t v ++ (tdomPath G.reverse s v).tail := by
        rw [tdomPath_def, List.reverse_reverse, ← htail, ← tdomPath_reverse G s v,
          List.reverse_reverse]
      _ = domExt G.reverse t s v := rfl
  · have ht : tdomPath G t v = [v] := by
      rw [tdomPath_def, ← List.reverse_singleton]
      congr 1
      exact domPath_of_not_reflTransGen (mt reflTransGen_reverse_iff.mp h2)
    have hrev_dp : domPath G.reverse t v = [v] :=
      domPath_of_not_reflTransGen (mt reflTransGen_reverse_iff.mp h2)
    have hd1 := isDirectedPathFromTo_domPath h1
    have hdrop := dropLast_append_singleton_of_getLast? hd1.isDirectedPath.ne_nil hd1.getLast?_eq
    have htail := hdrop_rev (domPath G s v) hd1.isDirectedPath.ne_nil hd1.getLast?_eq
    calc
      (domExt G s t v).reverse
          = (domPath G s v ++ []).reverse := by rw [domExt_def, ht]; rfl
      _ = (domPath G s v).reverse := by simp
      _ = ([v] ++ ((domPath G s v).dropLast).reverse) := by
        conv_lhs => rw [← hdrop, List.reverse_append, List.reverse_singleton]
      _ = domPath G.reverse t v ++ (tdomPath G.reverse s v).tail := by
        rw [hrev_dp, ← htail, ← tdomPath_reverse G s v, List.reverse_reverse]
  · have hd : domPath G s v = [v] := domPath_of_not_reflTransGen h1
    have hrev_t : tdomPath G.reverse s v = [v] := by
      rw [tdomPath_def, reverse_reverse, domPath_of_not_reflTransGen h1, List.reverse_singleton]
    have hd2 := isDirectedPathFromTo_tdomPath h2
    have hcons : v :: (tdomPath G t v).tail = tdomPath G t v :=
      (List.eq_cons_of_mem_head? hd2.head?_eq).symm
    calc
      (domExt G s t v).reverse
          = ([v] ++ (tdomPath G t v).tail).reverse := by rw [domExt_def, hd]
      _ = (tdomPath G t v).reverse := by rw [List.singleton_append, hcons]
      _ = domPath G.reverse t v ++ [] := by simp [tdomPath_def]
      _ = domExt G.reverse t s v := by rw [domExt_def, hrev_t]; rfl
  · have hd : domPath G s v = [v] := domPath_of_not_reflTransGen h1
    have ht : tdomPath G t v = [v] := by
      rw [tdomPath_def, domPath_of_not_reflTransGen (mt reflTransGen_reverse_iff.mp h2)]
      rfl
    have hrev_dp : domPath G.reverse t v = [v] :=
      domPath_of_not_reflTransGen (mt reflTransGen_reverse_iff.mp h2)
    have hrev_tp : tdomPath G.reverse s v = [v] := by
      rw [tdomPath_def, reverse_reverse, domPath_of_not_reflTransGen h1]; rfl
    simp [domExt_def, hd, ht, hrev_dp, hrev_tp]

theorem domExt_ne_nil (G : _root_.Digraph V) (s t v : V) : domExt G s t v ≠ [] := by
  intro h
  rw [domExt_def, List.append_eq_nil_iff] at h
  exact domPath_ne_nil G s v h.1

theorem mem_domExt_iff {G : _root_.Digraph V} {s t v x : V}
    (hsv : Relation.ReflTransGen G.Adj s v) (hvt : Relation.ReflTransGen G.Adj v t) :
    x ∈ domExt G s t v ↔ Dominates G s x v ∨ tDominates G t x v := by
  have hd2 := isDirectedPathFromTo_tdomPath hvt
  have hcons : v :: (tdomPath G t v).tail = tdomPath G t v :=
    (List.eq_cons_of_mem_head? hd2.head?_eq).symm
  rw [domExt_def, List.mem_append, mem_domPath_iff hsv]
  constructor
  · rintro (hx | hx)
    · exact .inl hx
    · exact .inr ((mem_tdomPath_iff hvt).mp (hcons ▸ List.mem_cons_of_mem v hx))
  · rintro (hx | hx)
    · exact .inl hx
    · have hx' := (mem_tdomPath_iff hvt).mpr hx
      rw [← hcons, List.mem_cons] at hx'
      rcases hx' with hxv | hx'
      · exact .inl (hxv ▸ dominates_self G s v)
      · exact .inr hx'

theorem domPath_isPrefix_domExt (G : _root_.Digraph V) (s t v : V) :
    domPath G s v <+: domExt G s t v :=
  List.prefix_append _ _

theorem tdomPath_isSuffix_domExt {G : _root_.Digraph V} {s t v : V}
    (hsv : Relation.ReflTransGen G.Adj s v) (hvt : Relation.ReflTransGen G.Adj v t) :
    tdomPath G t v <:+ domExt G s t v := by
  have hd1 := isDirectedPathFromTo_domPath hsv
  have hd2 := isDirectedPathFromTo_tdomPath hvt
  have hdrop := dropLast_append_singleton_of_getLast? hd1.isDirectedPath.ne_nil hd1.getLast?_eq
  have hcons : v :: (tdomPath G t v).tail = tdomPath G t v :=
    (List.eq_cons_of_mem_head? hd2.head?_eq).symm
  rw [domExt_def, ← hdrop, List.append_assoc, List.singleton_append, hcons]
  exact List.suffix_append _ _

theorem domExt_head? {G : _root_.Digraph V} {s t v : V}
    (hsv : Relation.ReflTransGen G.Adj s v) : (domExt G s t v).head? = some s := by
  have hd := isDirectedPathFromTo_domPath hsv
  rw [domExt_def, List.head?_append_of_ne_nil _ hd.isDirectedPath.ne_nil, hd.head?_eq]

theorem domExt_getLast? {G : _root_.Digraph V} {s t v : V}
    (hvt : Relation.ReflTransGen G.Adj v t) : (domExt G s t v).getLast? = some t := by
  have hrev := congrArg List.head? (domExt_reverse G s t v)
  rw [List.head?_reverse] at hrev
  rw [hrev]
  exact domExt_head? (G := G.reverse) (reflTransGen_reverse_iff.mpr hvt)

/-- **The $s$-$t$ immediate dominance relation**: in a finite `$s$-$t$ graph`, if `u` is the
`k`-th ancestor of `v` in `domTree G s` (`k ≥ 1`), then `w := tdom G t u k` satisfies
`tDominates G t w v`, and `tDominates G t v u → v = w`. -/
theorem IsSTGraph.st_dom_immediate_relation {G : _root_.Digraph V} {s t u v : V}
    (hG : IsSTGraph G s t) {k : ℕ} (hk : 1 ≤ k)
    (p : TauCeti.ArrowWalk (domTree G s).AdjHom u v) (hlen : p.length = k) :
    tDominates G t (tdom G t u k) v ∧ (tDominates G t v u → v = tdom G t u k) := by
  subst hlen
  induction p with
  | nil => exact absurd hk (Nat.not_succ_le_zero 0)
  | @cons v' v q e ih =>
    change TauCeti.ArrowWalk (domTree G s).AdjHom u v' at q
    change (domTree G s).AdjHom v' v at e
    have hadj_sv : (domTree G s).Adj v' v := e.down
    have hv'v_sdom : StrictDominates G s v' v :=
      (transGen_domTree_iff (hG.reachable_from_source v)).mp (.single hadj_sv)
    rcases Nat.eq_zero_or_pos q.length with hq0 | hqpos
    · have huv' : u = v' :=
        @Quiver.Path.eq_of_length_zero V ⟨(domTree G s).AdjHom⟩ u v' q hq0
      subst huv'
      have hlen1 : (q.cons e).length = 1 := by change q.length + 1 = 1; omega
      rw [hlen1, tdom_one]
      have hu_ne_t : u ≠ t := hG.ne_sink_of_strictDominates hv'v_sdom
      have hw_tdom_u : tStrictDominates G t (tidom G t u) u :=
        tidom_strictDominates hu_ne_t (hG.reachable_to_sink u)
      have hpart1 : tDominates G t (tidom G t u) v := by
        by_cases hwt : tidom G t u = t
        · rw [hwt]; exact tDominates_sink G t v
        · by_cases hwv : tidom G t u = v
          · rw [hwv]; exact tDominates_self G t v
          · obtain ⟨P, hP, hw_not_P⟩ := domTree_adj_avoiding hadj_sv hw_tdom_u.2 hwv
            let pP : TauCeti.ArrowWalk G.AdjHom u v :=
              (G.arrowWalkEquiv u v).symm
                ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩
            have hw_not_pP : tidom G t u ∉ pP.vertices := by
              rwa [vertices_arrowWalkEquiv_symm_apply]
            rw [tDominates_iff_forall_arrowWalk]
            intro r_walk
            by_contra hw_not_r
            have hw_in : tidom G t u ∈ (pP.comp r_walk).vertices :=
              tDominates_iff_forall_arrowWalk.mp hw_tdom_u.1 (pP.comp r_walk)
            rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hw_in
            exact hw_in.elim (fun h ↦ hw_not_pP (List.dropLast_subset _ h)) hw_not_r
      refine ⟨hpart1, fun hvu ↦ ?_⟩
      have hv_tstrict_u : tStrictDominates G t v u := ⟨hvu, hv'v_sdom.2.symm⟩
      exact (tDominates.eq_of_tDominates (hG.reachable_to_sink v) hpart1
        (tDominates_tidom hu_ne_t (hG.reachable_to_sink u) hv_tstrict_u)).symm
    · have ih' := ih hqpos
      set w' := tdom G t u q.length
      have hlen_succ : (q.cons e).length = q.length + 1 := rfl
      set w := tdom G t u (q.cons e).length
      have hw_eq : w = tidom G t w' := by
        dsimp only [w, w']; rw [hlen_succ, tdom_succ]
      have huv'_sdom : StrictDominates G s u v' := by
        have hpos : 0 < q.length := hqpos
        cases q with
        | nil => exact absurd hpos (Nat.lt_irrefl 0)
        | cons r f =>
          exact (transGen_domTree_iff (hG.reachable_from_source v')).mp
            (Relation.TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩) f.down)
      have hpart1 : tDominates G t w v := by
        by_cases hwt : w = t
        · rw [hwt]; exact tDominates_sink G t v
        · have hw'_ne_t : w' ≠ t := fun heq ↦ hwt (by rw [hw_eq, heq, tidom_self])
          have hw_tsdom_w' : tStrictDominates G t w w' :=
            hw_eq ▸ tidom_strictDominates hw'_ne_t (hG.reachable_to_sink w')
          have hw_tsdom_v' : tStrictDominates G t w v' :=
            ⟨hw_tsdom_w'.1.trans ih'.1, fun hweq ↦ hw_tsdom_w'.2
              (tDominates.eq_of_tDominates (hG.reachable_to_sink w')
                hw_tsdom_w'.1 (hweq ▸ ih'.1))⟩
          by_cases hwv : w = v
          · rw [hwv]; exact tDominates_self G t v
          · obtain ⟨P, hP, hw_not_P⟩ := domTree_adj_avoiding hadj_sv hw_tsdom_v'.2 hwv
            let pP : TauCeti.ArrowWalk G.AdjHom v' v :=
              (G.arrowWalkEquiv v' v).symm
                ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩
            have hw_not_pP : w ∉ pP.vertices := by
              rwa [vertices_arrowWalkEquiv_symm_apply]
            rw [tDominates_iff_forall_arrowWalk]
            intro r_walk
            by_contra hw_not_r
            have hw_in : w ∈ (pP.comp r_walk).vertices :=
              tDominates_iff_forall_arrowWalk.mp hw_tsdom_v'.1 (pP.comp r_walk)
            rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hw_in
            exact hw_in.elim (fun h ↦ hw_not_pP (List.dropLast_subset _ h)) hw_not_r
      refine ⟨hpart1, fun hvu ↦ ?_⟩
      have hv'_tdom_u : tDominates G t v' u := by
        rw [tDominates_iff_forall_arrowWalk]
        intro r_walk
        by_contra hv'_not_r
        obtain ⟨r₁, _, hr_eq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ u t r_walk v
            (tDominates_iff_forall_arrowWalk.mp hvu r_walk)
        change TauCeti.ArrowWalk G.AdjHom u v at r₁
        have hv'_not_r1 : v' ∉ r₁.vertices := fun hmem ↦ hv'_not_r <| by
          rw [hr_eq]
          exact arrowWalk_vertices_subset_comp_left_st r₁ _ hmem
        obtain ⟨p0, hp0⟩ := not_dominates_iff_exists_arrowWalk.mp fun h ↦
          huv'_sdom.2 (Dominates.eq_of_dominates (hG.reachable_from_source v') huv'_sdom.1 h)
        have hv'_in : v' ∈ (p0.comp r₁).vertices :=
          dominates_iff_forall_arrowWalk.mp hv'v_sdom.1 (p0.comp r₁)
        rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hv'_in
        exact hv'_in.elim (fun h ↦ hp0 (List.dropLast_subset _ h)) hv'_not_r1
      have hv'_eq_w' : v' = w' := ih'.2 hv'_tdom_u
      have hv_tdom_v' : tDominates G t v v' := by
        by_contra hnot
        obtain ⟨r_walk, hv_not_r⟩ := not_tDominates_iff_exists_arrowWalk.mp hnot
        obtain ⟨p0⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hG.reachable_from_source v)
        obtain ⟨pP, hpP_path, -⟩ := p0.exists_isPath_arrows_subset
        obtain ⟨p₁, p₂, hp_eq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s v pP v'
            (dominates_iff_forall_arrowWalk.mp hv'v_sdom.1 pP)
        change TauCeti.ArrowWalk G.AdjHom s v' at p₁
        change TauCeti.ArrowWalk G.AdjHom v' v at p₂
        have hp_nd : (p₁.vertices.dropLast ++ p₂.vertices).Nodup := by
          have h := (TauCeti.ArrowWalk.isPath_def pP).mp hpP_path
          have hveq : pP.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
            rw [hp_eq]; exact @Quiver.Path.vertices_comp V ⟨G.AdjHom⟩ _ _ _ p₁ p₂
          rwa [hveq] at h
        have hv_not_p1 : v ∉ p₁.vertices := by
          have hdrop : p₁.vertices.dropLast ++ [v'] = p₁.vertices :=
            @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ s v' p₁
          rw [← hdrop, List.mem_append, List.mem_singleton]
          rintro (hv_drop | hvv')
          · exact (List.nodup_append.mp hp_nd).2.2 v hv_drop v
              (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ v' v p₂) rfl
          · exact hv'v_sdom.2.symm hvv'
        obtain ⟨q₁, q₂, hq_eq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s v' p₁ u
            (dominates_iff_forall_arrowWalk.mp huv'_sdom.1 p₁)
        change TauCeti.ArrowWalk G.AdjHom u v' at q₂
        have hv_not_q2 : v ∉ q₂.vertices := fun hv2 ↦ hv_not_p1 <| by
          rw [hq_eq]; exact arrowWalk_vertices_subset_comp_right q₁ q₂ hv2
        have hv_in : v ∈ (q₂.comp r_walk).vertices :=
          tDominates_iff_forall_arrowWalk.mp hvu (q₂.comp r_walk)
        rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hv_in
        exact hv_in.elim (fun h ↦ hv_not_q2 (List.dropLast_subset _ h)) hv_not_r
      have hv_tsdom_w' : tStrictDominates G t v w' :=
        ⟨hv'_eq_w' ▸ hv_tdom_v', hv'_eq_w' ▸ hv'v_sdom.2.symm⟩
      have hw'_ne_t : w' ≠ t := fun heq ↦
        StrictDominates.not_dominates_root (D := G.reverse) (heq ▸ hv_tsdom_w')
      have hv_tdom_w : tDominates G t v w :=
        hw_eq ▸ tDominates_tidom hw'_ne_t (hG.reachable_to_sink w') hv_tsdom_w'
      exact (tDominates.eq_of_tDominates (hG.reachable_to_sink v) hpart1 hv_tdom_w).symm

/-- Depth-indexed form of `IsSTGraph.st_dom_immediate_relation` at `u := dom G s v k`. -/
theorem IsSTGraph.tDominates_tdom_of_le_domDepth {G : _root_.Digraph V} {s t v : V}
    (hG : IsSTGraph G s t) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ domDepth G s v) :
    tDominates G t (tdom G t (dom G s v k) k) v ∧
      (tDominates G t v (dom G s v k) → v = tdom G t (dom G s v k) k) := by
  obtain ⟨p, hlen⟩ := exists_arrowWalk_domTree_of_dom_le_domDepth (hG.reachable_from_source v) hk2
  exact hG.st_dom_immediate_relation hk1 p hlen

omit [Finite V] in
private lemma pairwise_of_isChain {α : Type*} {adj R : α → α → Prop}
    (htrans : ∀ ⦃x y z : α⦄, R x y → R y z → R x z)
    (hsub : ∀ ⦃x y : α⦄, adj x y → R x y) :
    ∀ {l : List α}, l.IsChain adj → l.Pairwise R
  | [], _ => .nil
  | [a], _ => List.pairwise_singleton R a
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have htail := pairwise_of_isChain htrans hsub hc.2
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, htail⟩
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hsub hc.1
    · exact htrans (hsub hc.1) ((List.pairwise_cons.mp htail).1 z hzt)

omit [Finite V] in
private lemma eq_of_pairwise_mem_iff {α : Type*} {R : α → α → Prop}
    (hirrefl : ∀ x : α, ¬ R x x) (htrans : ∀ ⦃x y z : α⦄, R x y → R y z → R x z) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      by_contra hne
      have hba : R a b :=
        hp₁.1 b ((List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne))
      have hab' : R b a :=
        hp₂.1 a ((List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne)
      exact hirrefl a (htrans hba hab')
    subst hab
    have htail : ∀ x, x ∈ t₁ ↔ x ∈ t₂ := fun x ↦ by
      have hx := hmem x
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun ht ↦ absurd (hp₁.1 x ht) (hirrefl x),
          fun ht ↦ absurd (hp₂.1 x ht) (hirrefl x)⟩
      · simpa [List.mem_cons, hxa] using hx
    exact congrArg (a :: ·) (eq_of_pairwise_mem_iff hirrefl htrans hp₁.2 hp₂.2 htail)

omit [Finite V] in
private lemma pairwise_mono_on_mem {α : Type*} {R S : α → α → Prop}
    {l : List α} (hl : l.Pairwise R) (himp : ∀ ⦃a b : α⦄, a ∈ l → b ∈ l → R a b → S a b) :
    l.Pairwise S := by
  induction l with
  | nil => exact .nil
  | cons x t ih =>
    rw [List.pairwise_cons] at hl ⊢
    refine ⟨fun y hy ↦ himp List.mem_cons_self (List.mem_cons_of_mem x hy) (hl.1 y hy),
      ih hl.2 fun a b ha hb ↦ himp (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)⟩

private lemma mem_arrowWalk_domTree_iff {D : _root_.Digraph V} {r u w : V}
    (hreach : ∀ z : V, Relation.ReflTransGen D.Adj r z)
    (p : TauCeti.ArrowWalk (domTree D r).AdjHom u w) (x : V) :
    x ∈ p.vertices ↔ x = u ∨ x = w ∨ (StrictDominates D r u x ∧ StrictDominates D r x w) := by
  constructor
  · intro hx
    obtain ⟨p₁, p₂, -⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨(domTree D r).AdjHom⟩ u w p x hx
    have hux : Dominates D r u x :=
      (reflTransGen_domTree_iff (hreach x)).mp (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩)
    have hxw : Dominates D r x w :=
      (reflTransGen_domTree_iff (hreach w)).mp (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩)
    by_cases hxu : x = u
    · exact .inl hxu
    · by_cases hxw_eq : x = w
      · exact .inr (.inl hxw_eq)
      · exact .inr (.inr ⟨⟨hux, Ne.symm hxu⟩, ⟨hxw, hxw_eq⟩⟩)
  · intro hx
    have hux : Dominates D r u x := by
      rcases hx with hxu | hxw | ⟨h1, _⟩
      · exact hxu ▸ dominates_self D r u
      · exact hxw ▸ (reflTransGen_domTree_iff (hreach w)).mp
          (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
      · exact h1.1
    have hxw : Dominates D r x w := by
      rcases hx with hxu | hxw | ⟨_, h2⟩
      · exact hxu ▸ (reflTransGen_domTree_iff (hreach w)).mp
          (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
      · exact hxw ▸ dominates_self D r w
      · exact h2.1
    obtain ⟨p₁⟩ :=
      nonempty_arrowWalk_iff_reflTransGen.mpr ((reflTransGen_domTree_iff (hreach x)).mpr hux)
    obtain ⟨p₂⟩ :=
      nonempty_arrowWalk_iff_reflTransGen.mpr ((reflTransGen_domTree_iff (hreach w)).mpr hxw)
    rw [(isOutForest_domTree D r).eq_of_arrowWalk p (p₁.comp p₂),
      TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact .inr (@Quiver.Path.start_mem_vertices V ⟨(domTree D r).AdjHom⟩ x w p₂)

/-- **Interval-path identity**: in a finite `$s$-$t$ graph`, the unique `u`-`w` directed walk in
`domTree G s` and the unique `u`-`w` directed walk in `tDomTree G t` visit the exact same ordered
list of vertices. -/
theorem IsSTGraph.domTree_arrowWalk_vertices_eq_tDomTree {G : _root_.Digraph V} {s t u w : V}
    (hG : IsSTGraph G s t) (p : TauCeti.ArrowWalk (domTree G s).AdjHom u w)
    (q : TauCeti.ArrowWalk (tDomTree G t).AdjHom u w) :
    p.vertices = q.vertices := by
  by_cases huw_eq : u = w
  · subst huw_eq
    have hp0 : p.length = 0 :=
      isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp (isOutForest_domTree G s).isAcyclic u p
    have hq0 : q.length = 0 :=
      isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
        (isOutForest_domTree G.reverse t).isAcyclic.reverse u q
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ _ => exact absurd hq0 (Nat.succ_ne_zero _)
    | cons _ _ => exact absurd hp0 (Nat.succ_ne_zero _)
  · have huw : StrictDominates G s u w := by
      cases p with
      | nil => exact absurd rfl huw_eq
      | cons r f =>
        exact (transGen_domTree_iff (hG.reachable_from_source w)).mp
          (Relation.TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩) f.down)
    let qrev : TauCeti.ArrowWalk (domTree G.reverse t).AdjHom w u :=
      arrowWalkOfReverseTDomTree q
    have hwu : tStrictDominates G t w u := by
      cases qrev with
      | nil => exact absurd rfl (Ne.symm huw_eq)
      | cons r f =>
        exact (transGen_domTree_iff (hG.reverse.reachable_from_source u)).mp
          (Relation.TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩) f.down)
    have hmem_p : ∀ x, x ∈ p.vertices ↔
        x = u ∨ x = w ∨ (StrictDominates G s u x ∧ StrictDominates G s x w) :=
      mem_arrowWalk_domTree_iff hG.reachable_from_source p
    have hmem_q : ∀ x, x ∈ q.vertices ↔
        x = u ∨ x = w ∨ (StrictDominates G s u x ∧ StrictDominates G s x w) := fun x ↦ by
      have hqrev_mem : x ∈ q.vertices ↔ x ∈ qrev.vertices := by
        dsimp only [qrev]
        rw [vertices_arrowWalkOfReverseTDomTree, List.mem_reverse]
      rw [hqrev_mem, mem_arrowWalk_domTree_iff hG.reverse.reachable_from_source qrev]
      have hint := Set.ext_iff.mp (hG.openDomInterval_s_eq_t huw hwu) x
      change (StrictDominates G s u x ∧ StrictDominates G s x w) ↔
        (tStrictDominates G t w x ∧ tStrictDominates G t x u) at hint
      change (x = w ∨ x = u ∨ (tStrictDominates G t w x ∧ tStrictDominates G t x u)) ↔ _
      rw [← hint]
      tauto
    have hp_pw : p.vertices.Pairwise (StrictDominates G s) :=
      pairwise_of_isChain (isStrictOrder_strictDominates hG.reachable_from_source).trans
        (fun a b hadj ↦ (transGen_domTree_iff (hG.reachable_from_source b)).mp (.single hadj))
        ((domTree G s).isChain_vertices p)
    have hqrev_pw : qrev.vertices.Pairwise (tStrictDominates G t) :=
      pairwise_of_isChain
        (isStrictOrder_strictDominates hG.reverse.reachable_from_source).trans
        (fun a b hadj ↦
          (transGen_domTree_iff (hG.reverse.reachable_from_source b)).mp (.single hadj))
        ((domTree G.reverse t).isChain_vertices qrev)
    have hq_flip : q.vertices.Pairwise (fun a b ↦ tStrictDominates G t b a) := by
      have hrev : qrev.vertices = q.vertices.reverse :=
        vertices_arrowWalkOfReverseTDomTree q
      rw [hrev, List.pairwise_reverse] at hqrev_pw
      exact hqrev_pw
    have hq_pw : q.vertices.Pairwise (StrictDominates G s) :=
      pairwise_mono_on_mem hq_flip fun a b ha hb hba ↦
        (hG.strictDominates_iff_tStrictDominates_on_interval huw hwu
          ((hmem_q a).mp ha) ((hmem_q b).mp hb)).mpr hba
    exact eq_of_pairwise_mem_iff (fun x hx ↦ hx.2 rfl)
      (isStrictOrder_strictDominates hG.reachable_from_source).trans hp_pw hq_pw
      fun x ↦ (hmem_p x).trans (hmem_q x).symm

private lemma domPath_eq_vertices_of_arrowWalk_st {D : _root_.Digraph V} {r v : V}
    (p : TauCeti.ArrowWalk (domTree D r).AdjHom r v) : domPath D r v = p.vertices := by
  have hrv : Relation.ReflTransGen D.Adj r v := by
    cases p with
    | nil => exact .refl
    | cons _ e => exact ((domTree_adj D r _ _).mp e.down).2.1
  have hd := isDirectedPathFromTo_domPath hrv
  let p₀ : TauCeti.ArrowWalk (domTree D r).AdjHom r v :=
    ((domTree D r).arrowWalkEquiv r v).symm
      ⟨domPath D r v, hd.isDirectedPath.isChain, hd.head?_eq, hd.getLast?_eq⟩
  have hp₀ : p₀.vertices = domPath D r v := vertices_arrowWalkEquiv_symm_apply _
  rw [← hp₀, (isOutForest_domTree D r).eq_of_arrowWalk p₀ p]

private lemma tdomPath_eq_vertices_of_arrowWalk_st {D : _root_.Digraph V} {t v : V}
    (q : TauCeti.ArrowWalk (tDomTree D t).AdjHom v t) : tdomPath D t v = q.vertices := by
  rw [tdomPath_def, domPath_eq_vertices_of_arrowWalk_st (arrowWalkOfReverseTDomTree q),
    vertices_arrowWalkOfReverseTDomTree, List.reverse_reverse]

/-- **Extension equality under dual dominance**: whenever `u ≺_s w` and `w ≺_t u` in a finite
`$s$-$t$ graph`, the canonical dominator extensions `domExt G s t u` and `domExt G s t w` are
identical vertex sequences. -/
theorem IsSTGraph.domExt_eq_of_strictDominates_tStrictDominates {G : _root_.Digraph V} {s t u w : V}
    (hG : IsSTGraph G s t) (huw : StrictDominates G s u w) (hwu : tStrictDominates G t w u) :
    domExt G s t u = domExt G s t w := by
  obtain ⟨p_su⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff (hG.reachable_from_source u)).mpr (dominates_root G s u))
  obtain ⟨p_uw⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_domTree_iff (hG.reachable_from_source w)).mpr huw.1)
  obtain ⟨q_uw⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_tDomTree_iff (hG.reachable_to_sink u)).mpr hwu.1)
  obtain ⟨q_wt⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    ((reflTransGen_tDomTree_iff (hG.reachable_to_sink w)).mpr (tDominates_sink G t w))
  have hp_su : domPath G s u = p_su.vertices := domPath_eq_vertices_of_arrowWalk_st p_su
  have hp_sw : domPath G s w = (p_su.comp p_uw).vertices :=
    domPath_eq_vertices_of_arrowWalk_st (p_su.comp p_uw)
  have hq_ut : tdomPath G t u = (q_uw.comp q_wt).vertices :=
    tdomPath_eq_vertices_of_arrowWalk_st (q_uw.comp q_wt)
  have hq_wt : tdomPath G t w = q_wt.vertices := tdomPath_eq_vertices_of_arrowWalk_st q_wt
  have hpq_eq : p_uw.vertices = q_uw.vertices :=
    hG.domTree_arrowWalk_vertices_eq_tDomTree p_uw q_uw
  have hsu_drop : p_su.vertices.dropLast ++ [u] = p_su.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨(domTree G s).AdjHom⟩ s u p_su
  have huw_cons : u :: p_uw.vertices.tail = p_uw.vertices :=
    (List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨(domTree G s).AdjHom⟩ u w p_uw)).symm
  have hq_drop : q_uw.vertices.dropLast ++ [w] = q_uw.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨(tDomTree G t).AdjHom⟩ u w q_uw
  have hne_drop : q_uw.vertices.dropLast ≠ [] := by
    have hlen : q_uw.vertices.length = q_uw.length + 1 :=
      @Quiver.Path.vertices_length V ⟨(tDomTree G t).AdjHom⟩ u w q_uw
    have hpos : 0 < q_uw.length :=
      Nat.pos_of_ne_zero fun h0 ↦
        huw.2 (@Quiver.Path.eq_of_length_zero V ⟨(tDomTree G t).AdjHom⟩ u w q_uw h0)
    exact List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
  have hq_tail : q_uw.vertices.dropLast.tail ++ [w] = q_uw.vertices.tail := by
    conv_rhs => rw [← hq_drop, List.tail_append_of_ne_nil hne_drop]
  have hq_wt_cons : w :: q_wt.vertices.tail = q_wt.vertices :=
    (List.eq_cons_of_mem_head?
      (@Quiver.Path.vertices_head? V ⟨(tDomTree G t).AdjHom⟩ w t q_wt)).symm
  calc
    domExt G s t u
        = domPath G s u ++ (tdomPath G t u).tail := rfl
    _ = p_su.vertices ++ ((q_uw.comp q_wt).vertices).tail := by rw [hp_su, hq_ut]
    _ = p_su.vertices ++ (q_uw.vertices.dropLast ++ q_wt.vertices).tail := by
      rw [TauCeti.ArrowWalk.vertices_comp]
    _ = p_su.vertices ++ (q_uw.vertices.dropLast.tail ++ q_wt.vertices) := by
      rw [List.tail_append_of_ne_nil hne_drop]
    _ = p_su.vertices ++ (q_uw.vertices.dropLast.tail ++ (w :: q_wt.vertices.tail)) := by
      rw [hq_wt_cons]
    _ = p_su.vertices ++ ((q_uw.vertices.dropLast.tail ++ [w]) ++ q_wt.vertices.tail) := by
      rw [List.append_assoc, List.singleton_append]
    _ = (p_su.vertices ++ q_uw.vertices.tail) ++ q_wt.vertices.tail := by
      rw [hq_tail, List.append_assoc]
    _ = (p_su.vertices ++ p_uw.vertices.tail) ++ q_wt.vertices.tail := by
      rw [hpq_eq]
    _ = (p_su.vertices.dropLast ++ (u :: p_uw.vertices.tail)) ++ q_wt.vertices.tail := by
      have hsub : p_su.vertices ++ p_uw.vertices.tail =
          p_su.vertices.dropLast ++ (u :: p_uw.vertices.tail) := by
        conv_lhs => rw [← hsu_drop]
        rw [List.append_assoc, List.singleton_append]
      rw [hsub]
    _ = (p_su.comp p_uw).vertices ++ q_wt.vertices.tail := by
      rw [huw_cons, TauCeti.ArrowWalk.vertices_comp]
    _ = domPath G s w ++ (tdomPath G t w).tail := by rw [hp_sw, hq_wt]
    _ = domExt G s t w := rfl

end FiniteDuality

/-! ### Section 4: Cyclic $s$-$t$ Graph Witness on `Fin 5` -/

section Witness

/-- A cyclic 5-vertex `$s$-$t$ graph` with vertices `0 = s`, `1 = a`, `2 = b`, `3 = x`, `4 = t`
and arcs `0 → 1`, `0 → 3`, `1 → 2`, `2 → 3`, `3 → 1`, `2 → 4`, containing the directed 3-cycle
`1 → 2 → 3 → 1` and the non-unitig univocal path `1 → 2 → 4`. -/
@[expose] def cyclicUnivocalFinFive : _root_.Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4)

lemma cyclicUnivocalFinFive_def :
    cyclicUnivocalFinFive =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4)⟩ := rfl

@[simp, grind =] theorem cyclicUnivocalFinFive_adj (u v : Fin 5) :
    cyclicUnivocalFinFive.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) := .rfl

/-- `cyclicUnivocalFinFive` contains the directed cycle `1 → 2 → 3 → 1` and is not acyclic. -/
theorem not_isAcyclic_cyclicUnivocalFinFive : ¬ cyclicUnivocalFinFive.IsAcyclic := by
  intro h
  have h12 : cyclicUnivocalFinFive.Adj 1 2 := by simp
  have h23 : cyclicUnivocalFinFive.Adj 2 3 := by simp
  have h31 : cyclicUnivocalFinFive.Adj 3 1 := by simp
  exact h 1 (((TransGen.single h12).tail h23).tail h31)

/-- `(cyclicUnivocalFinFive, 0, 4)` is a valid `$s$-$t$ graph`. -/
theorem isSTGraph_cyclicUnivocalFinFive : IsSTGraph cyclicUnivocalFinFive 0 4 := by
  have h01 : cyclicUnivocalFinFive.Adj 0 1 := by simp
  have h03 : cyclicUnivocalFinFive.Adj 0 3 := by simp
  have h12 : cyclicUnivocalFinFive.Adj 1 2 := by simp
  have h31 : cyclicUnivocalFinFive.Adj 3 1 := by simp
  have h24 : cyclicUnivocalFinFive.Adj 2 4 := by simp
  refine ⟨by decide, fun x hx ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
    fun v ↦ ?_, fun v ↦ ?_⟩
  · fin_cases x <;> simp at hx
  · fin_cases x
    · rfl
    · exact absurd h01 (hx 0)
    · exact absurd h12 (hx 1)
    · exact absurd h03 (hx 0)
    · exact absurd h24 (hx 2)
  · fin_cases y <;> simp at hy
  · fin_cases y
    · exact absurd h01 (hy 1)
    · exact absurd h12 (hy 2)
    · exact absurd h24 (hy 4)
    · exact absurd h31 (hy 1)
    · rfl
  · fin_cases v
    · exact .refl
    · exact ReflTransGen.single h01
    · exact (ReflTransGen.single h01).tail h12
    · exact ReflTransGen.single h03
    · exact ((ReflTransGen.single h01).tail h12).tail h24
  · fin_cases v
    · exact ((ReflTransGen.single h01).tail h12).tail h24
    · exact (ReflTransGen.single h12).tail h24
    · exact ReflTransGen.single h24
    · exact ((ReflTransGen.single h31).tail h12).tail h24
    · exact .refl

private lemma dominates_cyclicUnivocalFinFive_one_two :
    Dominates cyclicUnivocalFinFive 0 1 2 := by
  intro P hP
  cases P with
  | nil => exact absurd rfl hP.isDirectedPath.ne_nil
  | cons a t =>
    have ha : a = 0 := by simpa using hP.head?_eq
    subst ha
    cases t with
    | nil =>
      have h20 : (0 : Fin 5) = 2 := by simpa using hP.getLast?_eq
      exact absurd h20 (by decide)
    | cons b t' =>
      have h0b : cyclicUnivocalFinFive.Adj 0 b :=
        (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
      rcases cyclicUnivocalFinFive_adj 0 b |>.mp h0b with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp
      · cases t' with
        | nil =>
          have h23 : (3 : Fin 5) = 2 := by simpa using hP.getLast?_eq
          exact absurd h23 (by decide)
        | cons c _ =>
          have h3c : cyclicUnivocalFinFive.Adj 3 c :=
            (List.isChain_cons_cons.mp
              (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).2).1
          rcases cyclicUnivocalFinFive_adj 3 c |>.mp h3c with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          all_goals try exact absurd h (by decide)
          simp
      all_goals exact absurd h (by decide)

private lemma tDominates_cyclicUnivocalFinFive_two_one :
    tDominates cyclicUnivocalFinFive 4 2 1 := by
  intro P hP
  have hPr := isDirectedPathFromTo_reverse_iff.mp hP
  cases h : P.reverse with
  | nil => exact absurd h hPr.isDirectedPath.ne_nil
  | cons a t =>
    rw [h] at hPr
    have ha : a = 1 := by simpa using hPr.head?_eq
    subst ha
    cases t with
    | nil =>
      have h14 : (1 : Fin 5) = 4 := by simpa using hPr.getLast?_eq
      exact absurd h14 (by decide)
    | cons b _ =>
      have h1b : cyclicUnivocalFinFive.Adj 1 b :=
        (List.isChain_cons_cons.mp hPr.isDirectedPath.isChain).1
      rcases cyclicUnivocalFinFive_adj 1 b |>.mp h1b with
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · have hmem : (2 : Fin 5) ∈ P.reverse := by rw [h]; simp
        exact List.mem_reverse.mp hmem
      all_goals exact absurd h' (by decide)

/-- Along the univocal arc `1 → 2` in `cyclicUnivocalFinFive`, `1 ≺_0 2` and `2 ≺_4 1`, so
`domExt 0 4 1 = domExt 0 4 2`. -/
theorem domExt_cyclicUnivocalFinFive_one_eq_two :
    domExt cyclicUnivocalFinFive 0 4 1 = domExt cyclicUnivocalFinFive 0 4 2 :=
  isSTGraph_cyclicUnivocalFinFive.domExt_eq_of_strictDominates_tStrictDominates
    ⟨dominates_cyclicUnivocalFinFive_one_two, by decide⟩
    ⟨tDominates_cyclicUnivocalFinFive_two_one, by decide⟩

end Witness

end PaperLib.Digraph
