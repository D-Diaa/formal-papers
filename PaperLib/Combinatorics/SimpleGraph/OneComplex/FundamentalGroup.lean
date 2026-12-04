/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.FundamentalGroup.Retract
public import PaperLib.AlgebraicTopology.FundamentalGroup.TwoCellAttachment
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Topology
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.Topology.Circle.Loop

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.Topology.Homotopy.Quotient

/-!
# Fundamental Groups of 1-Complexes and Bounded-Cycle 2-Complexes

This module computes the fundamental group of the topological 1-complex `SimpleGraph.OneComplex G`
and of its bounded-cycle 2-cell attachment `SimpleGraph.BoundedCycleComplex hG x j` for an
arbitrary connected simple graph `G : SimpleGraph V`, with zero finiteness assumptions on `V`:

1. **Walks to continuous paths**: converts graph edges and walks into continuous paths in
   `G.OneComplex`, proves compatibility with concatenation, reversal, and `Walk.RelHomotopic`
   relative to `False`, and constructs the group homomorphism
   `SimpleGraph.relFundamentalGroupToFundamentalGroup`.
2. **Tree collapse & homotopy equivalence to a bouquet of circles**: given a spanning tree `T ≤ G`
   with co-tree `G.coTree T`, collapses `T` to the basepoint of a wedge sum of circles indexed by
   `(G.coTree T).edgeSet`, constructs the explicit homotopy inverse, proves both pointed homotopy
   equivalences using `Topology.IsQuotientMap.liftHomotopy`, and deduces
   `FundamentalGroup G.OneComplex (G.vertexMap x) ≃* FreeGroup (G.coTree T).edgeSet`, the finite
   rank formula `FreeGroup (Fin (G.edgeFinset.card + 1 - Fintype.card V))`, and the canonical
   isomorphism `RelFundamentalGroup G (fun _ ↦ False) x ≃* FundamentalGroup G.OneComplex
   (G.vertexMap x)`.
3. **Bounded-cycle 2-cell complex**: defines `SimpleGraph.BoundedCycleComplex hG x j` by
   attaching 2-cells along conjugates of all cycles of length `≤ j`, identifies its
   fundamental group with `RelFundamentalGroup G (fun c ↦ c.IsCycle ∧ c.length ≤ j) x`,
   and characterizes its simple connectivity and invariance for `j < 3`.
4. **Concrete `[Nontrivial]` witnesses**: `K_3` (`⊤ : SimpleGraph (Fin 3)`) is not simply
   connected at `j = 2` (and has nontrivial fundamental group) while `j = 3` is simply
   connected; `pathGraph 3` has a simply connected 1-complex.

## Main declarations

- `SimpleGraph.edgePath`, `SimpleGraph.walkToPath`, `SimpleGraph.walkToPath_append`,
  `SimpleGraph.walkToPath_reverse`, `SimpleGraph.walkToPath_homotopic_of_relHomotopic_false`,
  `SimpleGraph.relFundamentalGroupToFundamentalGroup`,
  `SimpleGraph.pathConnectedSpace_oneComplex_iff`.
- `SimpleGraph.coTreeCollapseMap`, `SimpleGraph.coTreeChordLoop`,
  `SimpleGraph.wedgeCircleToOneComplex`, `SimpleGraph.oneComplexHomotopyEquivWedgeCircle`,
  `SimpleGraph.fundamentalGroupOneComplexMulEquivCoTree`,
  `SimpleGraph.fundamentalGroupOneComplexEquivFreeGroupFin`,
  `SimpleGraph.simplyConnectedSpace_oneComplex_of_isTree`,
  `SimpleGraph.relFundamentalGroupToFundamentalGroup_bijective`,
  `SimpleGraph.relFundamentalGroupOneComplexMulEquiv`.
- `SimpleGraph.BoundedCycleComplex`, `SimpleGraph.BoundedCycleComplex.incl`,
  `SimpleGraph.BoundedCycleComplex.basepoint`,
  `SimpleGraph.fundamentalGroupBoundedCycleComplexMulEquiv`,
  `SimpleGraph.simplyConnectedSpace_boundedCycleComplex_iff`,
  `SimpleGraph.fundamentalGroupBoundedCycleComplexMulEquivOfLtThree`.
- `SimpleGraph.not_simplyConnectedSpace_boundedCycleComplex_top_fin_three_two`,
  `SimpleGraph.simplyConnectedSpace_boundedCycleComplex_top_fin_three_three`,
  `SimpleGraph.simplyConnectedSpace_oneComplex_pathGraph_three`.
-/

@[expose] public section

namespace SimpleGraph

noncomputable section

open TauCeti Topology unitInterval
open scoped ContinuousMap

universe u

/-! ### 1. Walks to Continuous Paths -/

section WalkToPath

variable {V : Type u} {G : SimpleGraph V}

/-- Continuous path in `G.OneComplex` along a single edge `h : G.Adj u v`, oriented from
`G.vertexMap u` to `G.vertexMap v`. -/
def edgePath {u v : V} (h : G.Adj u v) : _root_.Path (G.vertexMap u) (G.vertexMap v) where
  toFun t := G.edgeMap ⟨s(u, v), G.mem_edgeSet.mpr h⟩
    (by classical exact if G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = u then t
      else unitInterval.symm t)
  continuous_toFun := by
    classical
    refine (G.continuous_edgeMap _).comp ?_
    split_ifs <;> [exact continuous_id; exact unitInterval.continuous_symm]
  source' := by
    classical
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
    change G.edgeMap e (if G.defaultOrientation.src e = u then 0 else unitInterval.symm 0) = _
    split_ifs with hsrc
    · rw [G.edgeMap_zero, hsrc]
    · simp only [unitInterval.symm_zero, G.edgeMap_one]
      rw [(G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_left (Ne.symm hsrc)]
  target' := by
    classical
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
    have hmemv : v ∈ e.1 := Sym2.mem_mk_right u v
    change G.edgeMap e (if G.defaultOrientation.src e = u then 1 else unitInterval.symm 1) = _
    split_ifs with hsrc
    · rw [G.edgeMap_one]
      rcases G.defaultOrientation.mem_iff.mp hmemv with h' | h'
      · exact absurd (h'.trans hsrc) h.ne.symm
      · rw [← h']
    · simp only [unitInterval.symm_one, G.edgeMap_zero]
      have hdst : u = G.defaultOrientation.dst e :=
        (G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_left (Ne.symm hsrc)
      rcases G.defaultOrientation.mem_iff.mp hmemv with h' | h'
      · rw [← h']
      · exact absurd (h'.trans hdst.symm) h.ne.symm

theorem edgePath_def {u v : V} (h : G.Adj u v) (t : unitInterval) :
    edgePath h t = G.edgeMap ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      (by classical exact if G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = u then t
        else unitInterval.symm t) := rfl

@[simp] theorem edgePath_apply_of_src {u v : V} (h : G.Adj u v)
    (hsrc : G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = u) (t : unitInterval) :
    edgePath h t = G.edgeMap ⟨s(u, v), G.mem_edgeSet.mpr h⟩ t := by
  classical simp [edgePath_def, hsrc]

@[simp] theorem edgePath_apply_of_src_ne {u v : V} (h : G.Adj u v)
    (hsrc : G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ≠ u) (t : unitInterval) :
    edgePath h t = G.edgeMap ⟨s(u, v), G.mem_edgeSet.mpr h⟩ (unitInterval.symm t) := by
  classical simp [edgePath_def, hsrc]

/-- Reversing an adjacency yields the exact reversed path `(edgePath h).symm`. -/
theorem edgePath_symm {u v : V} (h : G.Adj u v) : edgePath h.symm = (edgePath h).symm := by
  classical
  ext t
  let e₁ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
  let e₂ : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩
  have he : e₂ = e₁ := Subtype.ext Sym2.eq_swap
  by_cases hsrc₁ : G.defaultOrientation.src e₁ = u
  · have hsrc₂ : G.defaultOrientation.src e₂ ≠ v :=
      fun h2 ↦ h.ne (hsrc₁.symm.trans (he ▸ h2))
    rw [edgePath_apply_of_src_ne h.symm hsrc₂, _root_.Path.symm_apply, Function.comp_apply,
      edgePath_apply_of_src h hsrc₁]
    exact congrArg (fun e ↦ G.edgeMap e (unitInterval.symm t)) he
  · have hsrc₂ : G.defaultOrientation.src e₂ = v := by
      rw [he]
      exact (G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_right u v)).resolve_right (fun hv ↦
        hsrc₁ ((G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_right
          (fun hu ↦ h.ne (hu.trans hv.symm))).symm) |>.symm
    rw [edgePath_apply_of_src h.symm hsrc₂, _root_.Path.symm_apply, Function.comp_apply,
      edgePath_apply_of_src_ne h hsrc₁, unitInterval.symm_symm]
    exact congrArg (fun e ↦ G.edgeMap e t) he

/-- Continuous path in `G.OneComplex` traced by a combinatorial walk `w : G.Walk u v`. -/
def walkToPath {u v : V} : G.Walk u v → _root_.Path (G.vertexMap u) (G.vertexMap v)
  | .nil => _root_.Path.refl (G.vertexMap u)
  | .cons h q => (edgePath h).trans (walkToPath q)

@[simp] theorem walkToPath_nil (u : V) :
    walkToPath (.nil : G.Walk u u) = _root_.Path.refl (G.vertexMap u) := rfl

theorem walkToPath_cons {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    walkToPath (.cons h q) = (edgePath h).trans (walkToPath q) := rfl

/-- Concatenating walks corresponds up to endpoint-fixing homotopy to concatenating paths. -/
theorem walkToPath_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (walkToPath (p.append q)).Homotopic ((walkToPath p).trans (walkToPath q)) := by
  induction p with
  | nil => exact (_root_.Path.Homotopic.refl_trans _).symm
  | @cons a b c h p' ih =>
    simpa only [Walk.cons_append, walkToPath_cons] using
      (_root_.Path.Homotopic.hcomp (.refl _) (ih q)).trans
        (_root_.Path.Homotopic.trans_assoc _ _ _).symm

/-- Reversing a walk corresponds up to endpoint-fixing homotopy to reversing the path. -/
theorem walkToPath_reverse {u v : V} (w : G.Walk u v) :
    (walkToPath w.reverse).Homotopic (walkToPath w).symm := by
  induction w with
  | nil => exact _root_.Path.Homotopic.refl _
  | @cons a b c h q ih =>
    rw [Walk.reverse_cons, walkToPath_cons]
    refine (walkToPath_append q.reverse (.cons h.symm .nil)).trans ?_
    have h1 : (walkToPath (.cons h.symm .nil)).Homotopic (edgePath h).symm := by
      rw [walkToPath_cons, walkToPath_nil, ← edgePath_symm]
      exact _root_.Path.Homotopic.trans_refl _
    refine (_root_.Path.Homotopic.hcomp ih h1).trans ?_
    have heq : (walkToPath q).symm.trans (edgePath h).symm =
        ((edgePath h).trans (walkToPath q)).symm := by
      ext t
      rw [_root_.Path.trans_apply, _root_.Path.symm_apply, Function.comp_apply,
        _root_.Path.trans_apply]
      by_cases ht : (t : ℝ) < 1 / 2
      · rw [dite_eq_left ht.le, dite_eq_right (by simp only [unitInterval.coe_symm_eq]; linarith)]
        exact congrArg (walkToPath q) (Subtype.ext (by simp [unitInterval.coe_symm_eq]; ring))
      · by_cases hteq : (t : ℝ) = 1 / 2
        · rw [dite_eq_left hteq.le,
            dite_eq_left (by simp only [unitInterval.coe_symm_eq]; linarith)]
          have hl : (⟨2 * t.1, by linarith [t.2.1], by linarith⟩ : unitInterval) = 1 :=
            Subtype.ext (by simp [hteq])
          have hr : (⟨2 * (unitInterval.symm t : ℝ),
              by simp only [unitInterval.coe_symm_eq]; linarith [t.2.2],
              by simp only [unitInterval.coe_symm_eq]; linarith⟩ : unitInterval) = 1 :=
            Subtype.ext (by simp [unitInterval.coe_symm_eq, hteq]; norm_num)
          change (walkToPath q).symm ⟨2 * t.1, _⟩ =
            (edgePath h) ⟨2 * (unitInterval.symm t : ℝ), _⟩
          rw [hl, hr, _root_.Path.symm_apply, Function.comp_apply, unitInterval.symm_one,
            (walkToPath q).source, (edgePath h).target]
        · have hgt : 1 / 2 < (t : ℝ) := lt_of_le_of_ne (not_lt.mp ht) (Ne.symm hteq)
          rw [dite_eq_right (not_le.mpr hgt),
            dite_eq_left (by simp only [unitInterval.coe_symm_eq]; linarith)]
          exact congrArg (edgePath h) (Subtype.ext (by simp [unitInterval.coe_symm_eq]; ring))
    rw [heq]

/-- Combinatorially homotopic walks in the faceless 1-skeleton induce homotopic continuous paths
relative to their endpoints. -/
theorem walkToPath_homotopic_of_relHomotopic_false {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.RelHomotopic (fun _ ↦ False) w₂) :
    (walkToPath w₁).Homotopic (walkToPath w₂) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p hadj q =>
    refine (walkToPath_append p (.cons hadj (.cons hadj.symm q))).trans
      (.trans ?_ (walkToPath_append p q).symm)
    refine _root_.Path.Homotopic.hcomp (.refl _) ?_
    rw [walkToPath_cons, walkToPath_cons, edgePath_symm hadj]
    exact ((_root_.Path.Homotopic.trans_assoc _ _ _).symm.trans
      (_root_.Path.Homotopic.hcomp (_root_.Path.Homotopic.trans_symm (edgePath hadj))
        (.refl (walkToPath q)))).trans (_root_.Path.Homotopic.refl_trans (walkToPath q))
  | cell _ hc _ => exact hc.elim

/-- Canonical homomorphism from the combinatorial fundamental group `RelFundamentalGroup G
(fun _ ↦ False) x` to the topological fundamental group `FundamentalGroup G.OneComplex
(G.vertexMap x)`. -/
def relFundamentalGroupToFundamentalGroup (G : SimpleGraph V) (x : V) :
    RelFundamentalGroup G (fun _ ↦ False) x →*
      FundamentalGroup G.OneComplex (G.vertexMap x) where
  toFun := Quotient.lift
    (fun w ↦ FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w.reverse)))
    fun _ _ h ↦ congrArg FundamentalGroup.fromPath
      (Quotient.sound (walkToPath_homotopic_of_relHomotopic_false h.reverse))
  map_one' := by
    change Quotient.lift _ _ (RelHomotopyClass.id x) = 1
    rw [RelHomotopyClass.id_def, RelHomotopyClass.mk_def]; rfl
  map_mul' a b := by
    induction a using Quotient.ind with | _ w₁ =>
    induction b using Quotient.ind with | _ w₂ =>
    rw [← RelHomotopyClass.mk_def w₁, ← RelHomotopyClass.mk_def w₂,
      relFundamentalGroup_mul_mk, RelHomotopyClass.mk_def, RelHomotopyClass.mk_def,
      RelHomotopyClass.mk_def]
    change FundamentalGroup.fromPath
        (_root_.Path.Homotopic.Quotient.mk (walkToPath (w₁.append w₂).reverse)) =
      FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w₁.reverse)) *
        FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w₂.reverse))
    rw [Walk.reverse_append, FundamentalGroup.mul_def]
    exact congrArg FundamentalGroup.fromPath
      (Quotient.sound (walkToPath_append w₂.reverse w₁.reverse))

theorem relFundamentalGroupToFundamentalGroup_def (G : SimpleGraph V) (x : V) (w : G.Walk x x) :
    G.relFundamentalGroupToFundamentalGroup x (RelHomotopyClass.mk w) =
      FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w.reverse)) := by
  rw [RelHomotopyClass.mk_def]; rfl

@[simp] theorem relFundamentalGroupToFundamentalGroup_mk (G : SimpleGraph V) (x : V)
    (w : G.Walk x x) :
    G.relFundamentalGroupToFundamentalGroup x (RelHomotopyClass.mk w) =
      (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w)))⁻¹ := by
  rw [relFundamentalGroupToFundamentalGroup_def, FundamentalGroup.inv_def]
  exact congrArg FundamentalGroup.fromPath
    ((Quotient.sound (walkToPath_reverse w)).trans (_root_.Path.Homotopic.Quotient.mk_symm _).symm)

/-- If `G` is connected, then `G.OneComplex` is path-connected. -/
theorem pathConnectedSpace_oneComplex_of_connected (hG : G.Connected) :
    PathConnectedSpace G.OneComplex := by
  obtain ⟨x⟩ := hG.nonempty
  have hjoin : ∀ z : G.OneComplex, Joined (G.vertexMap x) z := by
    intro z
    induction z using G.oneComplex_ind with
    | hv v => exact ⟨walkToPath (hG x v).some⟩
    | he e t _ =>
      let u := G.defaultOrientation.src e
      let seg : _root_.Path (G.vertexMap u) (G.edgeMap e t) :=
        { toFun := fun s ↦ G.edgeMap e ⟨s.1 * t.1, mul_nonneg s.2.1 t.2.1,
            by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
          continuous_toFun := (G.continuous_edgeMap e).comp (Continuous.subtype_mk (by fun_prop) _)
          source' := by simp [u]
          target' := by simp }
      exact ⟨(walkToPath (hG x u).some).trans seg⟩
  exact ⟨⟨G.vertexMap x⟩, fun a b ↦ (hjoin a).symm.trans (hjoin b)⟩

/-- `G.OneComplex` is path-connected if and only if `G` is connected. -/
theorem pathConnectedSpace_oneComplex_iff : PathConnectedSpace G.OneComplex ↔ G.Connected :=
  ⟨fun _ ↦ G.connectedSpace_oneComplex_iff.mp inferInstance,
    pathConnectedSpace_oneComplex_of_connected⟩

end WalkToPath

/-! ### 2. Tree Collapse and Homotopy Equivalence to a Wedge of Circles -/

section TreeCollapse

variable {V : Type u} {G T : SimpleGraph V}

private lemma unitToCircle_isQuotientMap : Topology.IsQuotientMap TauCeti.unitToCircle :=
  (TauCeti.unitToCircle.continuous.isClosedMap).isQuotientMap
    TauCeti.unitToCircle.continuous TauCeti.unitToCircle_surjective

private lemma path_homotopy_toCircle {γ₁ γ₂ : _root_.Path (1 : Circle) 1}
    (H : γ₁.Homotopy γ₂) :
    ∃ F : (γ₁.toCircle).HomotopyRel (γ₂.toCircle) {1},
      ∀ s t, F (s, TauCeti.unitToCircle t) = H (s, t) := by
  have hF : ∀ (s : unitInterval) (a b : unitInterval),
      TauCeti.unitToCircle a = TauCeti.unitToCircle b → H (s, a) = H (s, b) := by
    intro s a b hab
    rcases TauCeti.eq_or_of_unitToCircle_eq hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let F₀ : (γ₁.toCircle).Homotopy (γ₂.toCircle) :=
    unitToCircle_isQuotientMap.liftHomotopy H.toHomotopy hF
      (fun t ↦ _root_.Path.toCircle_unitToCircle γ₁ t)
      (fun t ↦ _root_.Path.toCircle_unitToCircle γ₂ t)
  refine ⟨⟨F₀, fun s z hz ↦ ?_⟩, fun s t ↦
    unitToCircle_isQuotientMap.liftHomotopy_apply H.toHomotopy hF _ _ s t⟩
  rw [Set.mem_singleton_iff.mp hz]
  have h0 : F₀ (s, TauCeti.unitToCircle 0) = H (s, 0) :=
    unitToCircle_isQuotientMap.liftHomotopy_apply H.toHomotopy hF _ _ s 0
  have h1 : γ₁.toCircle 1 = 1 := γ₁.toCircle_one
  rw [TauCeti.unitToCircle_zero, H.source] at h0
  exact h0.trans h1.symm

/-- Quotient map collapsing all vertices and all `T`-edges of `G.OneComplex` to the basepoint of
the wedge sum of circles indexed by `(G.coTree T).edgeSet`, and wrapping each co-tree chord
onto its corresponding circle. -/
def coTreeCollapseMap (hTG : T ≤ G) (hT : T.IsTree) :
    C(G.OneComplex, TauCeti.WedgeSum fun _ : (G.coTree T).edgeSet ↦ (1 : Circle)) :=
  let _ := hTG; let _ := hT
  ⟨G.descend (fun _ ↦ TauCeti.WedgeSum.base _)
    (fun e t ↦ by
      classical
      exact if he : e.1 ∈ (G.coTree T).edgeSet then
        TauCeti.WedgeSum.incl _ ⟨e.1, he⟩ (TauCeti.unitToCircle t)
      else TauCeti.WedgeSum.base _)
    (fun _ ↦ by classical split_ifs <;> simp)
    (fun _ ↦ by classical split_ifs <;> simp),
  G.continuous_descend _ _ _ _ fun e ↦ by
    classical
    split_ifs
    · exact (TauCeti.WedgeSum.incl _ _).continuous.comp TauCeti.unitToCircle.continuous
    · exact continuous_const⟩

@[simp] theorem coTreeCollapseMap_vertexMap (hTG : T ≤ G) (hT : T.IsTree) (v : V) :
    coTreeCollapseMap hTG hT (G.vertexMap v) = TauCeti.WedgeSum.base _ := rfl

theorem coTreeCollapseMap_edgeMap_of_mem_coTree (hTG : T ≤ G) (hT : T.IsTree)
    {e : G.edgeSet} (he : e.1 ∈ (G.coTree T).edgeSet) (t : unitInterval) :
    coTreeCollapseMap hTG hT (G.edgeMap e t) =
      TauCeti.WedgeSum.incl _ ⟨e.1, he⟩ (TauCeti.unitToCircle t) := by
  classical
  dsimp only [coTreeCollapseMap, ContinuousMap.coe_mk]
  rw [G.descend_edgeMap, dite_eq_left he]

theorem coTreeCollapseMap_edgeMap_of_notMem_coTree (hTG : T ≤ G) (hT : T.IsTree)
    {e : G.edgeSet} (he : e.1 ∉ (G.coTree T).edgeSet) (t : unitInterval) :
    coTreeCollapseMap hTG hT (G.edgeMap e t) = TauCeti.WedgeSum.base _ := by
  classical
  dsimp only [coTreeCollapseMap, ContinuousMap.coe_mk]
  rw [G.descend_edgeMap, dite_eq_right he]

/-- Fundamental loop in `G.OneComplex` based at `G.vertexMap x` associated to a co-tree chord `e`:
follows the unique `T`-path from `x` to `src e`, crosses `e`, and returns along the reversed
unique `T`-path from `x` to `dst e`. -/
def coTreeChordLoop (hTG : T ≤ G) (hT : T.IsTree) (x : V) (e : (G.coTree T).edgeSet) :
    _root_.Path (G.vertexMap x) (G.vertexMap x) :=
  let e' : G.edgeSet := ⟨e.1, edgeSet_mono (coTree_le G T) e.2⟩
  let u := G.defaultOrientation.src e'
  let v := G.defaultOrientation.dst e'
  ((walkToPath ((hT.uniquePath x u).mapLe hTG)).trans
    (edgePath (G.defaultOrientation.adj_src_dst e'))).trans
    (walkToPath ((hT.uniquePath x v).mapLe hTG)).symm

/-- Continuous map from the wedge sum of circles indexed by `(G.coTree T).edgeSet` to
`G.OneComplex`, sending each circle around `coTreeChordLoop`. -/
def wedgeCircleToOneComplex (hTG : T ≤ G) (hT : T.IsTree) (x : V) :
    C(TauCeti.WedgeSum fun _ : (G.coTree T).edgeSet ↦ (1 : Circle), G.OneComplex) :=
  TauCeti.WedgeSum.lift (fun e ↦ (coTreeChordLoop hTG hT x e).toCircle) (G.vertexMap x)
    fun e ↦ (coTreeChordLoop hTG hT x e).toCircle_one

@[simp] theorem wedgeCircleToOneComplex_base (hTG : T ≤ G) (hT : T.IsTree) (x : V) :
    wedgeCircleToOneComplex hTG hT x (TauCeti.WedgeSum.base _) = G.vertexMap x :=
  TauCeti.WedgeSum.lift_base _ _ _

@[simp] theorem wedgeCircleToOneComplex_incl (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    (e : (G.coTree T).edgeSet) (z : Circle) :
    wedgeCircleToOneComplex hTG hT x (TauCeti.WedgeSum.incl _ e z) =
      (coTreeChordLoop hTG hT x e).toCircle z := by
  dsimp only [wedgeCircleToOneComplex]
  exact TauCeti.WedgeSum.lift_incl (fun e ↦ (coTreeChordLoop hTG hT x e).toCircle)
    (G.vertexMap x) (fun e ↦ (coTreeChordLoop hTG hT x e).toCircle_one) e z

private lemma coTreeCollapseMap_edgePath_of_tree (hTG : T ≤ G) (hT : T.IsTree) {u v : V}
    (h : T.Adj u v) (t : unitInterval) :
    coTreeCollapseMap hTG hT (edgePath (hTG h) t) = TauCeti.WedgeSum.base _ := by
  have hnot : (⟨s(u, v), G.mem_edgeSet.mpr (hTG h)⟩ : G.edgeSet).1 ∉
      (G.coTree T).edgeSet := by
    simp [edgeSet_coTree, T.mem_edgeSet.mpr h]
  exact coTreeCollapseMap_edgeMap_of_notMem_coTree hTG hT hnot _

private lemma coTreeCollapseMap_walkToPath_mapLe (hTG : T ≤ G) (hT : T.IsTree) {u v : V}
    (w : T.Walk u v) (t : unitInterval) :
    coTreeCollapseMap hTG hT (walkToPath (w.mapLe hTG) t) = TauCeti.WedgeSum.base _ := by
  induction w generalizing t with
  | nil => simp [Walk.mapLe]
  | cons h q ih =>
    simp only [Walk.mapLe, Walk.map_cons, Hom.ofLE_apply, walkToPath_cons, _root_.Path.trans_apply]
    split_ifs
    · exact coTreeCollapseMap_edgePath_of_tree hTG hT h _
    · rw [← Walk.mapLe]; exact ih _

private lemma coTreeCollapseMap_comp_coTreeChordLoop (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    (e : (G.coTree T).edgeSet) (t : unitInterval) :
    coTreeCollapseMap hTG hT (coTreeChordLoop hTG hT x e t) =
      TauCeti.WedgeSum.incl _ e
        ((((_root_.Path.refl (1 : Circle)).trans Circle.expLoop).trans
          (_root_.Path.refl 1)) t) := by
  let e' : G.edgeSet := ⟨e.1, edgeSet_mono (coTree_le G T) e.2⟩
  let u := G.defaultOrientation.src e'
  let v := G.defaultOrientation.dst e'
  have he' : (⟨s(u, v), G.mem_edgeSet.mpr (G.defaultOrientation.adj_src_dst e')⟩ :
      G.edgeSet) = e' := Subtype.ext (G.defaultOrientation.mk_eq e')
  have hsrc : G.defaultOrientation.src
      ⟨s(u, v), G.mem_edgeSet.mpr (G.defaultOrientation.adj_src_dst e')⟩ = u := by rw [he']
  simp only [coTreeChordLoop, _root_.Path.trans_apply]
  split_ifs
  · simp only [coTreeCollapseMap_walkToPath_mapLe, _root_.Path.refl_apply,
      TauCeti.WedgeSum.incl_apply_self]
  · rw [edgePath_apply_of_src _ hsrc, he',
      coTreeCollapseMap_edgeMap_of_mem_coTree hTG hT e.2]
    congr 1
    exact (TauCeti.unitToCircle_apply _).trans (Circle.expLoop_apply _).symm
  · simp only [_root_.Path.symm_apply, Function.comp_apply, _root_.Path.refl_apply,
      TauCeti.WedgeSum.incl_apply_self]
    exact coTreeCollapseMap_walkToPath_mapLe hTG hT _ _

/-- `coTreeCollapseMap ∘ wedgeCircleToOneComplex` is homotopic to the identity relative to the
wedge point. -/
theorem coTreeCollapseMap_comp_wedgeCircleToOneComplex_homotopicRel (hTG : T ≤ G) (hT : T.IsTree)
    (x : V) :
    ((coTreeCollapseMap hTG hT).comp (wedgeCircleToOneComplex hTG hT x)).HomotopicRel
      (.id _) {TauCeti.WedgeSum.base _} := by
  let loop₀ : _root_.Path (1 : Circle) 1 :=
    ((_root_.Path.refl (1 : Circle)).trans Circle.expLoop).trans (_root_.Path.refl 1)
  have hhom : loop₀.Homotopic Circle.expLoop :=
    (_root_.Path.Homotopic.trans_refl _).trans (_root_.Path.Homotopic.refl_trans _)
  obtain ⟨K, hK⟩ := path_homotopy_toCircle hhom.some
  have hK1 : ∀ s, K (s, 1) = 1 := fun s ↦ (K.eq_fst s rfl).trans loop₀.toCircle_one
  let gbase : C(unitInterval, TauCeti.WedgeSum fun _ : (G.coTree T).edgeSet ↦ (1 : Circle)) :=
    .const _ (TauCeti.WedgeSum.base _)
  let fmap := TauCeti.WedgeSum.liftProd (x := fun _ : (G.coTree T).edgeSet ↦ (1 : Circle))
    (fun e ↦ (TauCeti.WedgeSum.incl (fun _ ↦ (1 : Circle)) e).comp K.toContinuousMap)
    gbase (fun e s ↦ by
      change TauCeti.WedgeSum.incl (fun _ ↦ (1 : Circle)) e (K (s, 1)) = TauCeti.WedgeSum.base _
      rw [hK1 s, TauCeti.WedgeSum.incl_apply_self])
  refine ⟨{ toContinuousMap := fmap
            map_zero_left w := by
              induction w using TauCeti.WedgeSum.ind with
              | base =>
                change fmap (0, TauCeti.WedgeSum.base _) = _
                rw [TauCeti.WedgeSum.liftProd_base]; simp [gbase]
              | incl e z =>
                obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
                change fmap (0, TauCeti.WedgeSum.incl _ e _) = _
                rw [TauCeti.WedgeSum.liftProd_incl]
                have h0 : K.toContinuousMap (0, TauCeti.unitToCircle t) = loop₀ t := by
                  change K (0, TauCeti.unitToCircle t) = _
                  rw [K.apply_zero, _root_.Path.toCircle_unitToCircle]
                simp only [ContinuousMap.comp_apply, h0, wedgeCircleToOneComplex_incl,
                  _root_.Path.toCircle_unitToCircle]
                exact (coTreeCollapseMap_comp_coTreeChordLoop hTG hT x e t).symm
            map_one_left w := by
              induction w using TauCeti.WedgeSum.ind with
              | base =>
                change fmap (1, TauCeti.WedgeSum.base _) = _
                rw [TauCeti.WedgeSum.liftProd_base]; simp [gbase]
              | incl e z =>
                obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
                change fmap (1, TauCeti.WedgeSum.incl _ e _) = _
                rw [TauCeti.WedgeSum.liftProd_incl]
                have h1 : K.toContinuousMap (1, TauCeti.unitToCircle t) =
                    TauCeti.unitToCircle t := by
                  change K (1, TauCeti.unitToCircle t) = _
                  rw [K.apply_one, _root_.Path.toCircle_unitToCircle]
                  exact (Circle.expLoop_apply t).trans (TauCeti.unitToCircle_apply t).symm
                simp only [ContinuousMap.comp_apply, h1, ContinuousMap.id_apply]
            prop' s w hw := by
              rw [Set.mem_singleton_iff.mp hw]
              change fmap (s, TauCeti.WedgeSum.base _) = _
              rw [TauCeti.WedgeSum.liftProd_base]; simp [gbase] }⟩

private lemma walkToPath_tree_uniquePath_homotopic (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    {u v : V} (hadj : T.Adj u v) (hdist : T.dist x v = T.dist x u + 1) :
    ((walkToPath ((hT.uniquePath x u).mapLe hTG)).trans (edgePath (hTG hadj))).Homotopic
      (walkToPath ((hT.uniquePath x v).mapLe hTG)) := by
  have hnot : v ∉ (hT.uniquePath x u).support := fun hmem ↦ by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem; omega
  have huniq : hT.uniquePath x v = (hT.uniquePath x u).append (.cons hadj .nil) :=
    (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath x u).concat hnot hadj)).symm
  rw [huniq]; simp only [Walk.mapLe, Walk.map_append]
  refine .trans ?_ (walkToPath_append _ _).symm
  refine _root_.Path.Homotopic.hcomp (.refl _) ?_
  change (edgePath (hTG hadj)).Homotopic ((edgePath (hTG hadj)).trans (_root_.Path.refl _))
  exact (_root_.Path.Homotopic.trans_refl _).symm

private lemma mk_projIcc {r t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (heq : r = t) :
    Set.projIcc (0 : ℝ) 1 zero_le_one r = ⟨t, h0, h1⟩ :=
  heq ▸ Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩

private lemma square_chord (G : SimpleGraph V) (x : V) {u v : V}
    (p₁ : _root_.Path (G.vertexMap x) (G.vertexMap u))
    (γ : _root_.Path (G.vertexMap u) (G.vertexMap v))
    (p₂ : _root_.Path (G.vertexMap x) (G.vertexMap v)) :
    ∃ F : C(unitInterval × unitInterval, G.OneComplex),
      (∀ t, F (0, t) = ((p₁.trans γ).trans p₂.symm) t) ∧
      (∀ t, F (1, t) = γ t) ∧ (∀ s, F (s, 0) = p₁ s) ∧ (∀ s, F (s, 1) = p₂ s) := by
  let a (s : ℝ) : ℝ := (1 - s) / 4
  let b (s : ℝ) : ℝ := (1 + s) / 2
  have hden : ∀ s : unitInterval, 0 < 1 + 3 * s.1 := fun s ↦ by linarith [s.2.1]
  let idx₁ (st : unitInterval × unitInterval) : unitInterval :=
    Set.projIcc 0 1 zero_le_one (st.1.1 + 4 * st.2.1)
  let idx₂ (st : unitInterval × unitInterval) : unitInterval :=
    Set.projIcc 0 1 zero_le_one ((4 * st.2.1 - (1 - st.1.1)) / (1 + 3 * st.1.1))
  let idx₃ (st : unitInterval × unitInterval) : unitInterval :=
    Set.projIcc 0 1 zero_le_one (2 + st.1.1 - 2 * st.2.1)
  let Ffun (st : unitInterval × unitInterval) : G.OneComplex :=
    if st.2.1 ≤ a st.1.1 then p₁ (idx₁ st)
    else if st.2.1 ≤ b st.1.1 then γ (idx₂ st) else p₂ (idx₃ st)
  have hs : Continuous (fun st : unitInterval × unitInterval ↦ (st.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun st : unitInterval × unitInterval ↦ (st.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hcont : Continuous Ffun := by
    refine continuous_if_le ht (by unfold a; fun_prop)
      (p₁.continuous.comp
        (continuous_projIcc.comp (hs.add (continuous_const.mul ht)))).continuousOn ?_ ?_
    · refine (continuous_if_le ht (by unfold b; fun_prop)
        (γ.continuous.comp (continuous_projIcc.comp (Continuous.div
          ((continuous_const.mul ht).sub (continuous_const.sub hs))
          (continuous_const.add (continuous_const.mul hs))
          fun st ↦ (hden st.1).ne'))).continuousOn
        (p₂.continuous.comp (continuous_projIcc.comp
          ((continuous_const.add hs).sub (continuous_const.mul ht)))).continuousOn
        fun st hstb ↦ ?_).continuousOn
      have h2 : idx₂ st = 1 := mk_projIcc zero_le_one le_rfl
        ((div_eq_one_iff_eq (hden st.1).ne').mpr (by dsimp [b] at hstb; linarith))
      have h3 : idx₃ st = 1 := mk_projIcc zero_le_one le_rfl (by dsimp [b] at hstb; linarith)
      change γ (idx₂ st) = p₂ (idx₃ st)
      rw [h2, h3, γ.target, p₂.target]
    · intro st hsta
      rw [ite_eq_left (hsta.le.trans (by dsimp [a, b]; linarith [st.1.2.1]))]
      have h1 : idx₁ st = 1 := mk_projIcc zero_le_one le_rfl (by dsimp [a] at hsta; linarith)
      have h2 : idx₂ st = 0 := mk_projIcc le_rfl zero_le_one
        (div_eq_zero_iff.mpr (Or.inl (by dsimp [a] at hsta; linarith)))
      rw [h1, h2, p₁.target, γ.source]
  refine ⟨⟨Ffun, hcont⟩, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · dsimp only [ContinuousMap.coe_mk, Ffun, a, b]
    rw [_root_.Path.trans_apply]
    by_cases ht1 : t.1 ≤ 1 / 4
    · rw [ite_eq_left (by simp; linarith), dite_eq_left (by linarith), _root_.Path.trans_apply,
        dite_eq_left (by linarith)]
      exact congrArg p₁ (mk_projIcc (by linarith [t.2.1]) (by linarith) (by simp; ring))
    · by_cases ht2 : t.1 ≤ 1 / 2
      · rw [ite_eq_right (by simp; linarith), ite_eq_left (by simp; linarith), dite_eq_left ht2,
          _root_.Path.trans_apply, dite_eq_right (by linarith)]
        exact congrArg γ (mk_projIcc (by linarith) (by linarith) (by simp; ring))
      · rw [ite_eq_right (by simp; linarith), ite_eq_right (by simp; linarith), dite_eq_right ht2,
          _root_.Path.symm_apply]
        exact congrArg p₂ (mk_projIcc (by linarith [t.2.2]) (by linarith) (by simp; ring))
  · dsimp only [ContinuousMap.coe_mk, Ffun]
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left (by simp [a]),
        show idx₁ (1, 0) = 1 from mk_projIcc zero_le_one le_rfl (by simp), p₁.target, γ.source]
    · have hgt : ¬ (t.1 ≤ a (1 : unitInterval).1) := by
        simpa [a] using unitInterval.pos_iff_ne_zero.mpr ht0
      rw [ite_eq_right hgt, ite_eq_left (by dsimp [b]; linarith [t.2.2]),
        show idx₂ (1, t) = t from mk_projIcc t.2.1 t.2.2 (by simp; ring)]
  · dsimp only [ContinuousMap.coe_mk, Ffun]
    rw [ite_eq_left (by simp [a]; linarith [s.2.2]),
      show idx₁ (s, 0) = s from mk_projIcc s.2.1 s.2.2 (by simp)]
  · dsimp only [ContinuousMap.coe_mk, Ffun]
    by_cases hs1 : s = 1
    · subst hs1
      rw [ite_eq_right (by simp [a]), ite_eq_left (by simp [b]),
        show idx₂ (1, 1) = 1 from mk_projIcc zero_le_one le_rfl (by simp; norm_num),
        γ.target, p₂.target]
    · have hlt1 : s.1 < 1 := unitInterval.lt_one_iff_ne_one.mpr hs1
      rw [ite_eq_right (by simp [a]; linarith [s.2.1]), ite_eq_right (by simp [b]; linarith),
        show idx₃ (s, 1) = s from mk_projIcc s.2.1 s.2.2 (by simp)]

private lemma glue_half_square {X : Type*} [TopologicalSpace X] {a u v : X}
    {p₁ : _root_.Path a u} {p₂ : _root_.Path a v} (L R : C(unitInterval × unitInterval, X))
    (hLR : ∀ t, L (1, t) = R (0, t)) (hL0 : ∀ s, L (s, 0) = a) (hL1 : ∀ s, L (s, 1) = a)
    (hR0 : ∀ s, R (s, 0) = p₁ s) (hR1 : ∀ s, R (s, 1) = p₂ s) :
    ∃ F : C(unitInterval × unitInterval, X),
      (∀ t, F (0, t) = L (0, t)) ∧ (∀ t, F (1, t) = R (1, t)) ∧
      (∀ s, F (s, 0) = ((_root_.Path.refl a).trans p₁) s) ∧
      (∀ s, F (s, 1) = ((_root_.Path.refl a).trans p₂) s) := by
  let j₁ (s : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * s.1)
  let j₂ (s : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * s.1 - 1)
  have hcont : Continuous (fun st : unitInterval × unitInterval ↦
      if st.1.1 ≤ (1 / 2 : ℝ) then L (j₁ st.1, st.2) else R (j₂ st.1, st.2)) := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
      (L.continuous.comp ((continuous_projIcc.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)).continuousOn
      (R.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const)).prodMk continuous_snd)).continuousOn fun st hst ↦ ?_
    rw [show j₁ st.1 = 1 by simp [j₁, hst], show j₂ st.1 = 0 by simp [j₂, hst], hLR]
  have hj₂_eq : ∀ (s : unitInterval) (hs : ¬ s.1 ≤ (1 / 2 : ℝ)),
      j₂ s = ⟨2 * s.1 - 1, by linarith [not_le.mp hs], by linarith [s.2.2]⟩ := fun s hs ↦
    Set.projIcc_of_mem zero_le_one ⟨by linarith [not_le.mp hs], by linarith [s.2.2]⟩
  refine ⟨⟨_, hcont⟩, fun t ↦ by simp [j₁], fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · dsimp only [ContinuousMap.coe_mk]
    rw [ite_eq_right (by norm_num), show j₂ 1 = 1 by simp [j₂]; norm_num]
  · dsimp only [ContinuousMap.coe_mk]; rw [_root_.Path.trans_apply]
    split_ifs with hs
    · exact hL0 _
    · rw [hj₂_eq s hs]; exact hR0 _
  · dsimp only [ContinuousMap.coe_mk]; rw [_root_.Path.trans_apply]
    split_ifs with hs
    · exact hL1 _
    · rw [hj₂_eq s hs]; exact hR1 _

private lemma edgeSquare_exists (hTG : T ≤ G) (hT : T.IsTree) (x : V) (e : G.edgeSet) :
    ∃ F : C(unitInterval × unitInterval, G.OneComplex),
      (∀ t, F (0, t) = (wedgeCircleToOneComplex hTG hT x)
        (coTreeCollapseMap hTG hT (G.edgeMap e t))) ∧
      (∀ t, F (1, t) = G.edgeMap e t) ∧
      (∀ s, F (s, 0) = ((_root_.Path.refl (G.vertexMap x)).trans
        (walkToPath ((hT.uniquePath x (G.defaultOrientation.src e)).mapLe hTG))) s) ∧
      (∀ s, F (s, 1) = ((_root_.Path.refl (G.vertexMap x)).trans
        (walkToPath ((hT.uniquePath x (G.defaultOrientation.dst e)).mapLe hTG))) s) := by
  classical
  let u := G.defaultOrientation.src e
  let v := G.defaultOrientation.dst e
  have hadjG : G.Adj u v := G.defaultOrientation.adj_src_dst e
  have he_eq : (⟨s(u, v), G.mem_edgeSet.mpr hadjG⟩ : G.edgeSet) = e :=
    Subtype.ext (G.defaultOrientation.mk_eq e)
  have hedge_apply : ∀ t, edgePath hadjG t = G.edgeMap e t := fun t ↦ by
    rw [edgePath_apply_of_src _ (by rw [he_eq])]
    exact congrFun (congrArg G.edgeMap he_eq) t
  let p₁ := walkToPath ((hT.uniquePath x u).mapLe hTG)
  let p₂ := walkToPath ((hT.uniquePath x v).mapLe hTG)
  by_cases hec : e.1 ∈ (G.coTree T).edgeSet
  · obtain ⟨R, hR0, hR1, hRl, hRr⟩ := square_chord G x p₁ (edgePath hadjG) p₂
    let L : C(unitInterval × unitInterval, G.OneComplex) :=
      ⟨fun st ↦ R (0, st.2), R.continuous.comp (continuous_const.prodMk continuous_snd)⟩
    have hL0 : ∀ s, L (s, 0) = G.vertexMap x := fun _ ↦ (hR0 0).trans (by simp [p₁])
    have hL1 : ∀ s, L (s, 1) = G.vertexMap x := fun _ ↦ (hR0 1).trans (by simp [p₂])
    obtain ⟨F, h0, h1, hl, hr⟩ := glue_half_square L R (fun _ ↦ rfl) hL0 hL1 hRl hRr
    refine ⟨F, fun t ↦ (h0 t).trans ?_, fun t ↦ (h1 t).trans ((hR1 t).trans (hedge_apply t)),
      hl, hr⟩
    rw [coTreeCollapseMap_edgeMap_of_mem_coTree hTG hT hec t, wedgeCircleToOneComplex_incl,
      _root_.Path.toCircle_unitToCircle]
    exact hR0 t
  · have hTadj : T.Adj u v := by
      by_contra hnot
      apply hec
      rw [edgeSet_coTree]
      refine ⟨e.2, fun ht ↦ hnot ?_⟩
      rwa [← G.defaultOrientation.mk_eq e, T.mem_edgeSet] at ht
    have hstep : ∀ {a b : V} (hab : T.Adj a b) (hdist : T.dist x b = T.dist x a + 1),
        ∃ F : C(unitInterval × unitInterval, G.OneComplex),
          (∀ t, F (0, t) = G.vertexMap x) ∧
          (∀ t, F (1, t) = edgePath (hTG hab) t) ∧
          (∀ s, F (s, 0) = ((_root_.Path.refl (G.vertexMap x)).trans
            (walkToPath ((hT.uniquePath x a).mapLe hTG))) s) ∧
          (∀ s, F (s, 1) = ((_root_.Path.refl (G.vertexMap x)).trans
            (walkToPath ((hT.uniquePath x b).mapLe hTG))) s) := by
      intro a b hab hdist
      let qa := walkToPath ((hT.uniquePath x a).mapLe hTG)
      let qb := walkToPath ((hT.uniquePath x b).mapLe hTG)
      obtain ⟨R, hR0, hR1, hRl, hRr⟩ := square_chord G x qa (edgePath (hTG hab)) qb
      have hhom : ((qa.trans (edgePath (hTG hab))).trans qb.symm).Homotopic
          (_root_.Path.refl (G.vertexMap x)) := by
        have h1 : (qa.trans (edgePath (hTG hab))).Homotopic qb :=
          walkToPath_tree_uniquePath_homotopic hTG hT x hab hdist
        have h2 : (qb.trans qb.symm).Homotopic (_root_.Path.refl (G.vertexMap x)) :=
          _root_.Path.Homotopic.Quotient.exact (by simp)
        exact (_root_.Path.Homotopic.hcomp h1 (.refl _)).trans h2
      obtain ⟨K⟩ := hhom
      let L : C(unitInterval × unitInterval, G.OneComplex) :=
        ⟨fun st ↦ K (unitInterval.symm st.1, st.2),
          K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            continuous_snd)⟩
      obtain ⟨F, h0, h1, hl, hr⟩ := glue_half_square L R
        (fun t ↦ by
          change K (unitInterval.symm 1, t) = R (0, t)
          rw [unitInterval.symm_one, K.apply_zero, hR0 t]
          rfl)
        (fun s ↦ K.source (unitInterval.symm s))
        (fun s ↦ K.target (unitInterval.symm s))
        hRl hRr
      exact ⟨F, fun t ↦ (h0 t).trans (by simp [L]), fun t ↦ (h1 t).trans (hR1 t), hl, hr⟩
    rcases hT.dist_eq_dist_add_one_of_adj x hTadj with hdu | hdv
    · obtain ⟨F, h0, h1, hl, hr⟩ := hstep hTadj.symm hdu
      refine ⟨⟨fun st ↦ F (st.1, unitInterval.symm st.2), F.continuous.comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,
        fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
      · rw [coTreeCollapseMap_edgeMap_of_notMem_coTree hTG hT hec, wedgeCircleToOneComplex_base]
        exact h0 _
      · dsimp only [ContinuousMap.coe_mk]
        have he_symm : edgePath (hTG hTadj.symm) = edgePath hadjG.symm := rfl
        rw [h1, he_symm, edgePath_symm hadjG, _root_.Path.symm_apply]
        change edgePath hadjG (unitInterval.symm (unitInterval.symm t)) = G.edgeMap e t
        rw [unitInterval.symm_symm, hedge_apply]
      · dsimp only [ContinuousMap.coe_mk]; rw [unitInterval.symm_zero]; exact hr s
      · dsimp only [ContinuousMap.coe_mk]; rw [unitInterval.symm_one]; exact hl s
    · obtain ⟨F, h0, h1, hl, hr⟩ := hstep hTadj hdv
      refine ⟨F, fun t ↦ ?_, fun t ↦ (h1 t).trans (hedge_apply t), hl, hr⟩
      rw [coTreeCollapseMap_edgeMap_of_notMem_coTree hTG hT hec, wedgeCircleToOneComplex_base]
      exact h0 t

/-- `wedgeCircleToOneComplex ∘ coTreeCollapseMap` is homotopic to the identity relative to
`G.vertexMap x`. -/
theorem wedgeCircleToOneComplex_comp_coTreeCollapseMap_homotopicRel (hTG : T ≤ G) (hT : T.IsTree)
    (x : V) :
    ((wedgeCircleToOneComplex hTG hT x).comp (coTreeCollapseMap hTG hT)).HomotopicRel
      (.id G.OneComplex) {G.vertexMap x} := by
  let qm : C(WithTopology V ⊥ ⊕ G.EdgeIntervals, G.OneComplex) :=
    ⟨G.mkWith G.defaultOrientation, G.continuous_mkWith G.defaultOrientation⟩
  have hqm : Topology.IsQuotientMap qm := G.isQuotientMap_mkWith G.defaultOrientation
  let F_E (e : G.edgeSet) := (edgeSquare_exists hTG hT x e).choose
  have hF_E := fun e ↦ (edgeSquare_exists hTG hT x e).choose_spec
  let treePath (v : V) : _root_.Path (G.vertexMap x) (G.vertexMap v) :=
    (_root_.Path.refl (G.vertexMap x)).trans (walkToPath ((hT.uniquePath x v).mapLe hTG))
  let Fdom : C(unitInterval × (WithTopology V ⊥ ⊕ G.EdgeIntervals), G.OneComplex) :=
    ⟨fun p ↦ match p.2 with
      | .inl v => treePath v.ofTopology p.1 | .inr ⟨e, t⟩ => F_E e (p.1, t),
      continuous_iff_continuousAt.mpr
        fun (⟨s, a⟩ : unitInterval × (WithTopology V ⊥ ⊕ G.EdgeIntervals)) ↦ by
        rcases a with v | ⟨e, t⟩
        · have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ
              (Sum.inl '' ({v} : Set (WithTopology V ⊥)))) := isOpen_univ.prod
            ((@IsOpenEmbedding.inl (WithTopology V ⊥) G.EdgeIntervals _ _).isOpenMap _
              (isOpen_discrete _))
          refine ((treePath v.ofTopology).continuous.comp continuous_fst).continuousAt
            |>.congr_of_eventuallyEq (Filter.eventually_of_mem
              (hopen.mem_nhds ⟨trivial, v, rfl, rfl⟩) ?_)
          rintro ⟨s', _⟩ ⟨-, w, hw, rfl⟩; rw [Set.mem_singleton_iff.mp hw]; rfl
        · have hemb : IsOpenEmbedding (fun t' : unitInterval ↦
              (Sum.inr (⟨e, t'⟩ : G.EdgeIntervals) : WithTopology V ⊥ ⊕ G.EdgeIntervals)) :=
            IsOpenEmbedding.inr.comp (IsOpenEmbedding.sigmaMk (i := e))
          let coord : WithTopology V ⊥ ⊕ G.EdgeIntervals → unitInterval :=
            fun | .inl _ => 0 | .inr q => q.2
          have hcoord : ContinuousAt coord (.inr ⟨e, t⟩) :=
            (hemb.continuousAt_iff (x := t)).mp continuous_id.continuousAt
          refine ((F_E e).continuous.continuousAt.comp₂ continuous_fst.continuousAt
            (ContinuousAt.comp (f := Prod.snd) hcoord
              continuous_snd.continuousAt)).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isOpen_univ.prod hemb.isOpen_range).mem_nhds
                ⟨trivial, t, rfl⟩) ?_)
          rintro ⟨s', _⟩ ⟨-, t', rfl⟩; rfl⟩
  have hfib : ∀ (s : unitInterval) (a b : WithTopology V ⊥ ⊕ G.EdgeIntervals),
      qm a = qm b → Fdom (s, a) = Fdom (s, b) := by
    have hrep : ∀ (s : unitInterval) (a : WithTopology V ⊥ ⊕ G.EdgeIntervals) (v : V),
        G.IsVertexRep G.defaultOrientation a v → Fdom (s, a) = treePath v s := by
      rintro s (⟨u⟩ | ⟨e, t⟩) v ha
      · rw [G.isVertexRep_inl] at ha; subst ha; rfl
      · rcases (G.isVertexRep_inr _ _ _ _).mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hF_E e).2.2.1 s
        · exact (hF_E e).2.2.2 s
    intro s a b hab
    rcases (G.mkWith_eq_iff G.defaultOrientation).mp hab with rfl | ⟨v, ha, hb⟩
    · rfl
    · exact (hrep s a v ha).trans (hrep s b v hb).symm
  let F₀ : (((wedgeCircleToOneComplex hTG hT x).comp (coTreeCollapseMap hTG hT)).comp qm).Homotopy
      ((ContinuousMap.id G.OneComplex).comp qm) :=
    { toContinuousMap := Fdom
      map_zero_left := fun a ↦ match a with
        | .inl v =>
          (treePath v.ofTopology).source.trans (wedgeCircleToOneComplex_base hTG hT x).symm
        | .inr ⟨e, t⟩ => (hF_E e).1 t
      map_one_left := fun a ↦ match a with
        | .inl v => (treePath v.ofTopology).target
        | .inr ⟨e, t⟩ => (hF_E e).2.1 t }
  let H : ((wedgeCircleToOneComplex hTG hT x).comp (coTreeCollapseMap hTG hT)).Homotopy
      (.id G.OneComplex) := hqm.liftHomotopy F₀ hfib (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨⟨H, fun s z hz ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff.mp hz]
  have hrhs : ((wedgeCircleToOneComplex hTG hT x).comp (coTreeCollapseMap hTG hT))
      (G.vertexMap x) = G.vertexMap x := by simp
  change H (s, G.vertexMap x) = _; rw [hrhs]
  change H (s, qm (Sum.inl (WithTopology.toTopology ⊥ x))) = G.vertexMap x
  rw [hqm.liftHomotopy_apply]; change treePath x s = G.vertexMap x; simp [treePath]

/-- Homotopy equivalence between `G.OneComplex` and the wedge sum of circles indexed by
`(G.coTree T).edgeSet` for any spanning tree `T ≤ G`. -/
def oneComplexHomotopyEquivWedgeCircle (hTG : T ≤ G) (hT : T.IsTree) :
    G.OneComplex ≃ₕ TauCeti.WedgeSum fun _ : (G.coTree T).edgeSet ↦ (1 : Circle) :=
  let x := hT.nonempty.some
  { toFun := coTreeCollapseMap hTG hT
    invFun := wedgeCircleToOneComplex hTG hT x
    left_inv := (wedgeCircleToOneComplex_comp_coTreeCollapseMap_homotopicRel hTG hT x).homotopic
    right_inv := (coTreeCollapseMap_comp_wedgeCircleToOneComplex_homotopicRel hTG hT x).homotopic }

/-- For any spanning tree `T ≤ G` and basepoint `x : V`, the fundamental group
`FundamentalGroup G.OneComplex (G.vertexMap x)` is isomorphic to `FreeGroup (G.coTree T).edgeSet`.
-/
def fundamentalGroupOneComplexMulEquivCoTree (hTG : T ≤ G) (hT : T.IsTree) (x : V) :
    FundamentalGroup G.OneComplex (G.vertexMap x) ≃* FreeGroup (G.coTree T).edgeSet :=
  (FundamentalGroup.pointedHomotopyMulEquiv
    (coTreeCollapseMap_vertexMap hTG hT x)
    (wedgeCircleToOneComplex_base hTG hT x)
    (wedgeCircleToOneComplex_comp_coTreeCollapseMap_homotopicRel hTG hT x)
    (coTreeCollapseMap_comp_wedgeCircleToOneComplex_homotopicRel hTG hT x)).trans
    (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (G.coTree T).edgeSet)

@[simp] theorem fundamentalGroupOneComplexMulEquivCoTree_symm_of (hTG : T ≤ G) (hT : T.IsTree)
    (x : V) (e : (G.coTree T).edgeSet) :
    (fundamentalGroupOneComplexMulEquivCoTree hTG hT x).symm (FreeGroup.of e) =
      FundamentalGroup.fromPath
        (_root_.Path.Homotopic.Quotient.mk (coTreeChordLoop hTG hT x e)) := by
  rw [fundamentalGroupOneComplexMulEquivCoTree, MulEquiv.symm_trans_apply,
    ← TauCeti.WedgeSum.circleFundamentalGroupMulEquiv_expLoop e, MulEquiv.symm_apply_apply,
    FundamentalGroup.pointedHomotopyMulEquiv_symm_apply, FundamentalGroup.mapOfEq_comp]
  have hcomp : (wedgeCircleToOneComplex hTG hT x).comp (TauCeti.WedgeSum.incl _ e) =
      (coTreeChordLoop hTG hT x e).toCircle := ContinuousMap.ext fun z ↦ by
    simp [wedgeCircleToOneComplex_incl]
  rw [FundamentalGroup.mapOfEq_congr hcomp _ (coTreeChordLoop hTG hT x e).toCircle_one,
    Circle.mapOfEq_toCircle_expLoop]

/-- For a finite connected graph `G`, `FundamentalGroup G.OneComplex (G.vertexMap x)` is isomorphic
to the free group of rank `G.edgeFinset.card + 1 - Fintype.card V`. -/
theorem fundamentalGroupOneComplexEquivFreeGroupFin [Fintype V] [Fintype G.edgeSet]
    (hG : G.Connected) (x : V) :
    Nonempty (FundamentalGroup G.OneComplex (G.vertexMap x) ≃*
      FreeGroup (Fin (G.edgeFinset.card + 1 - Fintype.card V))) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_spanning_tree
  have : Fintype (G.coTree T).edgeSet := inferInstance
  have hcard : Fintype.card (G.coTree T).edgeSet = G.edgeFinset.card + 1 - Fintype.card V := by
    have h := card_edgeFinset_coTree_add_card_verts hTG hT
    rw [edgeFinset_card] at h
    omega
  exact ⟨(fundamentalGroupOneComplexMulEquivCoTree hTG hT x).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq hcard))⟩

/-- For any tree `T : SimpleGraph V`, the 1-complex `T.OneComplex` is simply connected. -/
theorem simplyConnectedSpace_oneComplex_of_isTree (hT : T.IsTree) :
    SimplyConnectedSpace T.OneComplex := by
  have : PathConnectedSpace T.OneComplex :=
    pathConnectedSpace_oneComplex_of_connected hT.connected
  obtain ⟨x⟩ := hT.nonempty
  have : Subsingleton (FreeGroup (T.coTree T).edgeSet) := ⟨fun a b ↦ by
    have h0 : ∀ g : FreeGroup (T.coTree T).edgeSet, g = 1 := fun g ↦ by
      induction g using FreeGroup.induction_on with
      | one => rfl
      | of e => exact absurd e.2 (by simp)
      | inv_of e _ => exact absurd e.2 (by simp)
      | mul _ _ h₁ h₂ => simp [h₁, h₂]
    exact (h0 a).trans (h0 b).symm⟩
  have : Subsingleton (FundamentalGroup T.OneComplex (T.vertexMap x)) :=
    (fundamentalGroupOneComplexMulEquivCoTree le_rfl hT x).toEquiv.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (T.vertexMap x)

private lemma uniquePath_symm (hT : T.IsTree) (x v : V) :
    hT.uniquePath v x = (hT.uniquePath x v).reverse :=
  (hT.uniquePath_eq_of_isPath (hT.uniquePath_isPath x v).reverse).symm

private lemma walk_relHomotopic_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (w : T.Walk u v) : w.RelHomotopic (fun _ ↦ False) (hT.uniquePath u v) := by
  classical
  induction w with
  | nil => rw [← hT.uniquePath_eq_of_isPath .nil]; exact .refl _
  | @cons a b c hadj q ih =>
    refine (Walk.RelHomotopic.append_left (.cons hadj .nil) ih).trans ?_
    change (Walk.cons hadj (hT.uniquePath b c)).RelHomotopic (fun _ ↦ False) (hT.uniquePath a c)
    by_cases ha : a ∈ (hT.uniquePath b c).support
    · let p := (hT.uniquePath b c).takeUntil a ha
      let r := (hT.uniquePath b c).dropUntil a ha
      have hspec : hT.uniquePath b c = p.append r := ((hT.uniquePath b c).take_spec ha).symm
      have hp_eq : p = .cons hadj.symm .nil :=
        (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath b c).takeUntil ha)).trans
          (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons .nil (by simp [hadj.ne.symm]))).symm
      have hr_eq : r = hT.uniquePath a c :=
        hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath b c).dropUntil ha)
      rw [show Walk.cons hadj (hT.uniquePath b c) = .cons hadj (.cons hadj.symm r) by
        rw [hspec, hp_eq]; rfl, ← hr_eq]
      simpa using Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False) .nil hadj r
    · rw [← hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath b c).cons ha)]; exact .refl _

private def coTreeChordWalk (hTG : T ≤ G) (hT : T.IsTree) (x : V) (e : (G.coTree T).edgeSet) :
    G.Walk x x :=
  let e' : G.edgeSet := ⟨e.1, edgeSet_mono (coTree_le G T) e.2⟩
  ((hT.uniquePath x (G.defaultOrientation.src e')).mapLe hTG).append
    (.cons (G.defaultOrientation.adj_src_dst e')
      ((hT.uniquePath (G.defaultOrientation.dst e') x).mapLe hTG))

private lemma walkToPath_coTreeChordWalk_homotopic (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    (e : (G.coTree T).edgeSet) :
    (walkToPath (coTreeChordWalk hTG hT x e)).Homotopic (coTreeChordLoop hTG hT x e) := by
  let e' : G.edgeSet := ⟨e.1, edgeSet_mono (coTree_le G T) e.2⟩
  refine (walkToPath_append _ _).trans ((_root_.Path.Homotopic.trans_assoc _ _ _).symm.trans
    (_root_.Path.Homotopic.hcomp (.refl _) ?_))
  rw [uniquePath_symm hT x (G.defaultOrientation.dst e'), ← Walk.reverse_mapLe]
  exact walkToPath_reverse _

private lemma fundamentalGroupOneComplex_mapLe_trivial (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    (w : T.Walk x x) :
    fundamentalGroupOneComplexMulEquivCoTree hTG hT x
      (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
        (walkToPath (w.mapLe hTG)))) = 1 := by
  rw [fundamentalGroupOneComplexMulEquivCoTree, MulEquiv.trans_apply,
    FundamentalGroup.pointedHomotopyMulEquiv_apply]
  have hkill : FundamentalGroup.mapOfEq (coTreeCollapseMap hTG hT)
      (coTreeCollapseMap_vertexMap hTG hT x)
      (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
        (walkToPath (w.mapLe hTG)))) = 1 := by
    rw [FundamentalGroup.mapOfEq_fromPath_eq_one_iff, show (walkToPath (w.mapLe hTG)).map
      (coTreeCollapseMap hTG hT).continuous = _root_.Path.refl _ by
      ext t; exact (coTreeCollapseMap_walkToPath_mapLe hTG hT w t).trans
        (coTreeCollapseMap_vertexMap hTG hT x).symm]
  rw [hkill, map_one]

private lemma relFundamentalGroup_bijective_conj_aux (hTG : T ≤ G) (hT : T.IsTree) (x : V)
    (ψ : FreeGroup (G.coTree T).edgeSet →* RelFundamentalGroup G (fun _ ↦ False) x)
    (hψ : ∀ e : (G.coTree T).edgeSet,
      ψ (FreeGroup.of e) = RelHomotopyClass.mk (coTreeChordWalk hTG hT x e).reverse)
    {u v : V} (w : G.Walk u v) :
    ψ (fundamentalGroupOneComplexMulEquivCoTree hTG hT x
      (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
        (walkToPath (((hT.uniquePath x u).mapLe hTG).append
          (w.append ((hT.uniquePath v x).mapLe hTG))))))) =
      (RelHomotopyClass.mk (((hT.uniquePath x u).mapLe hTG).append
        (w.append ((hT.uniquePath v x).mapLe hTG))))⁻¹ := by
  classical
  let eqv := fundamentalGroupOneComplexMulEquivCoTree hTG hT x
  let Φ : FundamentalGroup G.OneComplex (G.vertexMap x) →*
      RelFundamentalGroup G (fun _ ↦ False) x := ψ.comp eqv.toMonoidHom
  change Φ _ = _
  induction w with
  | @nil u' =>
    have hTrel : ((hT.uniquePath x u').append (hT.uniquePath u' x)).RelHomotopic
        (fun _ ↦ False) .nil := by
      rw [uniquePath_symm hT x u']; exact Walk.RelHomotopic.self_append_reverse _
    have hGrel : (((hT.uniquePath x u').mapLe hTG).append
        ((Walk.nil).append ((hT.uniquePath u' x).mapLe hTG))).RelHomotopic
        (fun _ ↦ False) .nil := by
      simpa [Walk.mapLe, Walk.map_append] using
        hTrel.map (D := fun _ ↦ False) (Hom.ofLE hTG) (fun _ hc ↦ hc.elim)
    have htop : eqv (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
        (walkToPath (((hT.uniquePath x u').mapLe hTG).append
          ((Walk.nil).append ((hT.uniquePath u' x).mapLe hTG)))))) = 1 := by
      simpa [Walk.mapLe, Walk.map_append] using fundamentalGroupOneComplex_mapLe_trivial hTG hT x
        ((hT.uniquePath x u').append (hT.uniquePath u' x))
    rw [show Φ _ = ψ (eqv _) from rfl, htop, map_one,
      RelHomotopyClass.mk_eq_mk_iff.mpr hGrel, ← relFundamentalGroup_one x, inv_one]
  | @cons a b c hadj q ih =>
    let pa := (hT.uniquePath x a).mapLe hTG; let pb := (hT.uniquePath x b).mapLe hTG
    let pbx := (hT.uniquePath b x).mapLe hTG; let pcx := (hT.uniquePath c x).mapLe hTG
    have hpb_rev : pbx = pb.reverse := by simp [pb, pbx, uniquePath_symm hT x b]
    let step := pa.append ((Walk.cons hadj .nil).append pbx)
    let tail := pb.append (q.append pcx)
    have hsplit : (pa.append ((Walk.cons hadj q).append pcx)).RelHomotopic
        (fun _ ↦ False) (step.append tail) := by
      have hs0 : (pbx.append pb).RelHomotopic (fun _ ↦ False) .nil := by
        simpa [hpb_rev, Walk.reverse_reverse] using
          Walk.RelHomotopic.self_append_reverse (C := fun _ ↦ False) pb.reverse
      have hs1 : (Walk.cons hadj q).RelHomotopic (fun _ ↦ False)
          ((Walk.cons hadj .nil).append ((pbx.append pb).append q)) := by
        simpa [Walk.append_assoc] using ((hs0.symm).append_right q).append_left (.cons hadj .nil)
      have hs2 := (hs1.append_right pcx).append_left pa
      dsimp only [step, tail] at hs2 ⊢
      simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hs2
    have hpath_split : (walkToPath (pa.append ((Walk.cons hadj q).append pcx))).Homotopic
        ((walkToPath step).trans (walkToPath tail)) :=
      (walkToPath_homotopic_of_relHomotopic_false hsplit).trans (walkToPath_append step tail)
    have hstep_eq : Φ (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
        (walkToPath step))) = (RelHomotopyClass.mk step)⁻¹ := by
      by_cases hTadj : T.Adj a b
      · have htree : (pa.append ((Walk.cons hadj .nil).append pbx)).RelHomotopic
            (fun _ ↦ False) .nil := by
          have h1 := ((walk_relHomotopic_uniquePath hT
            ((hT.uniquePath x a).append (.cons hTadj .nil))).append_right
            (hT.uniquePath b x)).trans (by
              rw [uniquePath_symm hT x b]; exact Walk.RelHomotopic.self_append_reverse _)
          have h2 := h1.map (D := fun _ ↦ False) (Hom.ofLE hTG) (fun _ hc ↦ hc.elim)
          rwa [Walk.map_append, Walk.map_append, Walk.map_cons, Walk.map_nil,
            ← Walk.append_assoc] at h2
        have htop : eqv (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk
            (walkToPath step))) = 1 := by
          rw [_root_.Path.Homotopic.Quotient.eq.mpr
            (walkToPath_homotopic_of_relHomotopic_false htree)]
          exact map_one eqv
        rw [show Φ _ = ψ (eqv _) from rfl, htop, map_one,
          RelHomotopyClass.mk_eq_mk_iff.mpr htree, ← relFundamentalGroup_one x, inv_one]
      · let e : (G.coTree T).edgeSet := ⟨s(a, b), by
          rw [edgeSet_coTree]; exact ⟨G.mem_edgeSet.mpr hadj, by simpa [T.mem_edgeSet] using hTadj⟩⟩
        let e' : G.edgeSet := ⟨e.1, edgeSet_mono (coTree_le G T) e.2⟩
        have hwalk_eq : ∀ {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
            (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
            ((hT.uniquePath x u₁).mapLe hTG).append
              ((Walk.cons h₁ .nil).append ((hT.uniquePath v₁ x).mapLe hTG)) =
            ((hT.uniquePath x u₂).mapLe hTG).append
              (.cons h₂ ((hT.uniquePath v₂ x).mapLe hTG)) := by
          intro _ _ _ _ hu hv _ _; subst hu; subst hv; rfl
        have hma : a ∈ e'.1 := Sym2.mem_mk_left a b
        have hmb : b ∈ e'.1 := Sym2.mem_mk_right a b
        by_cases hsrc : G.defaultOrientation.src e' = a
        · have hdst : G.defaultOrientation.dst e' = b :=
            ((G.defaultOrientation.mem_iff.mp hmb).resolve_left
              (fun h ↦ hadj.ne (hsrc.symm.trans h.symm))).symm
          have he_walk : step = coTreeChordWalk hTG hT x e :=
            hwalk_eq hsrc.symm hdst.symm hadj (G.defaultOrientation.adj_src_dst e')
          rw [he_walk, _root_.Path.Homotopic.Quotient.eq.mpr
              (walkToPath_coTreeChordWalk_homotopic hTG hT x e),
            ← fundamentalGroupOneComplexMulEquivCoTree_symm_of hTG hT x e]
          change ψ (eqv (eqv.symm (FreeGroup.of e))) = _
          rw [MulEquiv.apply_symm_apply, hψ, relFundamentalGroup_inv_mk]
        · have hsrc_b : G.defaultOrientation.src e' = b :=
            ((G.defaultOrientation.mem_iff.mp hmb).resolve_right fun hb ↦
              hsrc ((G.defaultOrientation.mem_iff.mp hma).resolve_right fun ha ↦
                hadj.ne (ha.trans hb.symm)).symm).symm
          have hdst_a : G.defaultOrientation.dst e' = a :=
            ((G.defaultOrientation.mem_iff.mp hma).resolve_left (Ne.symm hsrc)).symm
          have he_rev : step.reverse = coTreeChordWalk hTG hT x e := by
            have hpa_rev : pa.reverse = (hT.uniquePath a x).mapLe hTG := by
              simp [pa, uniquePath_symm hT x a]
            have hrev_step : step.reverse = ((hT.uniquePath x b).mapLe hTG).append
                ((Walk.cons hadj.symm .nil).append ((hT.uniquePath a x).mapLe hTG)) := by
              simp only [step, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil,
                Walk.nil_append, hpb_rev, Walk.reverse_reverse, hpa_rev, Walk.append_assoc]; rfl
            exact hrev_step.trans
              (hwalk_eq hsrc_b.symm hdst_a.symm hadj.symm (G.defaultOrientation.adj_src_dst e'))
          have hhom : (walkToPath step).Homotopic (coTreeChordLoop hTG hT x e).symm := by
            rw [← Walk.reverse_reverse step, he_rev]
            exact _root_.Path.Homotopic.Quotient.exact
              ((_root_.Path.Homotopic.Quotient.eq.mpr (walkToPath_reverse _)).trans
                (congrArg _root_.Path.Homotopic.Quotient.symm (_root_.Path.Homotopic.Quotient.eq.mpr
                  (walkToPath_coTreeChordWalk_homotopic hTG hT x e))))
          rw [_root_.Path.Homotopic.Quotient.eq.mpr hhom]
          change Φ ((FundamentalGroup.fromPath
            (_root_.Path.Homotopic.Quotient.mk (coTreeChordLoop hTG hT x e)))⁻¹) = _
          rw [map_inv, ← fundamentalGroupOneComplexMulEquivCoTree_symm_of hTG hT x e]
          change (ψ (eqv (eqv.symm (FreeGroup.of e))))⁻¹ = _
          rw [MulEquiv.apply_symm_apply, hψ, relFundamentalGroup_inv_mk,
            Walk.reverse_reverse, ← he_rev, relFundamentalGroup_inv_mk]
    rw [_root_.Path.Homotopic.Quotient.eq.mpr hpath_split]
    change Φ (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath tail)) *
      FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath step))) = _
    rw [map_mul, ih, hstep_eq, ← mul_inv_rev]
    change (RelHomotopyClass.mk step * RelHomotopyClass.mk tail)⁻¹ = _
    rw [relFundamentalGroup_mul_mk]
    exact congrArg Inv.inv (RelHomotopyClass.mk_eq_mk_iff.mpr hsplit).symm

/-- `relFundamentalGroupToFundamentalGroup G x` is bijective for every connected graph `G`. -/
theorem relFundamentalGroupToFundamentalGroup_bijective (hG : G.Connected) (x : V) :
    Function.Bijective (G.relFundamentalGroupToFundamentalGroup x) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_spanning_tree
  let eqv := fundamentalGroupOneComplexMulEquivCoTree hTG hT x
  let φ := G.relFundamentalGroupToFundamentalGroup x
  let ψ : FreeGroup (G.coTree T).edgeSet →* RelFundamentalGroup G (fun _ ↦ False) x :=
    FreeGroup.lift fun e ↦ RelHomotopyClass.mk (coTreeChordWalk hTG hT x e).reverse
  have hφ_chord : ∀ e : (G.coTree T).edgeSet,
      eqv (φ (RelHomotopyClass.mk (coTreeChordWalk hTG hT x e).reverse)) =
        FreeGroup.of e := fun e ↦ by
    rw [relFundamentalGroupToFundamentalGroup_def, Walk.reverse_reverse,
      _root_.Path.Homotopic.Quotient.eq.mpr (walkToPath_coTreeChordWalk_homotopic hTG hT x e),
      ← fundamentalGroupOneComplexMulEquivCoTree_symm_of hTG hT x e, MulEquiv.apply_symm_apply]
  have hsurj_comp : Function.Surjective (eqv.toMonoidHom.comp φ) := fun g ↦ by
    have hg : g ∈ (eqv.toMonoidHom.comp φ).range := by
      induction g using FreeGroup.induction_on with
      | one => exact one_mem _
      | of e => exact ⟨RelHomotopyClass.mk (coTreeChordWalk hTG hT x e).reverse, hφ_chord e⟩
      | inv_of e _ => exact inv_mem ⟨_, hφ_chord e⟩
      | mul _ _ h₁ h₂ => exact mul_mem h₁ h₂
    exact hg
  have hleft_inv : ∀ w : G.Walk x x,
      ψ (eqv (φ (RelHomotopyClass.mk w))) = RelHomotopyClass.mk w := fun w ↦ by
    have h0 : hT.uniquePath x x = .nil := (hT.uniquePath_eq_of_isPath .nil).symm
    have hinv_eq :
        ψ (eqv (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w)))) =
          (RelHomotopyClass.mk w)⁻¹ := by
      simpa [h0, Walk.mapLe] using relFundamentalGroup_bijective_conj_aux hTG hT x ψ
        (fun e ↦ FreeGroup.lift_apply_of) w
    rw [show φ (RelHomotopyClass.mk w) = _ from relFundamentalGroupToFundamentalGroup_mk G x w,
      map_inv, map_inv, hinv_eq, inv_inv]
  refine ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun wa wb h ↦ by
    rw [← RelHomotopyClass.mk_def wa, ← RelHomotopyClass.mk_def wb] at h ⊢
    rw [← hleft_inv wa, ← hleft_inv wb, h]) hab, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj_comp (eqv y)
  exact ⟨a, eqv.injective ha⟩

/-- Canonical isomorphism `RelFundamentalGroup G (fun _ ↦ False) x ≃* FundamentalGroup
G.OneComplex (G.vertexMap x)` for every connected graph `G` and base vertex `x`. -/
def relFundamentalGroupOneComplexMulEquiv (hG : G.Connected) (x : V) :
    RelFundamentalGroup G (fun _ ↦ False) x ≃* FundamentalGroup G.OneComplex (G.vertexMap x) :=
  MulEquiv.ofBijective (G.relFundamentalGroupToFundamentalGroup x)
    (relFundamentalGroupToFundamentalGroup_bijective hG x)

theorem relFundamentalGroupOneComplexMulEquiv_def (hG : G.Connected) (x : V) :
    relFundamentalGroupOneComplexMulEquiv hG x =
      MulEquiv.ofBijective (G.relFundamentalGroupToFundamentalGroup x)
        (relFundamentalGroupToFundamentalGroup_bijective hG x) := rfl

@[simp] theorem relFundamentalGroupOneComplexMulEquiv_mk (hG : G.Connected) (x : V)
    (w : G.Walk x x) :
    relFundamentalGroupOneComplexMulEquiv hG x (RelHomotopyClass.mk w) =
      (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (walkToPath w)))⁻¹ :=
  G.relFundamentalGroupToFundamentalGroup_mk x w

end TreeCollapse

/-! ### 3. Bounded-Cycle 2-Cell Complex -/

section BoundedCycle

/-- Family of attaching loops based at `G.vertexMap x` obtained by conjugating every cycle
`c : G.Walk v v` of length at most `j` by a chosen walk from `x` to `v`. -/
def boundedCycleLoops {V : Type u} {G : SimpleGraph V} (hG : G.Connected) (x : V) (j : ℕ) :
    (Σ v : V, {c : G.Walk v v // c.IsCycle ∧ c.length ≤ j}) →
      _root_.Path (G.vertexMap x) (G.vertexMap x)
  | ⟨v, c, _⟩ => walkToPath (((hG x v).some.append c).append (hG x v).some.reverse)

/-- The bounded-cycle 2-cell complex `|G|_2^{(j)}` obtained from `G.OneComplex` by attaching a
2-cell along a conjugate of every cycle in `G` of length at most `j`. -/
abbrev BoundedCycleComplex {V : Type u} {G : SimpleGraph V} (hG : G.Connected) (x : V) (j : ℕ) :
    Type u :=
  TauCeti.TwoCellAttachment (G.boundedCycleLoops hG x j)

namespace BoundedCycleComplex

/-- Canonical closed inclusion of `G.OneComplex` into `G.BoundedCycleComplex hG x j`. -/
abbrev incl {V : Type u} {G : SimpleGraph V} (hG : G.Connected) (x : V) (j : ℕ) :
    C(G.OneComplex, G.BoundedCycleComplex hG x j) :=
  TauCeti.TwoCellAttachment.incl (G.boundedCycleLoops hG x j)

/-- Canonical basepoint of `G.BoundedCycleComplex hG x j`, image of `G.vertexMap x`. -/
abbrev basepoint {V : Type u} {G : SimpleGraph V} (hG : G.Connected) (x : V) (j : ℕ) :
    G.BoundedCycleComplex hG x j :=
  incl hG x j (G.vertexMap x)

/-- Path-connectedness of `G.BoundedCycleComplex hG x j` for every connected graph `G`. -/
scoped instance instPathConnectedSpace {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    (x : V) (j : ℕ) : PathConnectedSpace (G.BoundedCycleComplex hG x j) :=
  have := pathConnectedSpace_oneComplex_of_connected hG
  TauCeti.TwoCellAttachment.instPathConnectedSpace

private lemma finite_boundedCycleIndex {V : Type u} {G : SimpleGraph V} [Finite V] (j : ℕ) :
    Finite (Σ v : V, {c : G.Walk v v // c.IsCycle ∧ c.length ≤ j}) := by
  let f : (Σ v : V, {c : G.Walk v v // c.IsCycle ∧ c.length ≤ j}) →
      Fin (j + 2) → Option V := fun ⟨_, c, _⟩ i ↦ c.support[i.1]?
  refine Finite.of_injective f fun ⟨v₁, c₁, hc₁⟩ ⟨v₂, c₂, hc₂⟩ h ↦ ?_
  have hsup : c₁.support = c₂.support := List.ext_getElem? fun k ↦ by
    by_cases hk : k < j + 2
    · exact congrFun h ⟨k, hk⟩
    · have h1 : c₁.support.length ≤ k := by rw [Walk.length_support]; omega
      have h2 : c₂.support.length ≤ k := by rw [Walk.length_support]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  have hv : v₁ = v₂ := by
    have h1 : c₁.support[0]? = some v₁ := by cases c₁ <;> simp
    have h2 : c₂.support[0]? = some v₂ := by cases c₂ <;> simp
    rw [hsup] at h1; exact Option.some.inj (h1.symm.trans h2)
  subst hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Walk.support_injective hsup)))

/-- Compactness of `G.BoundedCycleComplex hG x j` whenever `V` is finite. -/
scoped instance instCompactSpace {V : Type u} {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (x : V) (j : ℕ) : CompactSpace (G.BoundedCycleComplex hG x j) :=
  have := G.compactSpace_oneComplex_iff_finite.mpr ‹_›
  have := finite_boundedCycleIndex (G := G) j
  inferInstanceAs (CompactSpace (TauCeti.TwoCellAttachment _))

end BoundedCycleComplex

/-- Canonical isomorphism between the fundamental group of `G.BoundedCycleComplex hG x j` and
`RelFundamentalGroup G (fun c ↦ c.IsCycle ∧ c.length ≤ j) x`. -/
def fundamentalGroupBoundedCycleComplexMulEquiv {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) (x : V) (j : ℕ) :
    FundamentalGroup (G.BoundedCycleComplex hG x j) (BoundedCycleComplex.basepoint hG x j) ≃*
      RelFundamentalGroup G (fun c ↦ c.IsCycle ∧ c.length ≤ j) x := by
  classical
  have : PathConnectedSpace G.OneComplex := pathConnectedSpace_oneComplex_of_connected hG
  let C : ∀ {v : V}, G.Walk v v → Prop := fun c ↦ c.IsCycle ∧ c.length ≤ j
  let γ := G.boundedCycleLoops hG x j
  let e₂ := relFundamentalGroupOneComplexMulEquiv hG x
  let q : RelFundamentalGroup G (fun _ ↦ False) x →* RelFundamentalGroup G C x :=
    { toFun := Quotient.lift (fun w ↦ RelHomotopyClass.mk (C := C) w)
        fun _ _ h ↦ RelHomotopyClass.mk_eq_mk_iff.mpr (h.mono fun _ hc ↦ hc.elim)
      map_one' := by
        rw [relFundamentalGroup_one, RelHomotopyClass.mk_def]
        exact (relFundamentalGroup_one (C := C) x).symm
      map_mul' a b := Quotient.inductionOn₂ a b fun wa wb ↦ by
        rw [← RelHomotopyClass.mk_def wa, ← RelHomotopyClass.mk_def wb,
          relFundamentalGroup_mul_mk, RelHomotopyClass.mk_def, RelHomotopyClass.mk_def,
          RelHomotopyClass.mk_def]
        exact (relFundamentalGroup_mul_mk (C := C) wa wb).symm }
  let φ : FundamentalGroup G.OneComplex (G.vertexMap x) →* RelFundamentalGroup G C x :=
    q.comp e₂.symm.toMonoidHom
  have hsurj : Function.Surjective φ := Quotient.ind fun w ↦ ⟨e₂ (RelHomotopyClass.mk w), by
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    change Quotient.lift (fun w ↦ RelHomotopyClass.mk (C := C) w) _ (RelHomotopyClass.mk w) =
      Quotient.mk _ w
    rw [RelHomotopyClass.mk_def, Quotient.lift_mk, RelHomotopyClass.mk_def]⟩
  have hker : φ.ker = TauCeti.TwoCellAttachment.relations γ := by
    refine le_antisymm ?_
      ((TauCeti.TwoCellAttachment.relations_le_ker_iff φ).2 fun ⟨v, c, hc⟩ ↦ ?_)
    · intro g hg
      obtain ⟨a, rfl⟩ := e₂.surjective g
      rw [MonoidHom.mem_ker] at hg
      dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hg
      rw [e₂.symm_apply_apply] at hg
      induction a using Quotient.ind with | _ w =>
      rw [← RelHomotopyClass.mk_def w] at hg ⊢
      have hrel : w.RelHomotopic C .nil := by
        have h1 : q (RelHomotopyClass.mk w) = RelHomotopyClass.mk (C := C) w := by
          rw [RelHomotopyClass.mk_def]; rfl
        rw [h1, relFundamentalGroup_one (C := C) x] at hg
        exact RelHomotopyClass.mk_eq_mk_iff.mp hg
      let ψ : RelFundamentalGroup G (fun _ ↦ False) x →*
          FundamentalGroup G.OneComplex (G.vertexMap x) ⧸
            TauCeti.TwoCellAttachment.relations γ :=
        (QuotientGroup.mk' (TauCeti.TwoCellAttachment.relations γ)).comp e₂.toMonoidHom
      have hind : ∀ {u v : V} {w₁ w₂ : G.Walk u v}, w₁.RelHomotopic C w₂ →
          ∀ (p₁ : G.Walk x u) (p₂ : G.Walk v x),
            ψ (RelHomotopyClass.mk ((p₁.append w₁).append p₂)) =
              ψ (RelHomotopyClass.mk ((p₁.append w₂).append p₂)) := by
        intro u v w₁ w₂ h
        induction h with
        | refl _ => intro _ _; rfl
        | symm _ ih => intro p₁ p₂; exact (ih p₁ p₂).symm
        | trans _ _ ih₁ ih₂ => intro p₁ p₂; exact (ih₁ p₁ p₂).trans (ih₂ p₁ p₂)
        | cancel_backtrack p hadj q' =>
          intro p₁ p₂
          exact congrArg ψ (RelHomotopyClass.mk_eq_mk_iff.mpr
            (((Walk.RelHomotopic.cancel_backtrack p hadj q').append_left p₁).append_right p₂))
        | @cell a p c hc q' =>
          intro p₁ p₂
          let r := p₁.append p; let s := q'.append p₂; let r₀ := (hG x a).some
          let u : RelFundamentalGroup G (fun _ ↦ False) x :=
            RelHomotopyClass.mk (r.append r₀.reverse)
          let z : RelFundamentalGroup G (fun _ ↦ False) x :=
            RelHomotopyClass.mk ((r₀.append c).append r₀.reverse)
          have hu_eq : u = (RelHomotopyClass.mk r).comp (RelHomotopyClass.mk r₀).inv := by
            simp [u]
          have huinv_eq : u⁻¹ = (RelHomotopyClass.mk r₀).comp (RelHomotopyClass.mk r).inv := by
            simp [u, Walk.reverse_append]
          have hz_eq : z = (RelHomotopyClass.mk r₀).comp
              ((RelHomotopyClass.mk c).comp (RelHomotopyClass.mk r₀).inv) := by
            simp [z, Walk.append_assoc]
          have hrel_eq : RelHomotopyClass.mk (C := fun _ ↦ False)
              ((p₁.append (p.append (c.append q'))).append p₂) =
              u * z * u⁻¹ * RelHomotopyClass.mk (r.append s) := by
            rw [show ((p₁.append (p.append (c.append q'))).append p₂) = (r.append c).append s by
              simp [r, s, Walk.append_assoc]]
            change _ = ((u.comp z).comp u⁻¹).comp (RelHomotopyClass.mk (r.append s))
            rw [huinv_eq, hu_eq, hz_eq]
            simp only [RelHomotopyClass.comp_assoc]
            rw [← RelHomotopyClass.comp_mk r s,
              ← RelHomotopyClass.comp_assoc (RelHomotopyClass.mk r).inv,
              RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp,
              ← RelHomotopyClass.comp_assoc (RelHomotopyClass.mk r₀).inv,
              RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp,
              ← RelHomotopyClass.comp_assoc (RelHomotopyClass.mk r₀).inv,
              RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp,
              RelHomotopyClass.comp_mk, RelHomotopyClass.comp_mk]
            exact congrArg RelHomotopyClass.mk (Walk.append_assoc r c s).symm
          have hz_mem : e₂ z ∈ TauCeti.TwoCellAttachment.relations γ := by
            have hz_inv : (e₂ z)⁻¹ = FundamentalGroup.fromPath
                (_root_.Path.Homotopic.Quotient.mk (γ ⟨a, c, hc⟩)) := by
              rw [relFundamentalGroupOneComplexMulEquiv_mk, inv_inv]; rfl
            rw [← Subgroup.inv_mem_iff, hz_inv]
            exact TauCeti.TwoCellAttachment.fromPath_mem_relations γ ⟨a, c, hc⟩
          have hψ_conj : ψ (u * z * u⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
            rw [map_mul, map_mul, map_inv]
            exact (TauCeti.TwoCellAttachment.instNormalRelations γ).conj_mem _ hz_mem (e₂ u))
          rw [hrel_eq, map_mul, hψ_conj, one_mul, show ((p₁.append (p.append q')).append p₂) =
            r.append s by simp [r, s, Walk.append_assoc]]
      have hnil := hind hrel .nil .nil
      rw [Walk.nil_append, Walk.append_nil, Walk.nil_append, Walk.nil_append,
        ← relFundamentalGroup_one x, map_one] at hnil
      exact (QuotientGroup.eq_one_iff _).mp hnil
    · have hloop : FundamentalGroup.fromPath
          (_root_.Path.Homotopic.Quotient.mk (γ ⟨v, c, hc⟩)) =
          (e₂ (RelHomotopyClass.mk (((hG x v).some.append c).append
            (hG x v).some.reverse)))⁻¹ := by
        rw [relFundamentalGroupOneComplexMulEquiv_mk, inv_inv]; rfl
      rw [hloop, map_inv, inv_eq_one]
      have hmk : RelHomotopyClass.mk (C := C)
          (((hG x v).some.append c).append (hG x v).some.reverse) =
          RelHomotopyClass.mk (C := C) .nil := RelHomotopyClass.mk_eq_mk_iff.mpr (by
        simpa [Walk.append_assoc] using Walk.relHomotopic_nil_of_conj_cell (hG x v).some hc)
      simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      rw [RelHomotopyClass.mk_def]
      exact hmk.trans (relFundamentalGroup_one (C := C) x).symm
  exact (TauCeti.TwoCellAttachment.fundamentalGroupQuotientEquiv γ).symm.trans
    (QuotientGroup.liftEquiv (TauCeti.TwoCellAttachment.relations γ) hsurj hker.symm)

/-- The bounded-cycle 2-cell complex `G.BoundedCycleComplex hG x j` is simply connected if and
only if `G` is combinatorially simply connected relative to cycles of length at most `j`. -/
theorem simplyConnectedSpace_boundedCycleComplex_iff {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) (x : V) (j : ℕ) :
    SimplyConnectedSpace (G.BoundedCycleComplex hG x j) ↔
      G.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ j) := by
  have : PathConnectedSpace G.OneComplex := pathConnectedSpace_oneComplex_of_connected hG
  have : PathConnectedSpace (G.BoundedCycleComplex hG x j) :=
    BoundedCycleComplex.instPathConnectedSpace hG x j
  rw [TauCeti.TwoCellAttachment.simplyConnectedSpace_iff,
    ← TauCeti.TwoCellAttachment.subsingleton_fundamentalGroup_iff,
    (fundamentalGroupBoundedCycleComplexMulEquiv hG x j).toEquiv.subsingleton_congr]
  exact ⟨fun _ ↦ isRelSimplyConnected_of_connected_basepoint G _ hG x fun w ↦
    RelHomotopyClass.mk_eq_mk_iff.mp (Subsingleton.elim _ _),
    fun hrel ↦ hrel.subsingleton_relFundamentalGroup x⟩

/-- When `j < 3`, no cycles of length at most `j` exist in a simple graph, so attaching bounded
cycles up to length `j` leaves the fundamental group isomorphic to `RelFundamentalGroup G
(fun _ ↦ False) x`. -/
def fundamentalGroupBoundedCycleComplexMulEquivOfLtThree {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) (x : V) {j : ℕ} (hj : j < 3) :
    FundamentalGroup (G.BoundedCycleComplex hG x j) (BoundedCycleComplex.basepoint hG x j) ≃*
      RelFundamentalGroup G (fun _ ↦ False) x := by
  have : PathConnectedSpace G.OneComplex := pathConnectedSpace_oneComplex_of_connected hG
  have : IsEmpty (Σ v : V, {c : G.Walk v v // c.IsCycle ∧ c.length ≤ j}) :=
    ⟨fun ⟨v, c, hcyc, hlen⟩ ↦ by have := hcyc.three_le_length; omega⟩
  exact (TauCeti.TwoCellAttachment.fundamentalGroupQuotientEquiv
    (G.boundedCycleLoops hG x j)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq
      (TauCeti.TwoCellAttachment.relations_of_isEmpty _)).trans
      (QuotientGroup.quotientBot.trans (relFundamentalGroupOneComplexMulEquiv hG x).symm))

end BoundedCycle

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness: attaching cycles of length `≤ 2` to `K_3` leaves a nontrivial
fundamental group and therefore a non-simply-connected 2-complex. -/
theorem not_simplyConnectedSpace_boundedCycleComplex_top_fin_three_two :
    Nontrivial (FundamentalGroup
      ((⊤ : SimpleGraph (Fin 3)).BoundedCycleComplex connected_top 0 2)
      (BoundedCycleComplex.basepoint connected_top 0 2)) ∧
      ¬ SimplyConnectedSpace
        ((⊤ : SimpleGraph (Fin 3)).BoundedCycleComplex connected_top 0 2) := by
  let c₃ : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))
  have hnt_rel : Nontrivial (RelFundamentalGroup (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ False) 0) :=
    ⟨⟨RelHomotopyClass.mk c₃, 1, fun h ↦ by
      rw [relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff] at h
      exact not_relHomotopic_false_nil_of_odd_length c₃ (by decide) h⟩⟩
  have hnt : Nontrivial (FundamentalGroup
      ((⊤ : SimpleGraph (Fin 3)).BoundedCycleComplex connected_top 0 2)
      (BoundedCycleComplex.basepoint connected_top 0 2)) :=
    (fundamentalGroupBoundedCycleComplexMulEquivOfLtThree connected_top 0
      (by decide : (2 : ℕ) < 3)).toEquiv.nontrivial
  exact ⟨hnt, fun _ ↦ false_of_nontrivial_of_subsingleton
    (FundamentalGroup ((⊤ : SimpleGraph (Fin 3)).BoundedCycleComplex connected_top 0 2)
      (BoundedCycleComplex.basepoint connected_top 0 2))⟩

private lemma isCycle_of_length_eq_three {V : Type*} {H : SimpleGraph V} {u : V}
    (w : H.Walk u u) (hw : w.length = 3) : w.IsCycle := by
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, w⟩⟩⟩ <;> simp at hw
  cases w
  · simp [Walk.isCycle_def, Walk.isTrail_def, h₁.ne, h₂.ne, h₃.ne, h₁.ne.symm,
      h₃.ne.symm]
  · simp at hw

/-- `[Nontrivial]` witness: attaching cycles of length `≤ 3` to `K_3` yields a simply connected
bounded-cycle 2-complex. -/
theorem simplyConnectedSpace_boundedCycleComplex_top_fin_three_three :
    SimplyConnectedSpace ((⊤ : SimpleGraph (Fin 3)).BoundedCycleComplex connected_top 0 3) := by
  rw [simplyConnectedSpace_boundedCycleComplex_iff]
  let iso : cyclicGraph 0 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp [cyclicGraph_adj] }
  refine (isRelSimplyConnected_cyclicGraph 0).of_iso
      (D := fun {v} c ↦ c.IsCycle ∧ c.length ≤ 3) iso fun {v} c hc ↦ ?_
  rcases hc with ⟨_⟩
  have hlen : ((cyclicBoundaryWalk 0).map iso.toHom).length = 3 := by simp
  exact ⟨isCycle_of_length_eq_three _ hlen, hlen.le⟩

/-- `[Nontrivial]` witness: the 1-complex of the 3-vertex path graph `pathGraph 3` is simply
connected. -/
theorem simplyConnectedSpace_oneComplex_pathGraph_three :
    SimplyConnectedSpace (pathGraph 3).OneComplex :=
  simplyConnectedSpace_oneComplex_of_isTree (isTree_pathGraph_add_one 2)

end Witnesses

end

end SimpleGraph
