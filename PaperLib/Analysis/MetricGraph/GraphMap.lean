module

public import PaperLib.Analysis.MetricGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.Analysis.MetricGraph.Geodesic

/-!
# Metric Graph Maps, Transition Matrices, Traintrack Structures, and Bipartite Graphs
Combinatorial and topological graph maps on rayless metric multigraphs `MetricGraph V E Empty`
under standard Lean axioms: oriented directions (`Dir`), walk combinatorics (`Walk.steps`,
`stepLength`, `edgeCount`, `IsReduced`, `evalAt`), graph maps and topological realizations
(`GraphMap`, `toFun`, `toContinuousMap`, `IsGraphMapRealization`), transition matrices, total
variation, ergodicity/mixing, uniform expanders, traintrack structures, and bipartite graphs.

## Main declarations
- `Dir`, `dirSrc`, `dirTgt`, `dirEdgeMap`, `Walk.steps`, `Walk.stepLength`, `Walk.edgeCount`,
  `Walk.firstDir`, `Walk.lastDir`, `Walk.singleDir`, `Walk.IsReduced`, `Walk.evalAt`
- `GraphMap`, `GraphMap.comp`, `GraphMap.pow`, `GraphMap.IsNonCollapsing`, `GraphMap.mapDir`,
  `GraphMap.toFun`, `GraphMap.toContinuousMap`, `IsGraphMapRealization`
- `GraphMap.transitionMatrix`, `GraphMap.totalVariation`, `GraphMap.IsErgodic`, `GraphMap.IsMixing`,
  `GraphMap.IsUniformExpander`, `TraintrackStructure`, `Walk.IsLegal`, `GraphMap.IsTaut`,
  `GraphMap.IsTraintrackWith`, `GraphMap.IsTraintrack`, `IsBipartiteWith`,
  `GraphMap.PreservesBipartition`

`\label{sec:metric-graph-map}`; Bestvina–Handel, *Ann. of Math.* 135 (1992).
-/
@[expose] public section
namespace MetricGraph
/-! ### 1. Oriented Edges and Directions -/

section OrientedEdges
/-- An oriented bounded edge (direction) on bounded-edge index type `BEdge`, specifying an
underlying edge `edge` and a traversal orientation `isFwd` (`true` for forward, `false` for
backward). -/
@[ext]
structure Dir (BEdge : Type*) where
  /-- Underlying bounded edge. -/
  edge : BEdge
  /-- Traversal orientation (`true` for forward, `false` for backward). -/
  isFwd : Bool
  deriving DecidableEq

namespace Dir
variable {BEdge : Type*}
/-- Forward oriented edge associated with `e : BEdge`. -/
def fwd (e : BEdge) : Dir BEdge := ⟨e, true⟩
/-- Backward oriented edge associated with `e : BEdge`. -/
def bwd (e : BEdge) : Dir BEdge := ⟨e, false⟩
/-- Reverse orientation of a direction `d : Dir BEdge`. -/
def rev (d : Dir BEdge) : Dir BEdge := ⟨d.edge, !d.isFwd⟩
/-- Canonical equivalence between `Dir BEdge` and `BEdge × Bool`. -/
def equivProd : Dir BEdge ≃ BEdge × Bool :=
  ⟨fun d ↦ (d.edge, d.isFwd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma fwd_def (e : BEdge) : fwd e = ⟨e, true⟩ := rfl
lemma bwd_def (e : BEdge) : bwd e = ⟨e, false⟩ := rfl
lemma rev_def (d : Dir BEdge) : d.rev = ⟨d.edge, !d.isFwd⟩ := rfl
@[simp, grind =] lemma fwd_edge (e : BEdge) : (fwd e).edge = e := rfl
@[simp, grind =] lemma fwd_isFwd (e : BEdge) : (fwd e).isFwd = true := rfl
@[simp, grind =] lemma bwd_edge (e : BEdge) : (bwd e).edge = e := rfl
@[simp, grind =] lemma bwd_isFwd (e : BEdge) : (bwd e).isFwd = false := rfl
@[simp, grind =] lemma edge_rev (d : Dir BEdge) : d.rev.edge = d.edge := rfl
@[simp, grind =] lemma isFwd_rev (d : Dir BEdge) : d.rev.isFwd = !d.isFwd := rfl
@[simp, grind =] lemma rev_rev (d : Dir BEdge) : d.rev.rev = d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl
@[simp, grind =] lemma rev_fwd (e : BEdge) : (fwd e).rev = bwd e := rfl
@[simp, grind =] lemma rev_bwd (e : BEdge) : (bwd e).rev = fwd e := rfl
@[simp] lemma rev_ne_self (d : Dir BEdge) : d.rev ≠ d := by
  intro h; have hb := congrArg Dir.isFwd h; cases hd : d.isFwd <;> simp [hd] at hb
@[simp] lemma self_ne_rev (d : Dir BEdge) : d ≠ d.rev := (rev_ne_self d).symm
@[simp, grind =] lemma rev_inj {d₁ d₂ : Dir BEdge} : d₁.rev = d₂.rev ↔ d₁ = d₂ :=
  ⟨fun h ↦ by simpa [rev_rev] using congrArg Dir.rev h, congrArg Dir.rev⟩
@[simp, grind =] lemma equivProd_apply (d : Dir BEdge) : equivProd d = (d.edge, d.isFwd) := rfl
@[simp, grind =] lemma equivProd_symm_apply (p : BEdge × Bool) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl
/-- `Fintype` instance on `Dir BEdge` when `BEdge` is a `Fintype`. -/
instance instFintype [Fintype BEdge] : Fintype (Dir BEdge) :=
  Fintype.ofEquiv (BEdge × Bool) equivProd.symm
end Dir

section DirOnGraph
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
/-- Initial vertex of an oriented edge `d : Dir BEdge` in `G`. -/
def dirSrc (d : Dir BEdge) : V := if d.isFwd then G.src d.edge else G.tgt d.edge
/-- Terminal vertex of an oriented edge `d : Dir BEdge` in `G`. -/
def dirTgt (d : Dir BEdge) : V := if d.isFwd then G.tgt d.edge else G.src d.edge
/-- Oriented clamped edge parameterization of `G` along `d : Dir BEdge`. -/
noncomputable def dirEdgeMap (d : Dir BEdge) (t : ℝ) : G.Point :=
  if d.isFwd then G.edgeMap d.edge t else G.edgeMap d.edge (G.edgeLen d.edge - t)
lemma dirSrc_def (d : Dir BEdge) :
    G.dirSrc d = if d.isFwd then G.src d.edge else G.tgt d.edge := rfl
lemma dirTgt_def (d : Dir BEdge) :
    G.dirTgt d = if d.isFwd then G.tgt d.edge else G.src d.edge := rfl
lemma dirEdgeMap_def (d : Dir BEdge) (t : ℝ) : G.dirEdgeMap d t =
    if d.isFwd then G.edgeMap d.edge t else G.edgeMap d.edge (G.edgeLen d.edge - t) := rfl
@[simp, grind =] lemma dirSrc_fwd (e : BEdge) : G.dirSrc (.fwd e) = G.src e := rfl
@[simp, grind =] lemma dirSrc_bwd (e : BEdge) : G.dirSrc (.bwd e) = G.tgt e := rfl
@[simp, grind =] lemma dirTgt_fwd (e : BEdge) : G.dirTgt (.fwd e) = G.tgt e := rfl
@[simp, grind =] lemma dirTgt_bwd (e : BEdge) : G.dirTgt (.bwd e) = G.src e := rfl
@[simp, grind =] lemma dirSrc_rev (d : Dir BEdge) : G.dirSrc d.rev = G.dirTgt d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl
@[simp, grind =] lemma dirTgt_rev (d : Dir BEdge) : G.dirTgt d.rev = G.dirSrc d := by
  rcases d with ⟨e, _ | _⟩ <;> rfl
@[simp, grind =] lemma dirEdgeMap_fwd (e : BEdge) (t : ℝ) :
    G.dirEdgeMap (.fwd e) t = G.edgeMap e t := rfl
@[simp, grind =] lemma dirEdgeMap_bwd (e : BEdge) (t : ℝ) :
    G.dirEdgeMap (.bwd e) t = G.edgeMap e (G.edgeLen e - t) := rfl
lemma dirEdgeMap_of_le_zero (d : Dir BEdge) {t : ℝ} (ht : t ≤ 0) :
    G.dirEdgeMap d t = .vertex (G.dirSrc d) := by
  rcases d with ⟨e, _ | _⟩
  · exact G.edgeMap_of_ge_edgeLen e (by linarith)
  · exact G.edgeMap_of_le_zero e ht
@[simp, grind =] lemma dirEdgeMap_zero (d : Dir BEdge) : G.dirEdgeMap d 0 = .vertex (G.dirSrc d) :=
  G.dirEdgeMap_of_le_zero d le_rfl
lemma dirEdgeMap_of_ge_edgeLen (d : Dir BEdge) {t : ℝ} (ht : G.edgeLen d.edge ≤ t) :
    G.dirEdgeMap d t = .vertex (G.dirTgt d) := by
  rcases d with ⟨e, _ | _⟩
  · exact G.edgeMap_of_le_zero e (by dsimp at ht; linarith)
  · exact G.edgeMap_of_ge_edgeLen e ht
@[simp, grind =] lemma dirEdgeMap_edgeLen (d : Dir BEdge) :
    G.dirEdgeMap d (G.edgeLen d.edge) = .vertex (G.dirTgt d) := G.dirEdgeMap_of_ge_edgeLen d le_rfl
@[simp, grind =] lemma dirEdgeMap_rev (d : Dir BEdge) (t : ℝ) :
    G.dirEdgeMap d.rev t = G.dirEdgeMap d (G.edgeLen d.edge - t) := by
  rcases d with ⟨e, _ | _⟩ <;> simp [dirEdgeMap_def, Dir.rev]
/-- Along any oriented bounded edge `d`, `G.dirEdgeMap d` is `1`-Lipschitz. -/
theorem dist_dirEdgeMap_le [Fact G.IsPreconnected] (d : Dir BEdge) (s t : ℝ) :
    dist (G.dirEdgeMap d s) (G.dirEdgeMap d t) ≤ |t - s| := by
  rcases d with ⟨e, _ | _⟩
  · exact (G.dist_edgeMap_le e _ _).trans_eq (by
      rw [show G.edgeLen e - t - (G.edgeLen e - s) = -(t - s) by ring, abs_neg])
  · exact G.dist_edgeMap_le e s t
/-- Every oriented bounded-edge parameterization `G.dirEdgeMap d : ℝ → G.Point` is continuous. -/
theorem continuous_dirEdgeMap [Fact G.IsPreconnected] (d : Dir BEdge) :
    Continuous (G.dirEdgeMap d) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using G.dist_dirEdgeMap_le d s t).continuous
end DirOnGraph
end OrientedEdges

/-! ### 2. Combinatorial Walk API -/

section CombinatorialWalkAPI
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
/-- Cast a combinatorial walk along endpoint equalities. -/
def Walk.cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') : G.Walk u' v' :=
  hu ▸ hv ▸ p
@[simp, grind =] lemma Walk.cast_rfl {u v : V} (p : G.Walk u v) : p.cast rfl rfl = p := rfl
@[simp, grind =] lemma Walk.length_cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : (p.cast hu hv).length = p.length := by subst hu; subst hv; rfl
/-- Sequence of oriented bounded-edge steps of a combinatorial walk `p : G.Walk u v`. -/
def Walk.steps : ∀ {u v : V}, G.Walk u v → List (Dir BEdge)
  | _, _, .nil _ => []
  | _, _, .consFwd e _ _ p => .fwd e :: p.steps
  | _, _, .consBwd e _ _ p => .bwd e :: p.steps
@[simp, grind =] lemma Walk.steps_nil (u : V) : (Walk.nil (G := G) u).steps = [] := rfl
@[simp, grind =] lemma Walk.steps_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht p).steps = .fwd e :: p.steps := rfl
@[simp, grind =] lemma Walk.steps_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs p).steps = .bwd e :: p.steps := rfl
@[simp, grind =] lemma Walk.steps_cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : (p.cast hu hv).steps = p.steps := by subst hu; subst hv; rfl
@[simp, grind =] lemma Walk.steps_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).steps = p.steps ++ q.steps := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma Walk.steps_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.steps = p.steps.reverse.map Dir.rev := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]
/-- Combinatorial step length (number of traversed edges) of a walk `p : G.Walk u v`. -/
def Walk.stepLength {u v : V} (p : G.Walk u v) : ℕ := p.steps.length
lemma Walk.stepLength_def {u v : V} (p : G.Walk u v) : p.stepLength = p.steps.length := rfl
@[simp, grind =] lemma Walk.stepLength_nil (u : V) : (Walk.nil (G := G) u).stepLength = 0 := rfl
@[simp, grind =] lemma Walk.stepLength_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht p).stepLength = p.stepLength + 1 :=
  rfl
@[simp, grind =] lemma Walk.stepLength_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs p).stepLength = p.stepLength + 1 :=
  rfl
@[simp, grind =] lemma Walk.stepLength_cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : (p.cast hu hv).stepLength = p.stepLength := by subst hu; subst hv; rfl
@[simp, grind =] lemma Walk.stepLength_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).stepLength = p.stepLength + q.stepLength := by simp [Walk.stepLength]
@[simp, grind =] lemma Walk.stepLength_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.stepLength = p.stepLength := by simp [Walk.stepLength]
/-- Any combinatorial walk with positive step length has strictly positive metric length. -/
theorem Walk.length_pos_of_stepLength_pos {u v : V} {p : G.Walk u v} (hp : 0 < p.stepLength) :
    0 < p.length := by
  cases p with
  | nil _ => simp at hp
  | consFwd e _ _ q | consBwd e _ _ q =>
    exact add_pos_of_pos_of_nonneg (G.edgeLen_pos e) q.length_nonneg
private lemma Walk.eq_of_length_eq_zero {u v : V} {p : G.Walk u v} (hp : p.length = 0) : u = v := by
  cases p with
  | nil _ => rfl
  | consFwd e _ _ q => rw [Walk.length_consFwd] at hp; linarith [G.edgeLen_pos e, q.length_nonneg]
  | consBwd e _ _ q => rw [Walk.length_consBwd] at hp; linarith [G.edgeLen_pos e, q.length_nonneg]
/-- Number of times bounded edge `e` is traversed (forward or backward) in walk `p`. -/
def Walk.edgeCount [DecidableEq BEdge] : ∀ {u v : V}, G.Walk u v → BEdge → ℕ
  | _, _, .nil _, _ => 0
  | _, _, .consFwd e' _ _ p, e | _, _, .consBwd e' _ _ p, e =>
    (if e' = e then 1 else 0) + p.edgeCount e
@[simp, grind =] lemma Walk.edgeCount_nil [DecidableEq BEdge] (u : V) (e : BEdge) :
    (Walk.nil (G := G) u).edgeCount e = 0 := rfl
@[simp, grind =] lemma Walk.edgeCount_consFwd [DecidableEq BEdge] {u v w : V} (e' : BEdge)
    (hs : G.src e' = u) (ht : G.tgt e' = v) (p : G.Walk v w) (e : BEdge) :
    (Walk.consFwd e' hs ht p).edgeCount e = (if e' = e then 1 else 0) + p.edgeCount e := rfl
@[simp, grind =] lemma Walk.edgeCount_consBwd [DecidableEq BEdge] {u v w : V} (e' : BEdge)
    (ht : G.tgt e' = u) (hs : G.src e' = v) (p : G.Walk v w) (e : BEdge) :
    (Walk.consBwd e' ht hs p).edgeCount e = (if e' = e then 1 else 0) + p.edgeCount e := rfl
@[simp, grind =] lemma Walk.edgeCount_cast [DecidableEq BEdge] {u u' v v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (e : BEdge) : (p.cast hu hv).edgeCount e = p.edgeCount e := by
  subst hu; subst hv; rfl
@[simp, grind =] lemma Walk.edgeCount_append [DecidableEq BEdge] {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) (e : BEdge) : (p.append q).edgeCount e = p.edgeCount e + q.edgeCount e := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, add_assoc]
@[simp, grind =] lemma Walk.edgeCount_reverse [DecidableEq BEdge] {u v : V} (p : G.Walk u v)
    (e : BEdge) : p.reverse.edgeCount e = p.edgeCount e := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, add_comm]
/-- The sum of `p.edgeCount e` over all bounded edges `e` equals `p.stepLength`. -/
theorem Walk.sum_edgeCount_eq_stepLength [Fintype BEdge] [DecidableEq BEdge] {u v : V}
    (p : G.Walk u v) : ∑ e : BEdge, p.edgeCount e = p.stepLength := by
  induction p with
  | nil _ => simp
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [Finset.sum_add_distrib, ih, add_comm]
/-- On a graph with finitely many bounded edges, the metric length of a walk equals the weighted
sum of its edge counts. -/
theorem Walk.length_eq_sum_edgeCount_mul_edgeLen [Fintype BEdge] [DecidableEq BEdge] {u v : V}
    (p : G.Walk u v) : p.length = ∑ e : BEdge, (p.edgeCount e : ℝ) * G.edgeLen e := by
  induction p with
  | nil _ => simp
  | consFwd e' _ _ q ih | consBwd e' _ _ q ih =>
    simp only [Walk.length_consFwd, Walk.length_consBwd, Walk.edgeCount_consFwd,
      Walk.edgeCount_consBwd, Nat.cast_add, add_mul, Finset.sum_add_distrib, ← ih]
    congr 1
    rw [Finset.sum_eq_single e']
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ e') h
/-- First oriented edge of a walk, as an `Option (Dir BEdge)`. -/
def Walk.firstDir? {u v : V} (p : G.Walk u v) : Option (Dir BEdge) := p.steps.head?
/-- Last oriented edge of a walk, as an `Option (Dir BEdge)`. -/
def Walk.lastDir? {u v : V} (p : G.Walk u v) : Option (Dir BEdge) := p.steps.getLast?
/-- First oriented edge of a combinatorial walk with positive step length. -/
def Walk.firstDir {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) : Dir BEdge :=
  p.steps.head (List.ne_nil_of_length_pos hp)
/-- Last oriented edge of a combinatorial walk with positive step length. -/
def Walk.lastDir {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) : Dir BEdge :=
  p.steps.getLast (List.ne_nil_of_length_pos hp)
@[simp, grind =] lemma Walk.firstDir?_nil (u : V) : (Walk.nil (G := G) u).firstDir? = none := rfl
@[simp, grind =] lemma Walk.lastDir?_nil (u : V) : (Walk.nil (G := G) u).lastDir? = none := rfl
lemma Walk.firstDir?_eq_some {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) :
    p.firstDir? = some (p.firstDir hp) := List.head?_eq_some_head (List.ne_nil_of_length_pos hp)
lemma Walk.lastDir?_eq_some {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) :
    p.lastDir? = some (p.lastDir hp) := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp)
/-- The initial vertex of `p.firstDir hp` is the starting vertex `u` of `p`. -/
theorem Walk.dirSrc_firstDir {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) :
    G.dirSrc (p.firstDir hp) = u := by
  cases p with
  | nil _ => simp at hp
  | consFwd _ hs _ _ => simpa [Walk.firstDir] using hs
  | consBwd _ ht _ _ => simpa [Walk.firstDir] using ht
/-- The first direction of `p.reverse` is the reverse of the last direction of `p`. -/
theorem Walk.firstDir_reverse {u v : V} (p : G.Walk u v) (hp : 0 < p.reverse.stepLength) :
    p.reverse.firstDir hp = (p.lastDir (p.stepLength_reverse ▸ hp)).rev :=
  Option.some_injective _ <| by
    rw [← p.reverse.firstDir?_eq_some hp, Walk.firstDir?, Walk.steps_reverse, List.head?_map,
      List.head?_reverse, ← Walk.lastDir?, p.lastDir?_eq_some (p.stepLength_reverse ▸ hp)]; rfl
/-- The last direction of `p.reverse` is the reverse of the first direction of `p`. -/
theorem Walk.lastDir_reverse {u v : V} (p : G.Walk u v) (hp : 0 < p.reverse.stepLength) :
    p.reverse.lastDir hp = (p.firstDir (p.stepLength_reverse ▸ hp)).rev :=
  Option.some_injective _ <| by
    rw [← p.reverse.lastDir?_eq_some hp, Walk.lastDir?, Walk.steps_reverse, List.getLast?_map,
      List.getLast?_reverse, ← Walk.firstDir?, p.firstDir?_eq_some (p.stepLength_reverse ▸ hp)]; rfl
/-- The terminal vertex of `p.lastDir hp` is the ending vertex `v` of `p`. -/
theorem Walk.dirTgt_lastDir {u v : V} (p : G.Walk u v) (hp : 0 < p.stepLength) :
    G.dirTgt (p.lastDir hp) = v := by
  have hrev : 0 < p.reverse.stepLength := by simpa using hp
  have h := p.reverse.dirSrc_firstDir hrev; rwa [p.firstDir_reverse hrev, G.dirSrc_rev] at h
/-- If `p` has positive step length, `(p.append q).firstDir` agrees with `p.firstDir`. -/
theorem Walk.firstDir_append_of_pos {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : 0 < p.stepLength) (hpq : 0 < (p.append q).stepLength) :
    (p.append q).firstDir hpq = p.firstDir hp :=
  Option.some_injective _ <| by
    rw [← (p.append q).firstDir?_eq_some hpq, Walk.firstDir?, Walk.steps_append,
      List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos hp),
      ← Walk.firstDir?, p.firstDir?_eq_some hp]
/-- If `q` has positive step length, `(p.append q).lastDir` agrees with `q.lastDir`. -/
theorem Walk.lastDir_append_of_pos {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hq : 0 < q.stepLength) (hpq : 0 < (p.append q).stepLength) :
    (p.append q).lastDir hpq = q.lastDir hq :=
  Option.some_injective _ <| by
    rw [← (p.append q).lastDir?_eq_some hpq, Walk.lastDir?, Walk.steps_append,
      List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos hq),
      ← Walk.lastDir?, q.lastDir?_eq_some hq]
/-- Single-step combinatorial walk traversing oriented edge `d : Dir BEdge`. -/
def Walk.singleDir (d : Dir BEdge) : G.Walk (G.dirSrc d) (G.dirTgt d) :=
  match d with
  | ⟨e, true⟩ => .consFwd e rfl rfl (.nil _) | ⟨e, false⟩ => .consBwd e rfl rfl (.nil _)
@[simp, grind =] lemma Walk.steps_singleDir (d : Dir BEdge) :
    (Walk.singleDir (G := G) d).steps = [d] := by rcases d with ⟨e, _ | _⟩ <;> rfl
@[simp, grind =] lemma Walk.stepLength_singleDir (d : Dir BEdge) :
    (Walk.singleDir (G := G) d).stepLength = 1 := by simp [Walk.stepLength]
@[simp, grind =] lemma Walk.length_singleDir (d : Dir BEdge) :
    (Walk.singleDir (G := G) d).length = G.edgeLen d.edge := by
  rcases d with ⟨e, _ | _⟩ <;> exact add_zero (G.edgeLen e)
@[simp, grind =] lemma Walk.reverse_singleDir (d : Dir BEdge) :
    (Walk.singleDir (G := G) d).reverse =
      (Walk.singleDir d.rev).cast (G.dirSrc_rev d) (G.dirTgt_rev d) := by
  rcases d with ⟨e, _ | _⟩ <;> rfl
/-- A combinatorial walk is reduced if no step is immediately followed by its reverse. -/
def Walk.IsReduced {u v : V} (p : G.Walk u v) : Prop := p.steps.IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂)
@[grind =] lemma Walk.isReduced_iff {u v : V} (p : G.Walk u v) :
    p.IsReduced ↔ p.steps.IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂) := Iff.rfl
/-- Every zero-step combinatorial walk is reduced. -/
theorem Walk.isReduced_nil (u : V) : (Walk.nil (G := G) u).IsReduced := .nil
/-- Every single-step walk `Walk.singleDir d` is reduced. -/
theorem Walk.isReduced_singleDir (d : Dir BEdge) : (Walk.singleDir (G := G) d).IsReduced := by
  rw [Walk.isReduced_iff, Walk.steps_singleDir]; exact .singleton _
/-- Reversal preserves reducedness of combinatorial walks. -/
@[simp, grind =] theorem Walk.isReduced_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.IsReduced ↔ p.IsReduced := by
  rw [Walk.isReduced_iff, Walk.isReduced_iff, Walk.steps_reverse, List.isChain_map,
    List.isChain_reverse]
  exact List.IsChain.iff fun d₁ d₂ ↦ by simp [ne_comm]
/-- Concatenation `p.append q` is reduced iff `p` and `q` are reduced and do not backtrack at
their junction. -/
theorem Walk.isReduced_append_iff {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).IsReduced ↔
      p.IsReduced ∧ q.IsReduced ∧ ∀ d₁ ∈ p.lastDir?, ∀ d₂ ∈ q.firstDir?, d₁.rev ≠ d₂ := by
  rw [Walk.isReduced_iff, Walk.steps_append, List.isChain_append]; rfl
/-- Piecewise-linear unit-speed arc-length evaluation `w.evalAt : ℝ → G.Point` of a combinatorial
walk `w : G.Walk u v`, clamped outside `[0, w.length]`. -/
noncomputable def Walk.evalAt : ∀ {u v : V}, G.Walk u v → ℝ → G.Point
  | _, _, .nil u, _ => .vertex u
  | _, _, .consFwd e _ _ p, s => by
    classical exact if s ≤ G.edgeLen e then G.edgeMap e s else p.evalAt (s - G.edgeLen e)
  | _, _, .consBwd e _ _ p, s => by
    classical
    exact if s ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - s) else p.evalAt (s - G.edgeLen e)
@[simp, grind =] lemma Walk.evalAt_nil (u : V) (s : ℝ) :
    (Walk.nil (G := G) u).evalAt s = .vertex u := rfl
lemma Walk.evalAt_consFwd {u v w : V} (e : BEdge) [DecidablePred (· ≤ G.edgeLen e)]
    (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v w) (s : ℝ) :
    (Walk.consFwd e hs ht p).evalAt s =
      if s ≤ G.edgeLen e then G.edgeMap e s else p.evalAt (s - G.edgeLen e) := by
  dsimp only [Walk.evalAt]; split_ifs <;> rfl
lemma Walk.evalAt_consBwd {u v w : V} (e : BEdge) [DecidablePred (· ≤ G.edgeLen e)]
    (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v w) (s : ℝ) :
    (Walk.consBwd e ht hs p).evalAt s =
      if s ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - s) else p.evalAt (s - G.edgeLen e) := by
  dsimp only [Walk.evalAt]; split_ifs <;> rfl
@[simp, grind =] lemma Walk.evalAt_cast {u u' v v' : V} (w : G.Walk u v) (hu : u = u')
    (hv : v = v') (s : ℝ) : (w.cast hu hv).evalAt s = w.evalAt s := by subst hu; subst hv; rfl
/-- For `s ≤ 0`, `w.evalAt s` evaluates to the starting vertex `.vertex u`. -/
theorem Walk.evalAt_of_le_zero {u v : V} (w : G.Walk u v) {s : ℝ} (hs : s ≤ 0) :
    w.evalAt s = .vertex u := by
  classical
  cases w with
  | nil _ => rfl
  | consFwd e hsrc _ _ =>
    rw [Walk.evalAt_consFwd]; split_ifs with hle
    · rw [G.edgeMap_of_le_zero e hs, hsrc]
    · exact absurd (hs.trans (G.edgeLen_nonneg e)) hle
  | consBwd e htgt _ _ =>
    rw [Walk.evalAt_consBwd]; split_ifs with hle
    · rw [G.edgeMap_of_ge_edgeLen e (by linarith), htgt]
    · exact absurd (hs.trans (G.edgeLen_nonneg e)) hle
@[simp, grind =] theorem Walk.evalAt_zero {u v : V} (w : G.Walk u v) : w.evalAt 0 = .vertex u :=
  w.evalAt_of_le_zero le_rfl
/-- For `w.length ≤ s`, `w.evalAt s` evaluates to the ending vertex `.vertex v`. -/
theorem Walk.evalAt_of_ge_length {u v : V} (w : G.Walk u v) {s : ℝ} (hs : w.length ≤ s) :
    w.evalAt s = .vertex v := by
  classical
  induction w generalizing s with
  | nil _ => rfl
  | consFwd e _ htgt p ih =>
    rw [Walk.length_consFwd] at hs; rw [Walk.evalAt_consFwd]; split_ifs with hle
    · have hp0 : p.length = 0 := le_antisymm (by linarith) p.length_nonneg
      rw [G.edgeMap_of_ge_edgeLen e (by linarith), htgt, Walk.eq_of_length_eq_zero hp0]
    · exact ih (by linarith)
  | consBwd e _ hsrc p ih =>
    rw [Walk.length_consBwd] at hs; rw [Walk.evalAt_consBwd]; split_ifs with hle
    · have hp0 : p.length = 0 := le_antisymm (by linarith) p.length_nonneg
      rw [G.edgeMap_of_le_zero e (by linarith), hsrc, Walk.eq_of_length_eq_zero hp0]
    · exact ih (by linarith)
@[simp, grind =] theorem Walk.evalAt_length {u v : V} (w : G.Walk u v) :
    w.evalAt w.length = .vertex v := w.evalAt_of_ge_length le_rfl
/-- For `s ≤ p.length`, `(p.append q).evalAt s = p.evalAt s`. -/
theorem Walk.evalAt_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) {s : ℝ}
    (hs : s ≤ p.length) : (p.append q).evalAt s = p.evalAt s := by
  classical
  induction p generalizing s with
  | nil _ => exact q.evalAt_of_le_zero hs
  | consFwd e _ _ r ih =>
    rw [Walk.length_consFwd] at hs; rw [Walk.consFwd_append, Walk.evalAt_consFwd,
      Walk.evalAt_consFwd]; split_ifs; · rfl
    · exact ih q (by linarith)
  | consBwd e _ _ r ih =>
    rw [Walk.length_consBwd] at hs; rw [Walk.consBwd_append, Walk.evalAt_consBwd,
      Walk.evalAt_consBwd]; split_ifs; · rfl
    · exact ih q (by linarith)
/-- For `p.length ≤ s`, `(p.append q).evalAt s = q.evalAt (s - p.length)`. -/
theorem Walk.evalAt_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) {s : ℝ}
    (hs : p.length ≤ s) : (p.append q).evalAt s = q.evalAt (s - p.length) := by
  classical
  induction p generalizing s with
  | nil _ => simp
  | consFwd e _ htgt r ih =>
    rw [Walk.length_consFwd] at hs ⊢; rw [Walk.consFwd_append, Walk.evalAt_consFwd]
    split_ifs with hle
    · have hr0 : r.length = 0 := le_antisymm (by linarith) r.length_nonneg
      rw [G.edgeMap_of_ge_edgeLen e (by linarith), htgt, q.evalAt_of_le_zero (by linarith),
        Walk.eq_of_length_eq_zero hr0]
    · rw [ih q (by linarith)]; congr 1; ring
  | consBwd e _ hsrc r ih =>
    rw [Walk.length_consBwd] at hs ⊢; rw [Walk.consBwd_append, Walk.evalAt_consBwd]
    split_ifs with hle
    · have hr0 : r.length = 0 := le_antisymm (by linarith) r.length_nonneg
      rw [G.edgeMap_of_le_zero e (by linarith), hsrc, q.evalAt_of_le_zero (by linarith),
        Walk.eq_of_length_eq_zero hr0]
    · rw [ih q (by linarith)]; congr 1; ring
private lemma evalAt_reverse_step {u v w : V} (d : Dir BEdge) (hsrc : G.dirSrc d = u)
    (htgt : G.dirTgt d = v) (p : G.Walk v w)
    (ih : ∀ s, p.reverse.evalAt s = p.evalAt (p.length - s)) (s : ℝ) :
    (p.reverse.append ((Walk.singleDir d.rev).cast (by rw [G.dirSrc_rev, htgt])
      (by rw [G.dirTgt_rev, hsrc]))).evalAt s =
      if G.edgeLen d.edge + p.length - s ≤ G.edgeLen d.edge then
        G.dirEdgeMap d (G.edgeLen d.edge + p.length - s)
      else p.evalAt (G.edgeLen d.edge + p.length - s - G.edgeLen d.edge) := by
  classical
  by_cases hs : s ≤ p.length
  · rw [Walk.evalAt_append_left _ _ (by simpa using hs), ih]; split_ifs with hle
    · rw [G.dirEdgeMap_of_ge_edgeLen d (by linarith), htgt, p.evalAt_of_le_zero (by linarith)]
    · congr 1; ring
  · rw [Walk.evalAt_append_right _ _ (by simpa using le_of_not_ge hs), Walk.evalAt_cast,
      p.length_reverse]
    have hsing : ∀ t, (Walk.singleDir (G := G) d.rev).evalAt t =
        if t ≤ G.edgeLen d.edge then G.dirEdgeMap d (G.edgeLen d.edge - t) else .vertex u := by
      intro t; rcases d with ⟨e, _ | _⟩
      · change (Walk.consFwd e rfl rfl (.nil _)).evalAt t = _
        rw [Walk.evalAt_consFwd]; split_ifs
        · change G.edgeMap e t = G.edgeMap e (G.edgeLen e - (G.edgeLen e - t)); congr 1; ring
        · exact congrArg Point.vertex hsrc
      · change (Walk.consBwd e rfl rfl (.nil _)).evalAt t = _
        rw [Walk.evalAt_consBwd]; split_ifs; · rfl
        · exact congrArg Point.vertex hsrc
    rw [hsing]; split_ifs
    · congr 1; ring
    · linarith
    · rw [G.dirEdgeMap_of_le_zero d (by linarith), hsrc]
    · linarith
/-- Reversing a walk reverses its arc-length parameterization:
`w.reverse.evalAt s = w.evalAt (w.length - s)` for every `s : ℝ`. -/
theorem Walk.evalAt_reverse {u v : V} (w : G.Walk u v) (s : ℝ) :
    w.reverse.evalAt s = w.evalAt (w.length - s) := by
  classical
  induction w generalizing s with
  | nil _ => rfl
  | consFwd e hs ht p ih =>
    subst hs; subst ht; rw [Walk.reverse_consFwd, Walk.length_consFwd, Walk.evalAt_consFwd]
    exact evalAt_reverse_step (.fwd e) rfl rfl p ih s
  | consBwd e ht hs p ih =>
    subst ht; subst hs; rw [Walk.reverse_consBwd, Walk.length_consBwd, Walk.evalAt_consBwd]
    exact evalAt_reverse_step (.bwd e) rfl rfl p ih s
private lemma dist_piecewise_lipschitz {α : Type*} [PseudoMetricSpace α] {f g : ℝ → α} {L : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ |t - s|) (hg : ∀ s t, dist (g s) (g t) ≤ |t - s|)
    (hglue : f L = g 0) (s t : ℝ) :
    dist (if s ≤ L then f s else g (s - L)) (if t ≤ L then f t else g (t - L)) ≤ |t - s| := by
  split_ifs with hs ht ht
  · exact hf s t
  · calc dist (f s) (g (t - L)) ≤ dist (f s) (f L) + dist (g 0) (g (t - L)) := by
          rw [← hglue]; exact dist_triangle _ _ _
      _ ≤ |L - s| + |t - L - 0| := add_le_add (hf s L) (hg 0 (t - L))
      _ = |t - s| := by
          rw [abs_of_nonneg (by linarith), sub_zero, abs_of_pos (by linarith),
            abs_of_pos (by linarith)]; ring
  · calc dist (g (s - L)) (f t) ≤ dist (g (s - L)) (g 0) + dist (f L) (f t) := by
          rw [hglue]; exact dist_triangle _ _ _
      _ ≤ |0 - (s - L)| + |t - L| := add_le_add (hg (s - L) 0) (hf L t)
      _ = |t - s| := by
          rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; ring
  · exact (hg (s - L) (t - L)).trans_eq (by congr 1; ring)
/-- `Walk.evalAt` is `1`-Lipschitz on `ℝ` for every walk on a walk-preconnected metric graph. -/
theorem Walk.dist_evalAt_le [Fact G.IsPreconnected] {u v : V} (w : G.Walk u v) (s t : ℝ) :
    dist (w.evalAt s) (w.evalAt t) ≤ |t - s| := by
  classical
  induction w generalizing s t with
  | nil _ => simp
  | consFwd e _ htgt p ih =>
    rw [Walk.evalAt_consFwd, Walk.evalAt_consFwd]
    exact dist_piecewise_lipschitz (G.dist_edgeMap_le e) ih
      (by rw [G.edgeMap_edgeLen, htgt, p.evalAt_zero]) s t
  | consBwd e _ hsrc p ih =>
    rw [Walk.evalAt_consBwd, Walk.evalAt_consBwd]
    exact dist_piecewise_lipschitz
      (fun a b ↦ (G.dist_edgeMap_le e _ _).trans_eq (by
        rw [show G.edgeLen e - b - (G.edgeLen e - a) = -(b - a) by ring, abs_neg]))
      ih (by rw [sub_self, G.edgeMap_zero, hsrc, p.evalAt_zero]) s t
/-- `Walk.evalAt` is continuous for every combinatorial walk on a walk-preconnected metric graph. -/
theorem Walk.continuous_evalAt [Fact G.IsPreconnected] {u v : V} (w : G.Walk u v) :
    Continuous w.evalAt :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using w.dist_evalAt_le s t).continuous
end CombinatorialWalkAPI

/-! ### 3. Graph Maps and Topological Realizations -/

section GraphMaps
/-- Combinatorial graph map between rayless metric multigraphs `G₁` and `G₂`, sending vertices to
vertices and each bounded edge `e` to a combinatorial walk from `onVertex (G₁.src e)` to
`onVertex (G₁.tgt e)`. -/
@[ext]
structure GraphMap {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MetricGraph V₁ E₁ Empty) (G₂ : MetricGraph V₂ E₂ Empty) where
  /-- Image vertex map `V₁ → V₂`. -/
  onVertex : V₁ → V₂
  /-- Image walk in `G₂` for each bounded edge of `G₁`. -/
  onEdge : ∀ e : E₁, G₂.Walk (onVertex (G₁.src e)) (onVertex (G₁.tgt e))

namespace GraphMap
section BasicOps
variable {V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}
  {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}
  {G₃ : MetricGraph V₃ E₃ Empty} {G₄ : MetricGraph V₄ E₄ Empty}
/-- Identity graph map on a rayless metric multigraph `G`. -/
def id (G : MetricGraph V₁ E₁ Empty) : GraphMap G G :=
  ⟨_root_.id, fun e ↦ .consFwd e rfl rfl (.nil _)⟩
@[simp, grind =] lemma id_onVertex (G : MetricGraph V₁ E₁ Empty) (v : V₁) :
    (GraphMap.id G).onVertex v = v := rfl
@[simp, grind =] lemma id_onEdge (G : MetricGraph V₁ E₁ Empty) (e : E₁) :
    (GraphMap.id G).onEdge e = .consFwd e rfl rfl (.nil _) := rfl
/-- Image walk of an oriented edge `d : Dir E₁` under `f : GraphMap G₁ G₂`. -/
def mapDirWalk (f : GraphMap G₁ G₂) :
    ∀ d : Dir E₁, G₂.Walk (f.onVertex (G₁.dirSrc d)) (f.onVertex (G₁.dirTgt d))
  | ⟨e, true⟩ => f.onEdge e
  | ⟨e, false⟩ => (f.onEdge e).reverse
@[simp, grind =] lemma mapDirWalk_fwd (f : GraphMap G₁ G₂) (e : E₁) :
    f.mapDirWalk (.fwd e) = f.onEdge e := rfl
@[simp, grind =] lemma mapDirWalk_bwd (f : GraphMap G₁ G₂) (e : E₁) :
    f.mapDirWalk (.bwd e) = (f.onEdge e).reverse := rfl
@[simp, grind =] lemma length_mapDirWalk (f : GraphMap G₁ G₂) (d : Dir E₁) :
    (f.mapDirWalk d).length = (f.onEdge d.edge).length :=
  match d with | ⟨e, false⟩ => (f.onEdge e).length_reverse | ⟨_, true⟩ => rfl
@[simp, grind =] lemma stepLength_mapDirWalk (f : GraphMap G₁ G₂) (d : Dir E₁) :
    (f.mapDirWalk d).stepLength = (f.onEdge d.edge).stepLength :=
  match d with | ⟨e, false⟩ => (f.onEdge e).stepLength_reverse | ⟨_, true⟩ => rfl
@[simp, grind =] lemma mapDirWalk_rev (f : GraphMap G₁ G₂) (d : Dir E₁) :
    f.mapDirWalk d.rev = (f.mapDirWalk d).reverse.cast
      (congrArg f.onVertex (G₁.dirSrc_rev d).symm) (congrArg f.onVertex (G₁.dirTgt_rev d).symm) :=
  match d with | ⟨e, false⟩ => (f.onEdge e).reverse_reverse.symm | ⟨_, true⟩ => rfl
/-- Pushforward of a combinatorial walk in `G₁` along `f : GraphMap G₁ G₂`. -/
def mapWalk (f : GraphMap G₁ G₂) :
    ∀ {u v : V₁}, G₁.Walk u v → G₂.Walk (f.onVertex u) (f.onVertex v)
  | _, _, .nil u => .nil (f.onVertex u)
  | _, _, .consFwd e hs ht p =>
    ((f.onEdge e).cast (congrArg f.onVertex hs) (congrArg f.onVertex ht)).append (f.mapWalk p)
  | _, _, .consBwd e ht hs p =>
    ((f.onEdge e).reverse.cast (congrArg f.onVertex ht) (congrArg f.onVertex hs)).append
      (f.mapWalk p)
@[simp, grind =] lemma mapWalk_nil (f : GraphMap G₁ G₂) (u : V₁) :
    f.mapWalk (.nil u) = .nil (f.onVertex u) := rfl
@[simp, grind =] lemma mapWalk_consFwd (f : GraphMap G₁ G₂) {u v w : V₁} (e : E₁)
    (hs : G₁.src e = u) (ht : G₁.tgt e = v) (p : G₁.Walk v w) :
    f.mapWalk (.consFwd e hs ht p) =
      ((f.onEdge e).cast (congrArg f.onVertex hs) (congrArg f.onVertex ht)).append
        (f.mapWalk p) := rfl
@[simp, grind =] lemma mapWalk_consBwd (f : GraphMap G₁ G₂) {u v w : V₁} (e : E₁)
    (ht : G₁.tgt e = u) (hs : G₁.src e = v) (p : G₁.Walk v w) :
    f.mapWalk (.consBwd e ht hs p) =
      ((f.onEdge e).reverse.cast (congrArg f.onVertex ht) (congrArg f.onVertex hs)).append
        (f.mapWalk p) := rfl
@[simp, grind =] lemma mapWalk_cast (f : GraphMap G₁ G₂) {u u' v v' : V₁} (p : G₁.Walk u v)
    (hu : u = u') (hv : v = v') :
    f.mapWalk (p.cast hu hv) =
      (f.mapWalk p).cast (congrArg f.onVertex hu) (congrArg f.onVertex hv) := by
  subst hu; subst hv; rfl
@[simp, grind =] lemma mapWalk_singleDir (f : GraphMap G₁ G₂) (d : Dir E₁) :
    f.mapWalk (.singleDir d) = f.mapDirWalk d :=
  match d with
  | ⟨e, false⟩ => (f.onEdge e).reverse.append_nil | ⟨e, true⟩ => (f.onEdge e).append_nil
@[simp, grind =] theorem mapWalk_append (f : GraphMap G₁ G₂) {u v w : V₁}
    (p : G₁.Walk u v) (q : G₁.Walk v w) :
    f.mapWalk (p.append q) = (f.mapWalk p).append (f.mapWalk q) := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, Walk.append_assoc]
@[simp, grind =] theorem mapWalk_reverse (f : GraphMap G₁ G₂) {u v : V₁} (p : G₁.Walk u v) :
    f.mapWalk p.reverse = (f.mapWalk p).reverse := by
  induction p with
  | nil _ => rfl
  | consFwd _ hs ht _ ih => subst hs; subst ht; simp [ih]
  | consBwd _ ht hs _ ih => subst ht; subst hs; simp [ih]
@[simp, grind =] lemma mapWalk_id {u v : V₁} (p : G₁.Walk u v) :
    (GraphMap.id G₁).mapWalk p = p := by
  induction p with
  | nil _ => rfl
  | consFwd _ hs ht _ ih => subst hs; subst ht; simp [ih]
  | consBwd _ ht hs _ ih => subst ht; subst hs; simp [ih]
/-- Composition of two combinatorial graph maps. -/
def comp (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂) : GraphMap G₁ G₃ :=
  ⟨g.onVertex ∘ f.onVertex, fun e ↦ g.mapWalk (f.onEdge e)⟩
@[simp, grind =] lemma comp_onVertex (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂) (v : V₁) :
    (g.comp f).onVertex v = g.onVertex (f.onVertex v) := rfl
@[simp, grind =] lemma comp_onEdge (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂) (e : E₁) :
    (g.comp f).onEdge e = g.mapWalk (f.onEdge e) := rfl
@[simp, grind =] lemma comp_mapDirWalk (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂) (d : Dir E₁) :
    (g.comp f).mapDirWalk d = g.mapWalk (f.mapDirWalk d) :=
  match d with | ⟨e, false⟩ => (g.mapWalk_reverse (f.onEdge e)).symm | ⟨_, true⟩ => rfl
@[simp, grind =] theorem mapWalk_comp (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂)
    {u v : V₁} (p : G₁.Walk u v) : (g.comp f).mapWalk p = g.mapWalk (f.mapWalk p) := by
  induction p with
  | nil _ => rfl
  | consFwd _ hs ht _ ih => subst hs; subst ht; simp [ih]
  | consBwd _ ht hs _ ih => subst ht; subst hs; simp [ih]
@[simp, grind =] theorem comp_id (f : GraphMap G₁ G₂) : f.comp (GraphMap.id G₁) = f :=
  GraphMap.ext rfl (heq_of_eq (funext fun e ↦ (f.onEdge e).append_nil))
@[simp, grind =] theorem id_comp (f : GraphMap G₁ G₂) : (GraphMap.id G₂).comp f = f :=
  GraphMap.ext rfl (heq_of_eq (funext fun e ↦ mapWalk_id (f.onEdge e)))
@[simp, grind =] theorem comp_assoc (h : GraphMap G₃ G₄) (g : GraphMap G₂ G₃)
    (f : GraphMap G₁ G₂) : (h.comp g).comp f = h.comp (g.comp f) :=
  GraphMap.ext rfl (heq_of_eq (funext fun e ↦ mapWalk_comp h g (f.onEdge e)))
/-- `n`-fold iterate of a graph endomorphism `f : GraphMap G G`. -/
def pow (f : GraphMap G₁ G₁) : ℕ → GraphMap G₁ G₁
  | 0 => GraphMap.id G₁
  | n + 1 => f.comp (f.pow n)
@[simp, grind =] lemma pow_zero (f : GraphMap G₁ G₁) : f.pow 0 = GraphMap.id G₁ := rfl
@[simp, grind =] lemma pow_succ (f : GraphMap G₁ G₁) (n : ℕ) : f.pow (n + 1) = f.comp (f.pow n) :=
  rfl
@[grind =] lemma pow_one (f : GraphMap G₁ G₁) : f.pow 1 = f := by simp
@[simp, grind =] theorem pow_add (f : GraphMap G₁ G₁) (m n : ℕ) :
    f.pow (m + n) = (f.pow m).comp (f.pow n) := by
  induction m with
  | zero => simp
  | succ _ ih => rw [Nat.succ_add, pow_succ, ih, pow_succ, comp_assoc]
lemma pow_succ' (f : GraphMap G₁ G₁) (n : ℕ) : f.pow (n + 1) = (f.pow n).comp f := by
  simpa using f.pow_add n 1
/-- A graph map is non-collapsing if every bounded edge maps to a walk of positive step length. -/
def IsNonCollapsing (f : GraphMap G₁ G₂) : Prop := ∀ e : E₁, 0 < (f.onEdge e).stepLength
@[grind =] lemma isNonCollapsing_iff (f : GraphMap G₁ G₂) :
    f.IsNonCollapsing ↔ ∀ e : E₁, 0 < (f.onEdge e).stepLength := Iff.rfl
lemma isNonCollapsing_id (G : MetricGraph V₁ E₁ Empty) : (GraphMap.id G).IsNonCollapsing :=
  fun _ ↦ by simp
lemma IsNonCollapsing.mapWalk_stepLength_pos {f : GraphMap G₁ G₂} (hf : f.IsNonCollapsing)
    {u v : V₁} {p : G₁.Walk u v} (hp : 0 < p.stepLength) : 0 < (f.mapWalk p).stepLength := by
  cases p with
  | nil _ => simp at hp
  | consFwd e _ _ _ =>
    rw [mapWalk_consFwd, Walk.stepLength_append, Walk.stepLength_cast]
    exact Nat.add_pos_left (hf e) _
  | consBwd e _ _ _ =>
    rw [mapWalk_consBwd, Walk.stepLength_append, Walk.stepLength_cast, Walk.stepLength_reverse]
    exact Nat.add_pos_left (hf e) _
lemma IsNonCollapsing.comp {g : GraphMap G₂ G₃} {f : GraphMap G₁ G₂}
    (hg : g.IsNonCollapsing) (hf : f.IsNonCollapsing) : (g.comp f).IsNonCollapsing :=
  fun e ↦ hg.mapWalk_stepLength_pos (hf e)
lemma IsNonCollapsing.pow {f : GraphMap G₁ G₁} (hf : f.IsNonCollapsing) (n : ℕ) :
    (f.pow n).IsNonCollapsing := by
  induction n with | zero => exact isNonCollapsing_id G₁ | succ _ ih => exact hf.comp ih
/-- Derivative direction map induced by a non-collapsing graph map `f`: maps each oriented edge
`d` to the initial direction of the walk `f.mapDirWalk d`. -/
def mapDir (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (d : Dir E₁) : Dir E₂ :=
  (f.mapDirWalk d).firstDir (by rw [f.stepLength_mapDirWalk]; exact hf d.edge)
@[simp, grind =] lemma mapDir_fwd (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    f.mapDir hf (.fwd e) = (f.onEdge e).firstDir (hf e) := rfl
@[simp, grind =] lemma mapDir_bwd (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    f.mapDir hf (.bwd e) = ((f.onEdge e).lastDir (hf e)).rev :=
  (f.onEdge e).firstDir_reverse (by simpa using hf e)
/-- `f.mapDir hf d` starts at `f.onVertex (G₁.dirSrc d)`. -/
theorem dirSrc_mapDir (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (d : Dir E₁) :
    G₂.dirSrc (f.mapDir hf d) = f.onVertex (G₁.dirSrc d) := (f.mapDirWalk d).dirSrc_firstDir _
@[simp, grind =] theorem mapDir_id (G : MetricGraph V₁ E₁ Empty) (d : Dir E₁) :
    (GraphMap.id G).mapDir (isNonCollapsing_id G) d = d := by rcases d with ⟨e, _ | _⟩ <;> rfl
lemma firstDir_mapWalk {f : GraphMap G₁ G₂} (hf : f.IsNonCollapsing) {u v : V₁} (p : G₁.Walk u v)
    (hp : 0 < p.stepLength) :
    (f.mapWalk p).firstDir (hf.mapWalk_stepLength_pos hp) = f.mapDir hf (p.firstDir hp) := by
  cases p with
  | nil _ => simp at hp
  | consFwd e hs ht q =>
    subst hs; subst ht
    exact Walk.firstDir_append_of_pos (f.onEdge e) (f.mapWalk q) (hf e) _
  | consBwd e ht hs q =>
    subst ht; subst hs
    exact Walk.firstDir_append_of_pos (f.onEdge e).reverse (f.mapWalk q) (by simpa using hf e) _
lemma lastDir_mapWalk {f : GraphMap G₁ G₂} (hf : f.IsNonCollapsing) {u v : V₁} (p : G₁.Walk u v)
    (hp : 0 < p.stepLength) :
    (f.mapWalk p).lastDir (hf.mapWalk_stepLength_pos hp) =
      (f.mapDir hf (p.lastDir hp).rev).rev := by
  have h1 := (f.mapWalk p).firstDir_reverse (by simpa using hf.mapWalk_stepLength_pos hp)
  have h2 := firstDir_mapWalk hf p.reverse (by simpa using hp)
  have h3 : (f.mapWalk p.reverse).firstDir (hf.mapWalk_stepLength_pos (by simpa using hp)) =
      (f.mapWalk p).reverse.firstDir (by simpa using hf.mapWalk_stepLength_pos hp) := by
    congr 1; exact f.mapWalk_reverse p
  rw [h3, h1, p.firstDir_reverse (by simpa using hp)] at h2
  exact Dir.rev_inj.mp (by simpa using h2)
/-- Derivative direction maps are functorial under composition of non-collapsing graph maps. -/
theorem mapDir_comp {g : GraphMap G₂ G₃} {f : GraphMap G₁ G₂}
    (hg : g.IsNonCollapsing) (hf : f.IsNonCollapsing) (d : Dir E₁) :
    (g.comp f).mapDir (hg.comp hf) d = g.mapDir hg (f.mapDir hf d) := by
  have h1 := firstDir_mapWalk hg (f.mapDirWalk d) (by rw [f.stepLength_mapDirWalk]; exact hf d.edge)
  have h2 : ((g.comp f).mapDirWalk d).firstDir
      (by rw [(g.comp f).stepLength_mapDirWalk]; exact (hg.comp hf) d.edge) =
      (g.mapWalk (f.mapDirWalk d)).firstDir
        (hg.mapWalk_stepLength_pos (by rw [f.stepLength_mapDirWalk]; exact hf d.edge)) := by
    congr 1; exact g.comp_mapDirWalk f d
  exact h2.trans h1
/-- Canonical piecewise-linear topological realization `f.toFun : G₁.Point → G₂.Point` of a
combinatorial graph map `f : GraphMap G₁ G₂`. -/
noncomputable def toFun (f : GraphMap G₁ G₂) : G₁.Point → G₂.Point
  | .vertex v => .vertex (f.onVertex v)
  | .edge e t => (f.onEdge e).evalAt ((f.onEdge e).length / G₁.edgeLen e * t.1)
  | .ray r _ => Empty.elim r
@[simp, grind =] lemma toFun_vertex (f : GraphMap G₁ G₂) (v : V₁) :
    f.toFun (.vertex v) = .vertex (f.onVertex v) := rfl
lemma toFun_edge (f : GraphMap G₁ G₂) (e : E₁) (t : Set.Ioo (0 : ℝ) (G₁.edgeLen e)) :
    f.toFun (.edge e t) = (f.onEdge e).evalAt ((f.onEdge e).length / G₁.edgeLen e * t.1) := rfl
/-- Along `[0, G₁.edgeLen e]`, `f.toFun (G₁.edgeMap e t)` evaluates `f.onEdge e` at constant
speed `(f.onEdge e).length / G₁.edgeLen e`. -/
theorem toFun_edgeMap (f : GraphMap G₁ G₂) (e : E₁) {t : ℝ} (ht : t ∈ Set.Icc 0 (G₁.edgeLen e)) :
    f.toFun (G₁.edgeMap e t) = (f.onEdge e).evalAt ((f.onEdge e).length / G₁.edgeLen e * t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [G₁.edgeMap_zero, Walk.evalAt_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [G₁.edgeMap_edgeLen, toFun_vertex, div_mul_cancel₀ _ (G₁.edgeLen_ne_zero e),
        Walk.evalAt_length]
    · rw [G₁.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩, toFun_edge]
/-- Along `[0, G₁.edgeLen d.edge]`, `f.toFun (G₁.dirEdgeMap d t)` evaluates `f.mapDirWalk d` at
constant speed. -/
theorem toFun_dirEdgeMap (f : GraphMap G₁ G₂) (d : Dir E₁) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (G₁.edgeLen d.edge)) :
    f.toFun (G₁.dirEdgeMap d t) =
      (f.mapDirWalk d).evalAt ((f.mapDirWalk d).length / G₁.edgeLen d.edge * t) := by
  rcases d with ⟨e, _ | _⟩
  · have ht' : G₁.edgeLen e - t ∈ Set.Icc 0 (G₁.edgeLen e) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change f.toFun (G₁.edgeMap e (G₁.edgeLen e - t)) =
      (f.onEdge e).reverse.evalAt ((f.onEdge e).reverse.length / G₁.edgeLen e * t)
    rw [f.toFun_edgeMap e ht', Walk.evalAt_reverse, Walk.length_reverse]
    congr 1; field_simp [G₁.edgeLen_ne_zero e]
  · exact f.toFun_edgeMap e ht
/-- On a graph with finitely many bounded edges, `f.toFun` is globally Lipschitz and therefore
continuous between walk-preconnected rayless metric multigraphs. -/
theorem continuous_toFun [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Finite E₁]
    (f : GraphMap G₁ G₂) : Continuous f.toFun := by
  cases nonempty_fintype E₁
  let M : ℕ := Finset.univ.sup (fun e : E₁ ↦ ⌈(f.onEdge e).length / G₁.edgeLen e⌉₊) + 1
  let L : NNReal := (M : NNReal)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by dsimp [L, M]; positivity
  have hL_ge : ∀ e : E₁, (f.onEdge e).length / G₁.edgeLen e ≤ (L : ℝ) := fun e ↦
    (Nat.le_ceil _).trans <| by
      have h2 := Finset.le_sup (f := fun e' : E₁ ↦ ⌈(f.onEdge e').length / G₁.edgeLen e'⌉₊)
        (Finset.mem_univ e)
      dsimp [L, M]; exact_mod_cast h2.trans (Nat.le_succ _)
  exact (LipschitzWith.of_dist_le_mul (K := L) fun x y ↦ by
    have hpot := G₁.abs_sub_le_dist_of_edge_ray_lipschitz
      (f := fun z ↦ dist (f.toFun x) (f.toFun z) / (L : ℝ))
      (fun e s hs t ht ↦ ?_) (fun r ↦ Empty.elim r) x y
    · rw [dist_self, zero_div, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hL_pos.le),
        div_le_iff₀ hL_pos] at hpot; rwa [mul_comm]
    · rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
      calc |dist (f.toFun x) (f.toFun (G₁.edgeMap e t)) -
              dist (f.toFun x) (f.toFun (G₁.edgeMap e s))|
          ≤ dist (f.toFun (G₁.edgeMap e s)) (f.toFun (G₁.edgeMap e t)) := by
            rw [abs_sub_comm, dist_comm (f.toFun x), dist_comm (f.toFun x)]
            exact abs_dist_sub_le _ _ _
        _ ≤ |(f.onEdge e).length / G₁.edgeLen e * t - (f.onEdge e).length / G₁.edgeLen e * s| := by
            rw [f.toFun_edgeMap e hs, f.toFun_edgeMap e ht]; exact (f.onEdge e).dist_evalAt_le _ _
        _ = (f.onEdge e).length / G₁.edgeLen e * |t - s| := by
            rw [← mul_sub, abs_mul,
              abs_of_nonneg (div_nonneg (f.onEdge e).length_nonneg (G₁.edgeLen_nonneg e))]
        _ ≤ |t - s| * (L : ℝ) := by
            rw [mul_comm |t - s|]
            exact mul_le_mul_of_nonneg_right (hL_ge e) (abs_nonneg _)).continuous
/-- Bundled canonical continuous map `C(G₁.Point, G₂.Point)` realizing `f : GraphMap G₁ G₂`. -/
noncomputable def toContinuousMap [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Finite E₁]
    (f : GraphMap G₁ G₂) : C(G₁.Point, G₂.Point) := ⟨f.toFun, f.continuous_toFun⟩
@[simp, grind =] lemma toContinuousMap_apply [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    [Finite E₁] (f : GraphMap G₁ G₂) (x : G₁.Point) : f.toContinuousMap x = f.toFun x := rfl
end BasicOps
end GraphMap

section Realization
variable {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
  {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty} {G₃ : MetricGraph V₃ E₃ Empty}
/-- A continuous map `F : G₁.Point → G₂.Point` is a topological realization of the combinatorial
graph map `f : GraphMap G₁ G₂` if it agrees with `f.onVertex` on vertices and, along every
bounded edge `e`, subdivides `[0, G₁.edgeLen e]` into strictly increasing subintervals on each of
which `F ∘ G₁.edgeMap e` traverses the corresponding step of `f.onEdge e` by a strictly
increasing continuous homeomorphism onto `[0, G₂.edgeLen d.edge]`. -/
def IsGraphMapRealization [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (f : GraphMap G₁ G₂) (F : G₁.Point → G₂.Point) : Prop :=
  Continuous F ∧
  (∀ v : V₁, F (.vertex v) = .vertex (f.onVertex v)) ∧
  ∀ e : E₁, ∃ t : Fin ((f.onEdge e).stepLength + 1) → ℝ,
    0 < (f.onEdge e).stepLength ∧
    t 0 = 0 ∧
    t ⟨(f.onEdge e).stepLength, Nat.lt_succ_self _⟩ = G₁.edgeLen e ∧
    StrictMono t ∧
    ∀ r : Fin (f.onEdge e).stepLength,
      let d := (f.onEdge e).steps.get r
      ∃ φ : ℝ → ℝ,
        ContinuousOn φ (Set.Icc (t r.castSucc) (t r.succ)) ∧
        StrictMonoOn φ (Set.Icc (t r.castSucc) (t r.succ)) ∧
        φ (t r.castSucc) = 0 ∧
        φ (t r.succ) = G₂.edgeLen d.edge ∧
        ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ), F (G₁.edgeMap e s) = G₂.dirEdgeMap d (φ s)
/-- Any graph map admitting a topological realization is non-collapsing. -/
theorem IsGraphMapRealization.isNonCollapsing [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    {f : GraphMap G₁ G₂} {F : G₁.Point → G₂.Point} (hF : IsGraphMapRealization f F) :
    f.IsNonCollapsing := fun e ↦ by obtain ⟨_, hpos, _⟩ := hF.2.2 e; exact hpos
private def RealizesSteps {V E : Type*} (G : MetricGraph V E Empty) (γ : ℝ → G.Point)
    (a b : ℝ) (l : List (Dir E)) : Prop :=
  ∃ t : Fin (l.length + 1) → ℝ, t 0 = a ∧ t ⟨l.length, Nat.lt_succ_self _⟩ = b ∧ StrictMono t ∧
    ∀ r : Fin l.length, let d := l.get r
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (t r.castSucc) (t r.succ)) ∧
        StrictMonoOn φ (Set.Icc (t r.castSucc) (t r.succ)) ∧
        φ (t r.castSucc) = 0 ∧ φ (t r.succ) = G.edgeLen d.edge ∧
        ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ), γ s = G.dirEdgeMap d (φ s)
private lemma realizesSteps_append {V E : Type*} {G : MetricGraph V E Empty}
    {γ : ℝ → G.Point} {a b c : ℝ} {l₁ l₂ : List (Dir E)}
    (h₁ : RealizesSteps G γ a b l₁) (h₂ : RealizesSteps G γ b c l₂) :
    RealizesSteps G γ a c (l₁ ++ l₂) := by
  obtain ⟨t₁, ht₁0, ht₁l, hm₁, hseg₁⟩ := h₁; obtain ⟨t₂, ht₂0, ht₂l, hm₂, hseg₂⟩ := h₂
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  let t : Fin ((l₁ ++ l₂).length + 1) → ℝ := fun i ↦
    if h : i.1 ≤ l₁.length then t₁ ⟨i.1, Nat.lt_succ_of_le h⟩
    else t₂ ⟨i.1 - l₁.length, by have := i.2; omega⟩
  have ht_le : ∀ (i : Fin ((l₁ ++ l₂).length + 1)) (h : i.1 ≤ l₁.length),
      t i = t₁ ⟨i.1, Nat.lt_succ_of_le h⟩ := fun i h ↦ by dsimp [t]; split_ifs; rfl
  have ht_ge : ∀ (i : Fin ((l₁ ++ l₂).length + 1)) (h : l₁.length ≤ i.1),
      t i = t₂ ⟨i.1 - l₁.length, by have := i.2; omega⟩ := fun i h ↦ by
    dsimp [t]; split_ifs with hle
    · have h1 : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (l₁.length + 1)) =
          ⟨l₁.length, Nat.lt_succ_self _⟩ := Fin.ext (le_antisymm hle h)
      have h2 : (⟨i.1 - l₁.length, by have := i.2; omega⟩ : Fin (l₂.length + 1)) = 0 :=
        Fin.ext (by change i.1 - l₁.length = 0; omega)
      rw [h1, h2, ht₁l, ht₂0]
    · rfl
  refine ⟨t, by rw [ht_le _ (Nat.zero_le _)]; exact ht₁0, ?_,
    Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [ht_ge _ (by change l₁.length ≤ (l₁ ++ l₂).length; omega)]
    have hsub : (⟨(l₁ ++ l₂).length - l₁.length, by omega⟩ : Fin (l₂.length + 1)) =
        ⟨l₂.length, Nat.lt_succ_self _⟩ :=
      Fin.ext (by change (l₁ ++ l₂).length - l₁.length = l₂.length; omega)
    rw [hsub]; exact ht₂l
  · by_cases hr : r.1 < l₁.length
    · rw [ht_le r.castSucc hr.le, ht_le r.succ hr]; exact hm₁ (by change r.1 < r.1 + 1; omega)
    · have hrge : l₁.length ≤ r.1 := not_lt.mp hr
      rw [ht_ge r.castSucc (by simp [hrge]), ht_ge r.succ (by simp; omega)]
      exact hm₂ (by change r.1 - l₁.length < r.1 + 1 - l₁.length; omega)
  · by_cases hr : r.1 < l₁.length
    · have hget : (l₁ ++ l₂).get r = l₁.get ⟨r.1, hr⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hr]
      have hc1 : t r.castSucc = t₁ (⟨r.1, hr⟩ : Fin l₁.length).castSucc := ht_le r.castSucc hr.le
      have hc2 : t r.succ = t₁ (⟨r.1, hr⟩ : Fin l₁.length).succ := ht_le r.succ hr
      obtain ⟨φ, hφ⟩ := hseg₁ ⟨r.1, hr⟩; exact ⟨φ, by simpa only [hget, hc1, hc2] using hφ⟩
    · have hrge : l₁.length ≤ r.1 := not_lt.mp hr
      have hr2 : r.1 - l₁.length < l₂.length := by have := r.2; omega
      have hget : (l₁ ++ l₂).get r = l₂.get ⟨r.1 - l₁.length, hr2⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hrge]
      have hc1 : t r.castSucc = t₂ (⟨r.1 - l₁.length, hr2⟩ : Fin l₂.length).castSucc :=
        ht_ge r.castSucc (by simp [hrge])
      have hc2 : t r.succ = t₂ (⟨r.1 - l₁.length, hr2⟩ : Fin l₂.length).succ := by
        rw [ht_ge r.succ (by simp; omega)]; congr 1; exact Fin.ext (by simp; omega)
      obtain ⟨φ, hφ⟩ := hseg₂ ⟨r.1 - l₁.length, hr2⟩
      exact ⟨φ, by simpa only [hget, hc1, hc2] using hφ⟩
private lemma exists_pullback_subdiv {a b c d : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hmono : StrictMonoOn φ (Set.Icc a b))
    (hφa : φ a = c) (hφb : φ b = d) {n : ℕ} (u : Fin (n + 1) → ℝ)
    (hu0 : u 0 = c) (hul : u ⟨n, Nat.lt_succ_self _⟩ = d) (humono : StrictMono u) (hab : a ≤ b) :
    ∃ s : Fin (n + 1) → ℝ, s 0 = a ∧ s ⟨n, Nat.lt_succ_self _⟩ = b ∧ StrictMono s ∧
      ∀ i, s i ∈ Set.Icc a b ∧ φ (s i) = u i := by
  have himg : ∀ i, ∃ x ∈ Set.Icc a b, φ x = u i := fun i ↦
    intermediate_value_Icc hab hcont <| by
      rw [hφa, hφb, ← hu0, ← hul]
      exact ⟨humono.monotone (Fin.zero_le i), humono.monotone (Fin.le_last i)⟩
  choose s hs_mem hs_eq using himg
  refine ⟨s, hmono.injOn (hs_mem 0) ⟨le_rfl, hab⟩ ((hs_eq 0).trans (hu0.trans hφa.symm)),
    hmono.injOn (hs_mem _) ⟨hab, le_rfl⟩ ((hs_eq _).trans (hul.trans hφb.symm)),
    fun i j hij ↦ by
      by_contra hle; have hφle := hmono.monotoneOn (hs_mem j) (hs_mem i) (not_lt.mp hle)
      rw [hs_eq j, hs_eq i] at hφle; exact (humono hij).not_ge hφle,
    fun i ↦ ⟨hs_mem i, hs_eq i⟩⟩
private lemma realizesSteps_comp {V E : Type*} {G : MetricGraph V E Empty}
    {γ : ℝ → G.Point} {a b c d : ℝ} {φ : ℝ → ℝ} {l : List (Dir E)}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hmono : StrictMonoOn φ (Set.Icc a b))
    (hφa : φ a = c) (hφb : φ b = d) (hab : a ≤ b) (hγ : RealizesSteps G γ c d l) :
    RealizesSteps G (γ ∘ φ) a b l := by
  obtain ⟨u, hu0, hul, humono, hseg⟩ := hγ
  obtain ⟨s, hs0, hsl, hsmono, hspec⟩ :=
    exists_pullback_subdiv hcont hmono hφa hφb u hu0 hul humono hab
  refine ⟨s, hs0, hsl, hsmono, fun k ↦ ?_⟩
  obtain ⟨ψ, hψc, hψm, hψ0, hψ1, hψeq⟩ := hseg k
  have hsub : Set.Icc (s k.castSucc) (s k.succ) ⊆ Set.Icc a b :=
    fun x hx ↦ ⟨(hspec k.castSucc).1.1.trans hx.1, hx.2.trans (hspec k.succ).1.2⟩
  have hmap : Set.MapsTo φ (Set.Icc (s k.castSucc) (s k.succ))
      (Set.Icc (u k.castSucc) (u k.succ)) :=
    fun x hx ↦ ⟨(hspec k.castSucc).2 ▸ hmono.monotoneOn (hspec k.castSucc).1 (hsub hx) hx.1,
      (hspec k.succ).2 ▸ hmono.monotoneOn (hsub hx) (hspec k.succ).1 hx.2⟩
  exact ⟨ψ ∘ φ, hψc.comp (hcont.mono hsub) hmap,
    fun x₁ hx₁ x₂ hx₂ hlt ↦ hψm (hmap hx₁) (hmap hx₂) (hmono (hsub hx₁) (hsub hx₂) hlt),
    by simp [(hspec k.castSucc).2, hψ0], by simp [(hspec k.succ).2, hψ1],
    fun x hx ↦ hψeq (φ x) (hmap hx)⟩
private lemma realizesSteps_congr {V E : Type*} {G : MetricGraph V E Empty}
    {γ₁ γ₂ : ℝ → G.Point} {a b : ℝ} {l : List (Dir E)} (h : RealizesSteps G γ₁ a b l)
    (heq : ∀ s ∈ Set.Icc a b, γ₁ s = γ₂ s) : RealizesSteps G γ₂ a b l := by
  obtain ⟨t, ht0, htl, htm, hseg⟩ := h
  refine ⟨t, ht0, htl, htm, fun r ↦ ?_⟩
  obtain ⟨φ, hc, hm, h0, h1, hγ⟩ := hseg r
  refine ⟨φ, hc, hm, h0, h1, fun s hs ↦ ?_⟩
  have hdom : s ∈ Set.Icc a b :=
    ⟨(ht0 ▸ htm.monotone (Fin.zero_le r.castSucc)).trans hs.1,
      hs.2.trans (htl ▸ htm.monotone (Fin.le_last r.succ))⟩
  exact (heq s hdom).symm.trans (hγ s hs)
private lemma realizesSteps_evalAt_cons {V E : Type*} {G : MetricGraph V E Empty}
    {u' v' v : V} (d : Dir E) (hsrc : G.dirSrc d = u') (htgt : G.dirTgt d = v')
    (p : G.Walk v' v) (ih : RealizesSteps G p.evalAt 0 p.length p.steps) :
    RealizesSteps G (((Walk.singleDir d).cast hsrc htgt).append p).evalAt 0
      (G.edgeLen d.edge + p.length) (d :: p.steps) := by
  have h1 : RealizesSteps G (G.dirEdgeMap d) 0 (G.edgeLen d.edge) [d] :=
    ⟨![0, G.edgeLen d.edge], rfl, rfl,
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ by fin_cases r; exact G.edgeLen_pos d.edge,
      fun r ↦ by fin_cases r; exact ⟨_root_.id, continuousOn_id, fun _ _ _ _ h ↦ h, rfl, rfl,
        fun _ _ ↦ rfl⟩⟩
  have h1' : RealizesSteps G (((Walk.singleDir d).cast hsrc htgt).append p).evalAt 0
      (G.edgeLen d.edge) [d] := realizesSteps_congr h1 fun s hs ↦ by
    rw [Walk.evalAt_append_left _ _ (by simpa using hs.2), Walk.evalAt_cast]
    rcases d with ⟨e, _ | _⟩
    · classical
      change G.edgeMap e (G.edgeLen e - s) = (Walk.consBwd e rfl rfl (.nil _)).evalAt s
      rw [Walk.evalAt_consBwd]; split_ifs with hle; · rfl
      · exact absurd hs.2 hle
    · classical
      change G.edgeMap e s = (Walk.consFwd e rfl rfl (.nil _)).evalAt s
      rw [Walk.evalAt_consFwd]; split_ifs with hle; · rfl
      · exact absurd hs.2 hle
  have h2 : RealizesSteps G (p.evalAt ∘ (fun s ↦ s - G.edgeLen d.edge))
      (G.edgeLen d.edge) (G.edgeLen d.edge + p.length) p.steps :=
    realizesSteps_comp (continuous_id.sub continuous_const).continuousOn
      (fun _ _ _ _ h ↦ sub_lt_sub_right h _) (sub_self _) (add_sub_cancel_left _ _)
      (by linarith [p.length_nonneg]) ih
  have h2' : RealizesSteps G (((Walk.singleDir d).cast hsrc htgt).append p).evalAt
      (G.edgeLen d.edge) (G.edgeLen d.edge + p.length) p.steps :=
    realizesSteps_congr h2 fun s hs ↦ by
      have hlen : ((Walk.singleDir (G := G) d).cast hsrc htgt).length = G.edgeLen d.edge := by
        simp [Walk.length_singleDir]
      have h := Walk.evalAt_append_right ((Walk.singleDir d).cast hsrc htgt) p (hlen ▸ hs.1)
      rw [hlen] at h; exact h.symm
  exact realizesSteps_append h1' h2'
private lemma realizesSteps_evalAt {V E : Type*} {G : MetricGraph V E Empty} {u v : V}
    (w : G.Walk u v) : RealizesSteps G w.evalAt 0 w.length w.steps := by
  induction w with
  | nil u =>
    exact ⟨fun _ ↦ 0, rfl, rfl, fun i j hij ↦ by
      have hi := i.2; have hj := j.2; simp at hi hj; omega, fun r ↦ Fin.elim0 r⟩
  | consFwd e hs ht p ih =>
    subst hs; subst ht; exact realizesSteps_evalAt_cons (.fwd e) rfl rfl p ih
  | consBwd e ht hs p ih =>
    subst ht; subst hs; exact realizesSteps_evalAt_cons (.bwd e) rfl rfl p ih
/-- The canonical continuous map `f.toFun` of a non-collapsing graph map `f` (with finite `E₁`)
is a topological realization of `f`. -/
theorem isGraphMapRealization_toFun [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Finite E₁]
    {f : GraphMap G₁ G₂} (hf : f.IsNonCollapsing) : IsGraphMapRealization f f.toFun := by
  refine ⟨f.continuous_toFun, f.toFun_vertex, fun e ↦ ?_⟩
  let w := f.onEdge e
  have ha_pos : 0 < w.length / G₁.edgeLen e :=
    div_pos (w.length_pos_of_stepLength_pos (hf e)) (G₁.edgeLen_pos e)
  obtain ⟨t, ht0, htl, htmono, hseg⟩ := realizesSteps_congr
    (realizesSteps_comp (γ := w.evalAt) (φ := fun s ↦ w.length / G₁.edgeLen e * s)
      (continuous_const.mul continuous_id).continuousOn
      (fun _ _ _ _ h ↦ mul_lt_mul_of_pos_left h ha_pos) (mul_zero _)
      (div_mul_cancel₀ _ (G₁.edgeLen_ne_zero e)) (G₁.edgeLen_nonneg e) (realizesSteps_evalAt w))
    (fun s hs ↦ (f.toFun_edgeMap e hs).symm)
  exact ⟨t, hf e, ht0, htl, htmono, hseg⟩
/-- The identity map `id : G.Point → G.Point` realizes `GraphMap.id G`. -/
theorem isGraphMapRealization_id [Fact G₁.IsPreconnected] :
    IsGraphMapRealization (GraphMap.id G₁) _root_.id :=
  ⟨continuous_id, fun _ ↦ rfl, fun e ↦
    ⟨![0, G₁.edgeLen e], Nat.zero_lt_one, rfl, rfl,
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ by fin_cases r; exact G₁.edgeLen_pos e,
      fun r ↦ by fin_cases r; exact ⟨_root_.id, continuousOn_id, fun _ _ _ _ h ↦ h, rfl, rfl,
        fun _ _ ↦ rfl⟩⟩⟩
private lemma isGraphMapRealization_dirEdge [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    {f : GraphMap G₁ G₂} {F : G₁.Point → G₂.Point} (hF : IsGraphMapRealization f F) (d : Dir E₁) :
    RealizesSteps G₂ (fun s ↦ F (G₁.dirEdgeMap d s)) 0 (G₁.edgeLen d.edge)
      (f.mapDirWalk d).steps := by
  rcases d with ⟨e, _ | _⟩
  · obtain ⟨t, _, ht0, htl, htmono, hseg⟩ := hF.2.2 e
    let m := (f.onEdge e).stepLength
    have hm : (f.mapDirWalk ⟨e, false⟩).steps.length = m := (f.onEdge e).stepLength_reverse
    let t' : Fin ((f.mapDirWalk ⟨e, false⟩).steps.length + 1) → ℝ :=
      fun i ↦ G₁.edgeLen e - t ⟨m - i.1, by have := i.2; omega⟩
    refine ⟨t', by dsimp [t']; simp [m, htl], ?_, fun i j hij ↦ ?_, fun r ↦ ?_⟩
    · dsimp [t']
      have hsub : (⟨m - (f.mapDirWalk ⟨e, false⟩).steps.length, by omega⟩ : Fin (m + 1)) = 0 :=
        Fin.ext (by simp [hm])
      rw [hsub, ht0, sub_zero]
    · dsimp [t']
      exact sub_lt_sub_left (htmono (show (⟨m - j.1, by have := j.2; omega⟩ : Fin (m + 1)) <
        ⟨m - i.1, by have := i.2; omega⟩ from by change m - j.1 < m - i.1; have := j.2; omega)) _
    · let r' : Fin m := ⟨m - 1 - r.1, by have := r.2; omega⟩
      obtain ⟨φ, hcont, hmono, hφ0, hφ1, hfeq⟩ := hseg r'
      have hstep : (f.mapDirWalk ⟨e, false⟩).steps.get r = ((f.onEdge e).steps.get r').rev := by
        change (f.onEdge e).reverse.steps[r.1] = ((f.onEdge e).steps[r'.1]).rev
        simp only [Walk.steps_reverse, List.getElem_map, List.getElem_reverse]; rfl
      have hrc1 : t r'.castSucc = G₁.edgeLen e - t' r.succ := by
        dsimp [t', r']; rw [show (⟨m - 1 - r.1, by have := r.2; omega⟩ : Fin (m + 1)) =
          ⟨m - (r.1 + 1), by have := r.2; omega⟩ from
          Fin.ext (by change m - 1 - r.1 = m - (r.1 + 1); omega)]; ring
      have hrc2 : t r'.succ = G₁.edgeLen e - t' r.castSucc := by
        dsimp [t', r']; rw [show (⟨m - 1 - r.1 + 1, by have := r.2; omega⟩ : Fin (m + 1)) =
          ⟨m - r.1, by have := r.2; omega⟩ from
          Fin.ext (by change m - 1 - r.1 + 1 = m - r.1; have := r.2; omega)]; ring
      let d₀ := (f.onEdge e).steps.get r'
      let ψ : ℝ → ℝ := fun s ↦ G₂.edgeLen d₀.edge - φ (G₁.edgeLen e - s)
      have hmap : Set.MapsTo (fun s ↦ G₁.edgeLen e - s)
          (Set.Icc (t' r.castSucc) (t' r.succ)) (Set.Icc (t r'.castSucc) (t r'.succ)) :=
        fun s hs ↦ ⟨by linarith [hs.2, hrc1], by linarith [hs.1, hrc2]⟩
      refine ⟨ψ, continuousOn_const.sub
          (hcont.comp (continuous_const.sub continuous_id).continuousOn hmap),
        fun s₁ hs₁ s₂ hs₂ hlt ↦ by dsimp [ψ]; linarith [hmono (hmap hs₂) (hmap hs₁) (by linarith)],
        by dsimp [ψ]; rw [← hrc2, hφ1, sub_self],
        by dsimp [ψ]; rw [← hrc1, hφ0, sub_zero]
           exact congrArg (fun d ↦ G₂.edgeLen d.edge) hstep.symm,
        fun s hs ↦ ?_⟩
      change F (G₁.edgeMap e (G₁.edgeLen e - s)) =
        G₂.dirEdgeMap ((f.mapDirWalk ⟨e, false⟩).steps.get r) (ψ s)
      rw [hfeq (G₁.edgeLen e - s) (hmap hs), hstep, G₂.dirEdgeMap_rev]; congr 1; dsimp [ψ, d₀]; ring
  · obtain ⟨t, _, ht0, htl, hm, hseg⟩ := hF.2.2 e; exact ⟨t, ht0, htl, hm, hseg⟩
/-- Topological realizations are closed under composition: if `F₂` realizes `g` and `F₁` realizes
`f`, then `F₂ ∘ F₁` realizes `g.comp f`. -/
theorem IsGraphMapRealization.comp [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    [Fact G₃.IsPreconnected] {g : GraphMap G₂ G₃} {f : GraphMap G₁ G₂}
    {F₂ : G₂.Point → G₃.Point} {F₁ : G₁.Point → G₂.Point}
    (hF₂ : IsGraphMapRealization g F₂) (hF₁ : IsGraphMapRealization f F₁) :
    IsGraphMapRealization (g.comp f) (F₂ ∘ F₁) := by
  refine ⟨hF₂.1.comp hF₁.1, fun v ↦ by simp [hF₁.2.1, hF₂.2.1], fun e ↦ ?_⟩
  obtain ⟨t₁, _, ht₁0, ht₁l, ht₁mono, hseg₁⟩ := hF₁.2.2 e
  let m := (f.onEdge e).stepLength
  have hpiece : ∀ r : Fin m,
      RealizesSteps G₃ (fun s ↦ F₂ (F₁ (G₁.edgeMap e s))) (t₁ r.castSucc) (t₁ r.succ)
        (g.mapDirWalk ((f.onEdge e).steps.get r)).steps := fun r ↦ by
    obtain ⟨φ₁, hcont₁, hmono₁, hφ₁0, hφ₁1, hF₁eq⟩ := hseg₁ r
    exact realizesSteps_congr
      (realizesSteps_comp hcont₁ hmono₁ hφ₁0 hφ₁1
        (ht₁mono (Fin.castSucc_lt_succ (i := r))).le (isGraphMapRealization_dirEdge hF₂ _))
      (fun s hs ↦ (congrArg F₂ (hF₁eq s hs)).symm)
  have hsteps_eq : ∀ {u v : V₂} (w : G₂.Walk u v),
      (g.mapWalk w).steps = (w.steps.map (fun d ↦ (g.mapDirWalk d).steps)).flatten := by
    intro u v w; induction w with
    | nil _ => rfl
    | consFwd _ _ _ _ ih => simp [Walk.steps_append, ih]
    | consBwd _ _ _ _ ih => simp [Walk.steps_append, ih]
  have hjoin : ∀ (k : ℕ) (hk : k ≤ m),
      RealizesSteps G₃ (fun s ↦ F₂ (F₁ (G₁.edgeMap e s))) (t₁ 0) (t₁ ⟨k, Nat.lt_succ_of_le hk⟩)
        (((f.onEdge e).steps.take k).map (fun d ↦ (g.mapDirWalk d).steps)).flatten := by
    intro k; induction k with
    | zero => intro _; exact ⟨fun _ ↦ t₁ 0, rfl, rfl, fun i j hij ↦ by
        have hi := i.2; have hj := j.2; simp at hi hj; omega, fun r ↦ Fin.elim0 r⟩
    | succ k ih =>
      intro hk; let rk : Fin m := ⟨k, hk⟩
      have hL : (((f.onEdge e).steps.take (k + 1)).map (fun d ↦ (g.mapDirWalk d).steps)).flatten =
          (((f.onEdge e).steps.take k).map (fun d ↦ (g.mapDirWalk d).steps)).flatten ++
            (g.mapDirWalk ((f.onEdge e).steps.get rk)).steps := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by exact hk)]; simp [rk]; rfl
      rw [hL]; exact realizesSteps_append (ih (Nat.le_of_succ_le hk)) (hpiece rk)
  have hfull := hjoin m le_rfl
  rw [show (((f.onEdge e).steps.take m).map (fun d ↦ (g.mapDirWalk d).steps)).flatten =
      ((g.comp f).onEdge e).steps from by
    rw [List.take_of_length_le (show (f.onEdge e).steps.length ≤ m from le_rfl), ← hsteps_eq]; rfl]
    at hfull
  obtain ⟨t, ht0, htl, htmono, hseg⟩ := hfull
  exact ⟨t, (hF₂.isNonCollapsing.comp hF₁.isNonCollapsing) e, ht0.trans ht₁0, htl.trans ht₁l,
    htmono, hseg⟩
/-- Topological realizations are closed under iteration: if `F` realizes `f`, then `F^[n]`
realizes `f.pow n` for every `n : ℕ`. -/
theorem IsGraphMapRealization.iterate [Fact G₁.IsPreconnected] {f : GraphMap G₁ G₁}
    {F : G₁.Point → G₁.Point} (hF : IsGraphMapRealization f F) (n : ℕ) :
    IsGraphMapRealization (f.pow n) (F^[n]) := by
  induction n with
  | zero => exact isGraphMapRealization_id
  | succ n ih => rw [GraphMap.pow_succ, Function.iterate_succ']; exact hF.comp ih
end Realization
end GraphMaps

/-! ### 4. Transition Matrices, Total Variation, Ergodicity, Mixing, and Expanders -/

section TransitionAndDynamics
variable {V E : Type*} {G : MetricGraph V E Empty}

namespace GraphMap
/-- Natural-number transition matrix `M i j = (f.onEdge j).edgeCount i` of a graph endomorphism. -/
def transitionMatrix [DecidableEq E] (f : GraphMap G G) : Matrix E E ℕ :=
  Matrix.of fun i j ↦ (f.onEdge j).edgeCount i
/-- Integer transition matrix of a graph endomorphism. -/
def transitionMatrixInt [DecidableEq E] (f : GraphMap G G) : Matrix E E ℤ :=
  f.transitionMatrix.map Nat.cast
/-- Real transition matrix of a graph endomorphism. -/
def transitionMatrixReal [DecidableEq E] (f : GraphMap G G) : Matrix E E ℝ :=
  f.transitionMatrix.map Nat.cast
lemma transitionMatrix_def [DecidableEq E] (f : GraphMap G G) :
    f.transitionMatrix = Matrix.of fun i j ↦ (f.onEdge j).edgeCount i := rfl
@[simp, grind =] lemma transitionMatrix_apply [DecidableEq E] (f : GraphMap G G) (i j : E) :
    f.transitionMatrix i j = (f.onEdge j).edgeCount i := rfl
@[simp, grind =] lemma transitionMatrixInt_apply [DecidableEq E] (f : GraphMap G G) (i j : E) :
    f.transitionMatrixInt i j = ((f.onEdge j).edgeCount i : ℤ) := rfl
@[simp, grind =] lemma transitionMatrixReal_apply [DecidableEq E] (f : GraphMap G G) (i j : E) :
    f.transitionMatrixReal i j = ((f.onEdge j).edgeCount i : ℝ) := rfl
lemma transitionMatrixReal_nonneg [DecidableEq E] (f : GraphMap G G) (i j : E) :
    0 ≤ f.transitionMatrixReal i j := Nat.cast_nonneg _
lemma edgeCount_mapWalk [Fintype E] [DecidableEq E] (f : GraphMap G G) {u v : V}
    (p : G.Walk u v) (i : E) :
    (f.mapWalk p).edgeCount i = ∑ k : E, (f.onEdge k).edgeCount i * p.edgeCount k := by
  induction p with
  | nil _ => simp
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    simp only [mapWalk_consFwd, mapWalk_consBwd, Walk.edgeCount_append, Walk.edgeCount_cast,
      Walk.edgeCount_reverse, ih, Walk.edgeCount_consFwd, Walk.edgeCount_consBwd, mul_add,
      Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single e]; · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ e) h
@[simp, grind =] theorem transitionMatrix_id [DecidableEq E] (G : MetricGraph V E Empty) :
    (GraphMap.id G).transitionMatrix = (1 : Matrix E E ℕ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
@[simp, grind =] theorem transitionMatrix_comp [Fintype E] [DecidableEq E]
    (g f : GraphMap G G) :
    (g.comp f).transitionMatrix = g.transitionMatrix * f.transitionMatrix := by
  ext i j; simp [Matrix.mul_apply, edgeCount_mapWalk]
@[simp, grind =] theorem transitionMatrix_pow [Fintype E] [DecidableEq E]
    (f : GraphMap G G) (n : ℕ) : (f.pow n).transitionMatrix = f.transitionMatrix ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, transitionMatrix_comp, ih, _root_.pow_succ']
private lemma transitionMatrix_map_pow {R : Type*} [Semiring R] [Fintype E] [DecidableEq E]
    (f : GraphMap G G) (n : ℕ) :
    (f.pow n).transitionMatrix.map (Nat.cast : ℕ → R) =
      (f.transitionMatrix.map (Nat.cast : ℕ → R)) ^ n := by
  have hm : ∀ A B : Matrix E E ℕ, (A * B).map (Nat.cast : ℕ → R) =
      A.map Nat.cast * B.map Nat.cast := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply, Matrix.map_apply]
  induction n with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ n ih => rw [pow_succ, _root_.pow_succ', ← ih, transitionMatrix_comp, hm]
@[simp, grind =] theorem transitionMatrixInt_pow [Fintype E] [DecidableEq E]
    (f : GraphMap G G) (n : ℕ) : (f.pow n).transitionMatrixInt = f.transitionMatrixInt ^ n :=
  transitionMatrix_map_pow f n
@[simp, grind =] theorem transitionMatrixReal_pow [Fintype E] [DecidableEq E]
    (f : GraphMap G G) (n : ℕ) : (f.pow n).transitionMatrixReal = f.transitionMatrixReal ^ n :=
  transitionMatrix_map_pow f n
/-- Total variation `∑ e, (f.onEdge e).length` of a graph endomorphism `f`. -/
def totalVariation [Fintype E] (f : GraphMap G G) : ℝ := ∑ e : E, (f.onEdge e).length
lemma totalVariation_def [Fintype E] (f : GraphMap G G) :
    f.totalVariation = ∑ e : E, (f.onEdge e).length := rfl
/-- Total variation equals the weighted sum of all entries of `f.transitionMatrixReal`. -/
theorem totalVariation_eq_sum_transitionMatrix [Fintype E] [DecidableEq E] (f : GraphMap G G) :
    f.totalVariation = ∑ j : E, ∑ i : E, f.transitionMatrixReal i j * G.edgeLen i :=
  Finset.sum_congr rfl fun j _ ↦ (f.onEdge j).length_eq_sum_edgeCount_mul_edgeLen
/-- Total variation of `f.pow n` expressed via `(f.transitionMatrixReal ^ n)`. -/
theorem totalVariation_pow_eq_sum [Fintype E] [DecidableEq E] (f : GraphMap G G) (n : ℕ) :
    (f.pow n).totalVariation =
      ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ n) i j * G.edgeLen i := by
  rw [(f.pow n).totalVariation_eq_sum_transitionMatrix, transitionMatrixReal_pow]
/-- Any non-collapsing graph endomorphism on a nonempty finite-edge graph has strictly positive
total variation. -/
theorem totalVariation_pos_of_isNonCollapsing [Fintype E] [Nonempty E] {f : GraphMap G G}
    (hf : f.IsNonCollapsing) : 0 < f.totalVariation :=
  Finset.sum_pos (fun e _ ↦ (f.onEdge e).length_pos_of_stepLength_pos (hf e)) Finset.univ_nonempty
/-- Combinatorial ergodicity: some finite window `1..K` of powers of `f.transitionMatrix` has
strictly positive sum at every entry `(i, j)`. -/
def IsErgodic [Fintype E] [DecidableEq E] (f : GraphMap G G) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ i j : E, 0 < ∑ k ∈ Finset.Icc 1 K, (f.transitionMatrix ^ k) i j
/-- Combinatorial mixing: some positive power of `f.transitionMatrix` is entrywise positive. -/
def IsMixing [Fintype E] [DecidableEq E] (f : GraphMap G G) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ i j : E, 0 < (f.transitionMatrix ^ K) i j
/-- Every mixing graph endomorphism is ergodic. -/
theorem IsMixing.isErgodic [Fintype E] [DecidableEq E] {f : GraphMap G G} (h : f.IsMixing) :
    f.IsErgodic := by
  obtain ⟨K, hK, hpos⟩ := h
  refine ⟨K, hK, fun i j ↦ lt_of_lt_of_le (hpos i j) ?_⟩
  exact Finset.single_le_sum (f := fun m ↦ (f.transitionMatrix ^ m) i j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hK, le_rfl⟩)
/-- Combinatorial mixing is equivalent to primitivity of the real transition matrix. -/
theorem isMixing_iff_isPrimitive [Fintype E] [DecidableEq E] (f : GraphMap G G) :
    f.IsMixing ↔ f.transitionMatrixReal.IsPrimitive := by
  have hpow : ∀ k i j, (f.transitionMatrixReal ^ k) i j = ((f.transitionMatrix ^ k) i j : ℝ) :=
    fun k i j ↦ by rw [← transitionMatrixReal_pow, ← transitionMatrix_pow]; rfl
  refine ⟨fun ⟨K, hK, hpos⟩ ↦ ⟨f.transitionMatrixReal_nonneg, K, hK, fun i j ↦ ?_⟩,
    fun ⟨_, K, hK, hpos⟩ ↦ ⟨K, hK, fun i j ↦ ?_⟩⟩
  · rw [hpow]; exact_mod_cast hpos i j
  · have h := hpos i j; rw [hpow] at h; exact_mod_cast h
/-- On a nonempty finite-edge graph, combinatorial ergodicity is equivalent to irreducibility of
the real transition matrix. -/
theorem isErgodic_iff_isIrreducible [Fintype E] [DecidableEq E] [Nonempty E] (f : GraphMap G G) :
    f.IsErgodic ↔ f.transitionMatrixReal.IsIrreducible := by
  have hpow : ∀ k i j, (f.transitionMatrixReal ^ k) i j = ((f.transitionMatrix ^ k) i j : ℝ) :=
    fun k i j ↦ by rw [← transitionMatrixReal_pow, ← transitionMatrix_pow]; rfl
  rw [Matrix.isIrreducible_iff_exists_pow_pos f.transitionMatrixReal_nonneg]
  constructor
  · rintro ⟨K, _, hsum⟩ i j
    obtain ⟨k, hk, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum i j).ne'
    refine ⟨k, (Finset.mem_Icc.mp hk).1, ?_⟩
    rw [hpow]; exact_mod_cast Nat.pos_of_ne_zero hpos
  · intro hex
    choose k hk_pos hk_real using hex
    let K : ℕ := (Finset.univ : Finset (E × E)).sup (fun p ↦ k p.1 p.2)
    have hK_ge : ∀ i j, k i j ≤ K := fun i j ↦
      Finset.le_sup (f := fun p : E × E ↦ k p.1 p.2) (Finset.mem_univ (i, j))
    obtain ⟨e₀⟩ := ‹Nonempty E›
    refine ⟨K, lt_of_lt_of_le (hk_pos e₀ e₀) (hK_ge e₀ e₀), fun i j ↦ ?_⟩
    have hnat : 0 < (f.transitionMatrix ^ k i j) i j := by
      have h := hk_real i j; rw [hpow] at h; exact_mod_cast h
    exact lt_of_lt_of_le hnat (Finset.single_le_sum
      (f := fun m ↦ (f.transitionMatrix ^ m) i j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hk_pos i j), hK_ge i j⟩))
/-- A graph endomorphism `f` is a uniform `lam`-expander if
`(f.onEdge e).length = lam * G.edgeLen e` for every bounded edge `e`. -/
def IsUniformExpander (f : GraphMap G G) (lam : ℝ) : Prop :=
  ∀ e : E, (f.onEdge e).length = lam * G.edgeLen e
private lemma Walk.length_eq_zero_of_stepLength_eq_zero {u v : V} (w : G.Walk u v)
    (h0 : w.stepLength = 0) : w.length = 0 := by
  cases w with
  | nil _ => rfl
  | consFwd _ _ _ _ | consBwd _ _ _ _ => simp at h0
/-- Every uniform `lam`-expander with `0 < lam` is non-collapsing. -/
theorem IsUniformExpander.isNonCollapsing {f : GraphMap G G} {lam : ℝ}
    (hf : f.IsUniformExpander lam) (hlam : 0 < lam) : f.IsNonCollapsing := fun e ↦ by
  by_contra h
  have hlen := Walk.length_eq_zero_of_stepLength_eq_zero (f.onEdge e) (Nat.eq_zero_of_not_pos h)
  linarith [hf e, mul_pos hlam (G.edgeLen_pos e)]
lemma IsUniformExpander.length_mapWalk {f : GraphMap G G} {lam : ℝ}
    (hf : f.IsUniformExpander lam) {u v : V} (p : G.Walk u v) :
    (f.mapWalk p).length = lam * p.length := by
  induction p with
  | nil _ => simp
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih => simp [hf e, ih, mul_add]
/-- Iterates of a uniform `lam`-expander are uniform `lam ^ n`-expanders. -/
theorem IsUniformExpander.pow {f : GraphMap G G} {lam : ℝ}
    (hf : f.IsUniformExpander lam) (n : ℕ) : (f.pow n).IsUniformExpander (lam ^ n) := by
  induction n with
  | zero => intro e; simp
  | succ n ih =>
    intro e; change (f.mapWalk ((f.pow n).onEdge e)).length = lam ^ (n + 1) * G.edgeLen e
    rw [hf.length_mapWalk, ih e, _root_.pow_succ', mul_assoc]
/-- The total variation of the `n`-th iterate of a uniform `lam`-expander scales as `lam ^ n`. -/
theorem IsUniformExpander.totalVariation_pow [Fintype E] {f : GraphMap G G} {lam : ℝ}
    (hf : f.IsUniformExpander lam) (n : ℕ) :
    (f.pow n).totalVariation = lam ^ n * ∑ e : E, G.edgeLen e := by
  rw [totalVariation_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ hf.pow n e
/-- Edge lengths form a left Perron eigenvector (`Mᵀ *ᵥ edgeLen = lam • edgeLen`) of any uniform
`lam`-expander. -/
theorem IsUniformExpander.mulVec_transpose_edgeLen [Fintype E] [DecidableEq E] {f : GraphMap G G}
    {lam : ℝ} (hf : f.IsUniformExpander lam) :
    Matrix.mulVec f.transitionMatrixReal.transpose G.edgeLen = lam • G.edgeLen := by
  ext e; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, transitionMatrixReal_apply,
    Pi.smul_apply, smul_eq_mul]; rw [← (f.onEdge e).length_eq_sum_edgeCount_mul_edgeLen, hf e]
end GraphMap
end TransitionAndDynamics

/-! ### 5. Traintrack Structures and Bipartite Graphs -/

section TraintrackAndBipartite
variable {V E V₁ E₁ V₂ E₂ : Type*}
  {G : MetricGraph V E Empty} {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}
/-- A traintrack structure (gate/turn structure) on a rayless metric multigraph `G`: a symmetric,
irreflexive relation `isLegal` on pairs of directions sharing their initial vertex. -/
structure TraintrackStructure (G : MetricGraph V E Empty) where
  /-- Legal turn predicate between two oriented edges leaving the same vertex. -/
  isLegal : Dir E → Dir E → Prop
  /-- Legality of turns is symmetric. -/
  symm : ∀ {d₁ d₂}, isLegal d₁ d₂ → isLegal d₂ d₁
  /-- Legal turns only relate directions with the same initial vertex. -/
  same_src : ∀ {d₁ d₂}, isLegal d₁ d₂ → G.dirSrc d₁ = G.dirSrc d₂
  /-- No direction forms a legal turn with itself (no backtracking turns). -/
  not_refl : ∀ d, ¬ isLegal d d
/-- A walk `w` is `τ`-legal if every consecutive turn `(d₁.rev, d₂)` is legal in `τ`. -/
def Walk.IsLegal (τ : TraintrackStructure G) {u v : V} (w : G.Walk u v) : Prop :=
  w.steps.IsChain (fun d₁ d₂ ↦ τ.isLegal d₁.rev d₂)
/-- Every `τ`-legal walk is reduced (backtracking-free). -/
theorem Walk.IsLegal.isReduced {τ : TraintrackStructure G} {u v : V} {w : G.Walk u v}
    (hw : w.IsLegal τ) : w.IsReduced :=
  List.IsChain.imp (R := fun d₁ d₂ ↦ τ.isLegal d₁.rev d₂)
    (fun _ d₂ h heq ↦ τ.not_refl d₂ (heq ▸ h)) hw
lemma Walk.IsLegal.nil (τ : TraintrackStructure G) (u : V) : (Walk.nil (G := G) u).IsLegal τ :=
  List.IsChain.nil
lemma Walk.IsLegal.singleDir (τ : TraintrackStructure G) (d : Dir E) :
    (Walk.singleDir (G := G) d).IsLegal τ := by
  rw [Walk.IsLegal, Walk.steps_singleDir]; exact .singleton _
lemma Walk.IsLegal.reverse {τ : TraintrackStructure G} {u v : V} {w : G.Walk u v}
    (hw : w.IsLegal τ) : w.reverse.IsLegal τ := by
  rw [Walk.IsLegal, Walk.steps_reverse, List.isChain_map, List.isChain_reverse]
  exact List.IsChain.imp (fun _ _ h ↦ by simpa using τ.symm h) hw
lemma Walk.IsLegal.append {τ : TraintrackStructure G} {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsLegal τ) (hq : q.IsLegal τ)
    (hturn : ∀ d₁ ∈ p.lastDir?, ∀ d₂ ∈ q.firstDir?, τ.isLegal d₁.rev d₂) :
    (p.append q).IsLegal τ := by
  rw [Walk.IsLegal, Walk.steps_append]; exact List.IsChain.append hp hq hturn
/-- A graph map `f` is taut if it is non-collapsing and every edge image walk is reduced. -/
def GraphMap.IsTaut (f : GraphMap G₁ G₂) : Prop :=
  f.IsNonCollapsing ∧ ∀ e : E₁, (f.onEdge e).IsReduced
/-- `f` is a traintrack map with respect to `τ` if `f` is non-collapsing, its derivative `f.mapDir`
preserves `τ`-legal turns, and every edge image walk `f.onEdge e` is `τ`-legal. -/
def GraphMap.IsTraintrackWith (τ : TraintrackStructure G) (f : GraphMap G G) : Prop :=
  ∃ hf : f.IsNonCollapsing,
    (∀ d₁ d₂, τ.isLegal d₁ d₂ → τ.isLegal (f.mapDir hf d₁) (f.mapDir hf d₂)) ∧
    (∀ e : E, (f.onEdge e).IsLegal τ)
/-- `f` is a traintrack map if there exists a traintrack structure `τ` making `f` a `τ`-traintrack
map. -/
def GraphMap.IsTraintrack (f : GraphMap G G) : Prop := ∃ τ, f.IsTraintrackWith τ
/-- Every traintrack map is taut. -/
theorem GraphMap.IsTraintrackWith.isTaut {τ : TraintrackStructure G} {f : GraphMap G G}
    (h : f.IsTraintrackWith τ) : f.IsTaut := by
  obtain ⟨hf, _, hleg⟩ := h; exact ⟨hf, fun e ↦ (hleg e).isReduced⟩
private lemma GraphMap.isLegal_append_mapWalk {τ : TraintrackStructure G} {f : GraphMap G G}
    (hf : f.IsNonCollapsing)
    (hdir : ∀ d₁ d₂, τ.isLegal d₁ d₂ → τ.isLegal (f.mapDir hf d₁) (f.mapDir hf d₂))
    {u v w : V} (d : Dir E) (hd : (f.mapDirWalk d).IsLegal τ) (q : G.Walk v w)
    (hsrc : G.dirSrc d = u) (htgt : G.dirTgt d = v)
    (hq : (f.mapWalk q).IsLegal τ) (hturn : ∀ y ∈ q.firstDir?, τ.isLegal d.rev y) :
    ((f.mapDirWalk d).cast (congrArg f.onVertex hsrc) (congrArg f.onVertex htgt) |>.append
      (f.mapWalk q)).IsLegal τ := by
  subst hsrc; subst htgt
  refine hd.append hq fun d₁ hd₁ d₂ hd₂ ↦ ?_
  have hqne : q.steps ≠ [] := by
    intro h0; have : (f.mapWalk q).steps = [] := by
      cases q with | nil _ => rfl | consFwd _ _ _ _ | consBwd _ _ _ _ => simp at h0
    rw [Walk.firstDir?, this] at hd₂; simp at hd₂
  have hqpos : 0 < q.stepLength := List.length_pos_of_ne_nil hqne
  have hpos1 : 0 < (f.mapDirWalk d).stepLength := by rw [f.stepLength_mapDirWalk]; exact hf d.edge
  have hpos2 : 0 < (f.mapWalk q).stepLength := hf.mapWalk_stepLength_pos hqpos
  have hd₁eq : d₁ = (f.mapDirWalk d).lastDir hpos1 :=
    Option.some.inj (hd₁.symm.trans ((f.mapDirWalk d).lastDir?_eq_some hpos1))
  have hd₂eq : d₂ = (f.mapWalk q).firstDir hpos2 :=
    Option.some.inj (hd₂.symm.trans ((f.mapWalk q).firstDir?_eq_some hpos2))
  subst hd₁eq; subst hd₂eq
  rw [f.firstDir_mapWalk hf q hqpos]
  have hrev : ((f.mapDirWalk d).lastDir hpos1).rev = f.mapDir hf d.rev := by
    rcases d with ⟨e, _ | _⟩
    · have hrev' : 0 < (f.onEdge e).reverse.stepLength := by simpa using hf e
      change ((f.onEdge e).reverse.lastDir hrev').rev = (f.onEdge e).firstDir (hf e)
      rw [(f.onEdge e).lastDir_reverse hrev', Dir.rev_rev]
    · exact (f.mapDir_bwd hf e).symm
  rw [hrev]
  exact hdir d.rev (q.firstDir hqpos) (hturn _ (q.firstDir?_eq_some hqpos))
/-- A `τ`-traintrack map sends every `τ`-legal walk to a `τ`-legal walk. -/
theorem GraphMap.IsTraintrackWith.mapWalk_isLegal {τ : TraintrackStructure G} {f : GraphMap G G}
    (h : f.IsTraintrackWith τ) {u v : V} {w : G.Walk u v} (hw : w.IsLegal τ) :
    (f.mapWalk w).IsLegal τ := by
  obtain ⟨hf, hdir, hedge⟩ := h
  induction w with
  | nil _ => exact .nil τ _
  | consFwd e hs ht q ih =>
    rw [Walk.IsLegal, Walk.steps_consFwd, List.isChain_cons] at hw
    exact GraphMap.isLegal_append_mapWalk hf hdir (.fwd e) (hedge e) q hs ht (ih hw.2) hw.1
  | consBwd e ht hs q ih =>
    rw [Walk.IsLegal, Walk.steps_consBwd, List.isChain_cons] at hw
    exact GraphMap.isLegal_append_mapWalk hf hdir (.bwd e) (hedge e).reverse q ht hs (ih hw.2) hw.1
/-- Every iterate `f.pow n` of a `τ`-traintrack map is a `τ`-traintrack map. -/
theorem GraphMap.IsTraintrackWith.pow {τ : TraintrackStructure G} {f : GraphMap G G}
    (h : f.IsTraintrackWith τ) (n : ℕ) : (f.pow n).IsTraintrackWith τ := by
  obtain ⟨hf, hdir, hedge⟩ := h
  induction n with
  | zero => exact ⟨GraphMap.isNonCollapsing_id G, fun _ _ hl ↦ by simpa using hl,
      fun e ↦ .singleDir τ (.fwd e)⟩
  | succ n ih =>
    obtain ⟨hfn, hdirn, hedgen⟩ := ih
    refine ⟨hf.comp hfn, fun d₁ d₂ hl ↦ ?_, fun e ↦ ?_⟩
    · change τ.isLegal ((f.comp (f.pow n)).mapDir (hf.comp hfn) d₁)
        ((f.comp (f.pow n)).mapDir (hf.comp hfn) d₂)
      rw [GraphMap.mapDir_comp hf hfn, GraphMap.mapDir_comp hf hfn]
      exact hdir _ _ (hdirn d₁ d₂ hl)
    · exact GraphMap.IsTraintrackWith.mapWalk_isLegal ⟨hf, hdir, hedge⟩ (hedgen e)
/-- Every iterate `f.pow n` of a `τ`-traintrack map is taut. -/
theorem GraphMap.IsTraintrackWith.pow_isTaut {τ : TraintrackStructure G} {f : GraphMap G G}
    (h : f.IsTraintrackWith τ) (n : ℕ) : (f.pow n).IsTaut := (h.pow n).isTaut
/-- A rayless metric multigraph `G` is bipartite with vertex coloring `color : V → Bool` if every
bounded edge is oriented from a `false`-colored vertex to a `true`-colored vertex. -/
def IsBipartiteWith (G : MetricGraph V E Empty) (color : V → Bool) : Prop :=
  ∀ e : E, color (G.src e) = false ∧ color (G.tgt e) = true
/-- A graph map `f : GraphMap G₁ G₂` preserves bipartitions `(c₁, c₂)` if `c₂ ∘ f.onVertex = c₁`. -/
def GraphMap.PreservesBipartition (c₁ : V₁ → Bool) (c₂ : V₂ → Bool) (f : GraphMap G₁ G₂) : Prop :=
  ∀ v : V₁, c₂ (f.onVertex v) = c₁ v
private lemma decide_odd_succ (k : ℕ) : decide (Odd (k + 1)) = !decide (Odd k) := by
  by_cases h : Odd k
  · simp [h, show ¬ Odd (k + 1) by rwa [Nat.odd_add_one, not_not]]
  · simp [h, show Odd (k + 1) by rwa [Nat.odd_add_one]]
private lemma Walk.bip_color_parity {color : V → Bool} (hbip : G.IsBipartiteWith color)
    {u v : V} (w : G.Walk u v) :
    (color v = xor (color u) (decide (Odd w.stepLength))) ∧
    (∀ i : Fin w.stepLength, (w.steps.get i).isFwd = xor (!color u) (decide (Odd i.1))) := by
  have hstep : ∀ {a b c : V} (d : Dir E) (h1 : color a = !d.isFwd) (h2 : color b = d.isFwd)
      (q : G.Walk b c)
      (ih : color c = xor (color b) (decide (Odd q.stepLength)) ∧
        ∀ i : Fin q.stepLength, (q.steps.get i).isFwd = xor (!color b) (decide (Odd i.1))),
      color c = xor (color a) (decide (Odd (q.stepLength + 1))) ∧
      ∀ i : Fin (d :: q.steps).length,
        ((d :: q.steps).get i).isFwd = xor (!color a) (decide (Odd i.1)) := by
    intro a b c d h1 h2 q ih
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [ih.1, h1, h2, decide_odd_succ]
      cases d.isFwd <;> cases decide (Odd q.stepLength) <;> rfl
    · cases i using Fin.cases with
      | zero => rw [h1]; change d.isFwd = xor (!(!d.isFwd)) false; cases d.isFwd <;> rfl
      | succ j =>
        change (q.steps.get j).isFwd = xor (!color a) (decide (Odd (j.1 + 1)))
        rw [ih.2 j, h1, h2, decide_odd_succ]; cases d.isFwd <;> cases decide (Odd j.1) <;> rfl
  induction w with
  | nil u => exact ⟨by simp, fun i ↦ Fin.elim0 i⟩
  | consFwd e hs ht q ih => subst hs; subst ht; exact hstep (.fwd e) (hbip e).1 (hbip e).2 q ih
  | consBwd e ht hs q ih => subst ht; subst hs; exact hstep (.bwd e) (hbip e).2 (hbip e).1 q ih
/-- On a bipartite metric graph `(G, color)`, any walk from a `false`-colored vertex `u` to a
`true`-colored vertex `v` has odd step length, with even-indexed steps forward and odd-indexed
steps backward. -/
theorem Walk.odd_stepLength_of_isBipartiteWith {color : V → Bool} (hbip : G.IsBipartiteWith color)
    {u v : V} (hu : color u = false) (hv : color v = true) (w : G.Walk u v) :
    Odd w.stepLength ∧
    (∀ i : Fin w.stepLength, Even i.1 → (w.steps.get i).isFwd = true) ∧
    (∀ i : Fin w.stepLength, Odd i.1 → (w.steps.get i).isFwd = false) := by
  obtain ⟨hcol, hdir⟩ := w.bip_color_parity hbip
  rw [hu, hv] at hcol
  refine ⟨of_decide_eq_true (by simpa using hcol.symm), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hdir i, hu]; simp [Nat.not_odd_iff_even.mpr hi]
  · rw [hdir i, hu]; simp [hi]
/-- Any bipartition-preserving graph map between bipartite graphs maps every bounded edge to a
walk of odd step length. -/
theorem GraphMap.PreservesBipartition.odd_stepLength {c₁ : V₁ → Bool} {c₂ : V₂ → Bool}
    {f : GraphMap G₁ G₂} (hb₁ : G₁.IsBipartiteWith c₁) (hb₂ : G₂.IsBipartiteWith c₂)
    (hf : f.PreservesBipartition c₁ c₂) (e : E₁) : Odd (f.onEdge e).stepLength :=
  ((f.onEdge e).odd_stepLength_of_isBipartiteWith hb₂
    ((hf _).trans (hb₁ e).1) ((hf _).trans (hb₁ e).2)).1
/-- Any bipartition-preserving graph map between bipartite graphs is non-collapsing. -/
theorem GraphMap.PreservesBipartition.isNonCollapsing {c₁ : V₁ → Bool} {c₂ : V₂ → Bool}
    {f : GraphMap G₁ G₂} (hb₁ : G₁.IsBipartiteWith c₁) (hb₂ : G₂.IsBipartiteWith c₂)
    (hf : f.PreservesBipartition c₁ c₂) : f.IsNonCollapsing := fun e ↦ by
  obtain ⟨k, hk⟩ := hf.odd_stepLength hb₁ hb₂ e; omega
end TraintrackAndBipartite

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses
private def twoLoopGraph : MetricGraph PUnit.{1} Bool Empty :=
  ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim
private def fibExpandMap : GraphMap twoLoopGraph twoLoopGraph :=
  ⟨id, fun _ ↦ .consFwd false rfl rfl (.consFwd true rfl rfl (.nil ()))⟩
private def fibTraintrack : TraintrackStructure twoLoopGraph :=
  ⟨fun d₁ d₂ ↦ d₁.isFwd ≠ d₂.isFwd, fun h ↦ h.symm, fun _ ↦ rfl, fun _ h ↦ h rfl⟩
private def backtrackLoopMap : GraphMap twoLoopGraph twoLoopGraph :=
  ⟨id, fun _ ↦ .consFwd false rfl rfl (.consBwd false rfl rfl (.nil ()))⟩
/-- Nontrivial positive witness on a 2-edge rose graph: an endomorphism that is simultaneously a
traintrack map, a uniform `2`-expander, and mixing (hence ergodic). -/
theorem exists_traintrack_uniformExpander_mixing_nontrivial :
    ∃ (G : MetricGraph PUnit.{1} Bool Empty) (_ : Nontrivial G.Point) (f : GraphMap G G),
      f.IsTraintrack ∧ f.IsUniformExpander 2 ∧ f.IsMixing ∧ f.IsErgodic := by
  have hnt : Nontrivial twoLoopGraph.Point :=
    ⟨⟨.vertex (), twoLoopGraph.edgeMidpoint false, fun h ↦ by cases h⟩⟩
  have hf_nc : fibExpandMap.IsNonCollapsing := fun _ ↦ by simp [fibExpandMap]
  have htt : fibExpandMap.IsTraintrackWith fibTraintrack := by
    refine ⟨hf_nc, fun d₁ d₂ hl ↦ ?_, fun _ ↦ by simp [Walk.IsLegal, fibExpandMap, fibTraintrack]⟩
    rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
    cases e₁ <;> cases b₁ <;> cases e₂ <;> cases b₂ <;> simp_all [fibTraintrack,
      GraphMap.mapDir, GraphMap.mapDirWalk, fibExpandMap, Walk.firstDir]
  have hexp : fibExpandMap.IsUniformExpander 2 := fun _ ↦ by
    simp [fibExpandMap, twoLoopGraph]; norm_num
  have hmix : fibExpandMap.IsMixing := ⟨1, Nat.zero_lt_one, fun i j ↦ by
    rw [pow_one]; cases i <;> cases j <;> simp [fibExpandMap]⟩
  exact ⟨twoLoopGraph, hnt, fibExpandMap, ⟨fibTraintrack, htt⟩, hexp, hmix, hmix.isErgodic⟩
/-- Nontrivial negative witness on a 2-edge rose graph: a non-collapsing backtracking graph map
that is not taut (and hence not a traintrack map). -/
theorem exists_not_isTaut_nontrivial :
    ∃ (G : MetricGraph PUnit.{1} Bool Empty) (_ : Nontrivial G.Point) (f : GraphMap G G),
      f.IsNonCollapsing ∧ ¬ f.IsTaut ∧ ¬ f.IsTraintrack := by
  have hnt : Nontrivial twoLoopGraph.Point :=
    ⟨⟨.vertex (), twoLoopGraph.edgeMidpoint false, fun h ↦ by cases h⟩⟩
  have hnot : ¬ backtrackLoopMap.IsTaut := fun h ↦ by
    have hr := h.2 false; simp [Walk.isReduced_iff, backtrackLoopMap] at hr
  exact ⟨twoLoopGraph, hnt, backtrackLoopMap, fun _ ↦ by simp [backtrackLoopMap], hnot,
    fun ⟨_, ht⟩ ↦ hnot ht.isTaut⟩
end Witnesses
end MetricGraph
