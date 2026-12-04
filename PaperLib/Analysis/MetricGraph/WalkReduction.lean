module

public import PaperLib.Analysis.MetricGraph.FundamentalGroup
public import PaperLib.Analysis.MetricGraph.GraphMap

import PaperLib.Analysis.MetricGraph.Geodesic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Walk Backtracking Reduction, GraphMap Homotopies, and Proportional Edge Subdivision

Combinatorial walk backtracking reduction, path-cancellation and `GraphMap` homotopies, Stallings
graph morphisms (`GraphMorphism`), and proportional edge subdivisions (`GraphMap.subdivGraph`) on
rayless metric multigraphs `MetricGraph V E Empty` under standard Lean axioms:
1. **Canonical walk backtracking reduction**: `Walk.consDir`, `Walk.vertexAt`, `Walk.consReduced`,
   `Walk.reduce`, `Walk.reduce_isReduced`, `Walk.IsReduced.reduce_eq`, `Walk.reduce_append_left`,
   `Walk.reduce_append_right`, `Walk.reduce_reverse`, `Walk.reduce_append_self_reverse`, and
   `Walk.reduce_reverse_append_self`.
2. **Topological walk-cancellation & `GraphMap` homotopies**: `Walk.toPath`,
   `Walk.toPath_append_homotopic`, `Walk.toPath_homotopic_reduce`,
   `GraphMap.toContinuousMap_comp_homotopic`, and `GraphMap.homotopic_of_walk_conj`.
3. **Stallings graph morphisms**: `GraphMorphism`, `GraphMorphism.mapDir`,
   `GraphMorphism.edge_ne_of_mapDir_eq`, `GraphMorphism.toGraphMap`, `GraphMorphism.id`,
   `GraphMorphism.comp`, and `GraphMorphism.toContinuousMap_comp`.
4. **Proportional subdivision of non-collapsing `GraphMap`s**: `GraphMap.SubdivVertex`,
   `GraphMap.SubdivEdge`, `GraphMap.subdivGraph`, `GraphMap.bettiNumber_subdivGraph`,
   `GraphMap.subdivLiftMap`, `GraphMap.subdivLiftWalk`, `GraphMap.subdivMorphism`,
   `GraphMap.subdivHomeomorph`, and `GraphMap.subdivMorphism_comp_subdivHomeomorph_homotopic`.

## Main declarations
- `Walk.consDir`, `Walk.vertexAt`, `Walk.consReduced`, `Walk.reduce`, `Walk.toPath`,
  `Walk.toPath_homotopic_reduce`
- `GraphMap.toContinuousMap_comp_homotopic`, `GraphMap.homotopic_of_walk_conj`
- `GraphMorphism`, `GraphMorphism.mapDir`, `GraphMorphism.toGraphMap`, `GraphMorphism.id`,
  `GraphMorphism.comp`, `GraphMorphism.toContinuousMap_comp`
- `GraphMap.subdivGraph`, `GraphMap.bettiNumber_subdivGraph`, `GraphMap.subdivLiftMap`,
  `GraphMap.subdivLiftWalk`, `GraphMap.subdivMorphism`, `GraphMap.subdivHomeomorph`,
  `GraphMap.subdivMorphism_comp_subdivHomeomorph_homotopic`

`\label{sec:metric-graph-walk-reduction}`; Stallings, *Invent. Math.* 71 (1983, 551–565).
-/

@[expose] public section

open scoped ContinuousMap unitInterval

namespace MetricGraph

/-! ### 1. Canonical Walk Backtracking Reduction -/

section WalkReduction
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Prepend an oriented bounded edge `d : Dir BEdge` to a combinatorial walk `p : G.Walk v w`. -/
def Walk.consDir {u v w : V} (d : Dir BEdge) (hsrc : G.dirSrc d = u) (htgt : G.dirTgt d = v)
    (p : G.Walk v w) : G.Walk u w :=
  match d, hsrc, htgt with
  | ⟨e, true⟩, hs, ht => .consFwd e hs ht p
  | ⟨e, false⟩, ht, hs => .consBwd e ht hs p

@[simp, grind =] lemma Walk.consDir_fwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) : Walk.consDir (.fwd e) hs ht p = .consFwd e hs ht p := rfl
@[simp, grind =] lemma Walk.consDir_bwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) : Walk.consDir (.bwd e) ht hs p = .consBwd e ht hs p := rfl
@[simp, grind =] lemma Walk.steps_consDir {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) : (Walk.consDir d hs ht p).steps = d :: p.steps := by
  rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma Walk.stepLength_consDir {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) :
    (Walk.consDir d hs ht p).stepLength = p.stepLength + 1 := by rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma Walk.length_consDir {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) :
    (Walk.consDir d hs ht p).length = G.edgeLen d.edge + p.length := by
  rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma Walk.consDir_append {u v w z : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) (q : G.Walk w z) :
    (Walk.consDir d hs ht p).append q = .consDir d hs ht (p.append q) := by
  rcases d with ⟨_, _ | _⟩ <;> rfl

/-- Induction principle on `G.Walk u v` decomposing each step uniformly via `Walk.consDir`. -/
lemma Walk.recOnConsDir {motive : ∀ {u v : V}, G.Walk u v → Prop}
    (hnil : ∀ u, motive (.nil u))
    (hcons : ∀ {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u) (ht : G.dirTgt d = v)
      (p : G.Walk v w), motive p → motive (.consDir d hs ht p))
    {u v : V} (p : G.Walk u v) : motive p := by
  induction p with
  | nil u => exact hnil u
  | consFwd e hs ht q ih => exact hcons (.fwd e) hs ht q ih
  | consBwd e ht hs q ih => exact hcons (.bwd e) ht hs q ih

/-- Walks from the same vertex with equal step lists have equal targets and are `HEq`. -/
theorem Walk.eq_and_heq_of_steps_eq {u v₁ v₂ : V} {p₁ : G.Walk u v₁} {p₂ : G.Walk u v₂}
    (h : p₁.steps = p₂.steps) : v₁ = v₂ ∧ HEq p₁ p₂ := by
  induction p₁ using Walk.recOnConsDir generalizing v₂ with
  | hnil _ =>
    cases p₂ using Walk.recOnConsDir with
    | hnil _ => exact ⟨rfl, .rfl⟩ | hcons _ _ _ _ _ => simp at h
  | hcons d₁ hs₁ ht₁ q₁ ih =>
    cases p₂ using Walk.recOnConsDir with
    | hnil _ => simp at h
    | hcons d₂ hs₂ ht₂ q₂ _ =>
      simp only [Walk.steps_consDir, List.cons.injEq] at h; rcases h with ⟨rfl, hsteps⟩
      cases ht₁.symm.trans ht₂; rcases ih hsteps with ⟨rfl, hq⟩; cases hq; exact ⟨rfl, .rfl⟩

theorem Walk.eq_of_steps_eq {u v : V} {p₁ p₂ : G.Walk u v} (h : p₁.steps = p₂.steps) :
    p₁ = p₂ := eq_of_heq (Walk.eq_and_heq_of_steps_eq h).2

/-- `i`-th visited vertex along a combinatorial walk `p : G.Walk u v`. -/
def Walk.vertexAt : ∀ {u v : V} (p : G.Walk u v), Fin (p.stepLength + 1) → V
  | _, _, .nil u => fun _ ↦ u
  | u, _, .consFwd _ _ _ p | u, _, .consBwd _ _ _ p => Fin.cases u p.vertexAt

@[simp, grind =] lemma Walk.vertexAt_zero {u v : V} (p : G.Walk u v) : p.vertexAt 0 = u := by
  cases p <;> rfl
@[simp, grind =] lemma Walk.vertexAt_last {u v : V} (p : G.Walk u v) :
    p.vertexAt (Fin.last p.stepLength) = v := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => exact ih
@[simp, grind =] lemma Walk.dirSrc_steps_get {u v : V} (p : G.Walk u v) (r : Fin p.stepLength) :
    G.dirSrc (p.steps.get r) = p.vertexAt r.castSucc := by
  induction p with
  | nil _ => exact Fin.elim0 r
  | consFwd _ hs _ _ ih => exact Fin.cases hs (fun i ↦ ih i) r
  | consBwd _ ht _ _ ih => exact Fin.cases ht (fun i ↦ ih i) r
@[simp, grind =] lemma Walk.dirTgt_steps_get {u v : V} (p : G.Walk u v) (r : Fin p.stepLength) :
    G.dirTgt (p.steps.get r) = p.vertexAt r.succ := by
  induction p with
  | nil _ => exact Fin.elim0 r
  | consFwd _ _ ht q ih => exact Fin.cases (ht.trans q.vertexAt_zero.symm) (fun i ↦ ih i) r
  | consBwd _ _ hs q ih => exact Fin.cases (hs.trans q.vertexAt_zero.symm) (fun i ↦ ih i) r

/-- Prepend `d` to a step list, cancelling `d` against the head if equal to `d.rev`. -/
noncomputable def Dir.consReducedSteps {E : Type*} (d : Dir E) : List (Dir E) → List (Dir E)
  | [] => [d]
  | d' :: l => @ite _ (d.rev = d') (Classical.propDecidable _) l (d :: d' :: l)

/-- Canonical backtracking reduction of a list of oriented bounded edges `List (Dir E)`. -/
noncomputable def Dir.reduceSteps {E : Type*} : List (Dir E) → List (Dir E)
  | [] => []
  | d :: l => Dir.consReducedSteps d (Dir.reduceSteps l)

@[simp, grind =] lemma Dir.consReducedSteps_nil {E : Type*} (d : Dir E) :
    Dir.consReducedSteps d [] = [d] := rfl
lemma Dir.consReducedSteps_cons {E : Type*} (d d' : Dir E) (l : List (Dir E)) :
    Dir.consReducedSteps d (d' :: l) =
      @ite _ (d.rev = d') (Classical.propDecidable _) l (d :: d' :: l) := rfl
lemma Dir.reduceSteps_cons {E : Type*} (d : Dir E) (l : List (Dir E)) :
    Dir.reduceSteps (d :: l) = Dir.consReducedSteps d (Dir.reduceSteps l) := rfl

lemma Dir.isChain_reduceSteps {E : Type*} (l : List (Dir E)) :
    (Dir.reduceSteps l).IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂) := by
  classical induction l with
  | nil => exact .nil
  | cons d rest ih =>
    dsimp [Dir.reduceSteps]; cases h : Dir.reduceSteps rest with
    | nil => exact .singleton d
    | cons d' tl =>
      rw [h] at ih; dsimp [Dir.consReducedSteps]
      split_ifs with hc; exacts [ih.tail, .cons_cons hc ih]

lemma Dir.reduceSteps_eq_of_isChain {E : Type*} {l : List (Dir E)}
    (hl : l.IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂)) : Dir.reduceSteps l = l := by
  classical induction l with
  | nil => rfl
  | cons d rest ih =>
    dsimp [Dir.reduceSteps]; rw [ih hl.tail]; cases rest with
    | nil => rfl | cons _ _ => dsimp [Dir.consReducedSteps]; simp [(List.isChain_cons_cons.mp hl).1]

lemma Dir.consReducedSteps_cancel {E : Type*} (d : Dir E) {l : List (Dir E)}
    (hl : l.IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂)) :
    Dir.consReducedSteps d (Dir.consReducedSteps d.rev l) = l := by
  classical cases l with
  | nil => simp [Dir.consReducedSteps]
  | cons d' rest =>
    dsimp only [Dir.consReducedSteps]; rw [Dir.rev_rev]; by_cases h : d = d'
    · subst h; simp only [↓reduceIte]; cases rest with
      | nil => rfl
      | cons _ _ => dsimp [Dir.consReducedSteps]; simp [(List.isChain_cons_cons.mp hl).1]
    · simp only [h, ↓reduceIte]

@[simp, grind =] lemma Dir.reduceSteps_reduceSteps_append {E : Type*} (l₁ l₂ : List (Dir E)) :
    Dir.reduceSteps (Dir.reduceSteps l₁ ++ l₂) = Dir.reduceSteps (l₁ ++ l₂) := by
  classical induction l₁ with
  | nil => rfl
  | cons d rest ih =>
    refine (?_ : Dir.reduceSteps (Dir.consReducedSteps d (Dir.reduceSteps rest) ++ l₂) =
        Dir.consReducedSteps d (Dir.reduceSteps (Dir.reduceSteps rest ++ l₂))).trans
      (congrArg (Dir.consReducedSteps d) ih)
    cases Dir.reduceSteps rest with
    | nil => rfl
    | cons d' r =>
      dsimp [Dir.consReducedSteps]; split_ifs with h
      · subst h; exact (Dir.consReducedSteps_cancel d (Dir.isChain_reduceSteps _)).symm
      · rfl

@[simp, grind =] lemma Dir.reduceSteps_append_reduceSteps {E : Type*} (l₁ l₂ : List (Dir E)) :
    Dir.reduceSteps (l₁ ++ Dir.reduceSteps l₂) = Dir.reduceSteps (l₁ ++ l₂) := by
  classical
  have hcons : ∀ (a : List (Dir E)) (d : Dir E) (b : List (Dir E)),
      Dir.reduceSteps (a ++ Dir.consReducedSteps d b) = Dir.reduceSteps (a ++ d :: b) :=
    fun a d b ↦ by
    induction a with
    | nil =>
      cases b with
      | nil => rfl
      | cons d' rest =>
        dsimp [Dir.consReducedSteps]; split_ifs with h
        · subst h; exact (Dir.consReducedSteps_cancel d (Dir.isChain_reduceSteps _)).symm
        · rfl
    | cons d₀ _ ih => exact congrArg (Dir.consReducedSteps d₀) ih
  induction l₂ generalizing l₁ with
  | nil => rfl | cons d _ ih => rw [Dir.reduceSteps, hcons]; simpa using ih (l₁ ++ [d])

@[grind =] lemma Dir.reduceSteps_append_reverse_map_rev {E : Type*} (l : List (Dir E)) :
    Dir.reduceSteps (l ++ l.reverse.map Dir.rev) = [] := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    rw [show (d :: rest) ++ (d :: rest).reverse.map Dir.rev =
        [d] ++ ((rest ++ rest.reverse.map Dir.rev) ++ [d.rev]) by simp,
      ← Dir.reduceSteps_append_reduceSteps [d],
      ← Dir.reduceSteps_reduceSteps_append (rest ++ rest.reverse.map Dir.rev) [d.rev], ih]
    change Dir.consReducedSteps d [d.rev] = []; simp [Dir.consReducedSteps]

@[grind =] lemma Dir.reduceSteps_reverse_map_rev_append {E : Type*} (l : List (Dir E)) :
    Dir.reduceSteps (l.reverse.map Dir.rev ++ l) = [] := by
  have h := Dir.reduceSteps_append_reverse_map_rev (l.reverse.map Dir.rev)
  rwa [← List.map_reverse, List.reverse_reverse, List.map_map,
    show (Dir.rev ∘ Dir.rev : Dir E → Dir E) = _root_.id from funext Dir.rev_rev, List.map_id] at h

@[grind =] lemma Dir.reduceSteps_reverse_map_rev {E : Type*} (l : List (Dir E)) :
    Dir.reduceSteps (l.reverse.map Dir.rev) = (Dir.reduceSteps l).reverse.map Dir.rev := by
  let r₁ := Dir.reduceSteps (l.reverse.map Dir.rev)
  let r₂ := (Dir.reduceSteps l).reverse.map Dir.rev
  have hr₂ : r₂.IsChain (fun d₁ d₂ ↦ d₁.rev ≠ d₂) := by
    dsimp [r₂]; rw [List.isChain_map, List.isChain_reverse]
    exact (List.IsChain.iff fun _ _ ↦ by simp [ne_comm]).mp (Dir.isChain_reduceSteps l)
  calc r₁ = Dir.reduceSteps ([] ++ r₁) :=
          (Dir.reduceSteps_eq_of_isChain (Dir.isChain_reduceSteps _)).symm
    _ = Dir.reduceSteps (Dir.reduceSteps (r₂ ++ Dir.reduceSteps l) ++ r₁) := by
          rw [Dir.reduceSteps_reverse_map_rev_append (Dir.reduceSteps l)]
    _ = Dir.reduceSteps (r₂ ++ (Dir.reduceSteps l ++ r₁)) := by
          rw [Dir.reduceSteps_reduceSteps_append, List.append_assoc]
    _ = Dir.reduceSteps (r₂ ++ Dir.reduceSteps (l ++ l.reverse.map Dir.rev)) := by
          rw [← Dir.reduceSteps_append_reduceSteps, Dir.reduceSteps_reduceSteps_append]
          exact congrArg (fun x ↦ Dir.reduceSteps (r₂ ++ x))
            (Dir.reduceSteps_append_reduceSteps l (l.reverse.map Dir.rev))
    _ = r₂ := by rw [Dir.reduceSteps_append_reverse_map_rev, List.append_nil,
          Dir.reduceSteps_eq_of_isChain hr₂]

/-- Prepend an oriented step `d` to `p`, cancelling `d` against `p`'s head if equal to `d.rev`. -/
noncomputable def Walk.consReduced {u v w : V} (d : Dir BEdge) (hsrc : G.dirSrc d = u)
    (htgt : G.dirTgt d = v) (p : G.Walk v w) : G.Walk u w :=
  match p with
  | .nil v => .consDir d hsrc htgt (.nil v)
  | .consFwd e hs ht q => by
    classical
    exact if h : d.rev = .fwd e then
      q.cast (by simpa [hsrc, ht] using (congrArg G.dirTgt h).symm) rfl
    else .consDir d hsrc htgt (.consFwd e hs ht q)
  | .consBwd e ht hs q => by
    classical
    exact if h : d.rev = .bwd e then
      q.cast (by simpa [hsrc, hs] using (congrArg G.dirTgt h).symm) rfl
    else .consDir d hsrc htgt (.consBwd e ht hs q)

@[simp, grind =] lemma Walk.consReduced_nil {u v : V} (d : Dir BEdge) (hsrc : G.dirSrc d = u)
    (htgt : G.dirTgt d = v) :
    Walk.consReduced d hsrc htgt (.nil v) = .consDir d hsrc htgt (.nil v) := rfl

@[simp, grind =] lemma Walk.steps_consReduced {u v w : V} (d : Dir BEdge) (hsrc : G.dirSrc d = u)
    (htgt : G.dirTgt d = v) (p : G.Walk v w) :
    (Walk.consReduced d hsrc htgt p).steps = Dir.consReducedSteps d p.steps := by
  classical cases p with
  | nil _ => simp [Walk.consReduced, Dir.consReducedSteps]
  | consFwd _ _ _ _ | consBwd _ _ _ _ =>
    dsimp only [Walk.consReduced, Walk.steps_consFwd, Walk.steps_consBwd, Dir.consReducedSteps]
    split_ifs <;> simp

/-- Canonical reduced representative of `p : G.Walk u v` via backtracking cancellation. -/
noncomputable def Walk.reduce : ∀ {u v : V}, G.Walk u v → G.Walk u v
  | _, _, .nil u => .nil u
  | _, _, .consFwd e hs ht p => .consReduced (.fwd e) hs ht p.reduce
  | _, _, .consBwd e ht hs p => .consReduced (.bwd e) ht hs p.reduce

@[simp, grind =] lemma Walk.reduce_nil (u : V) : (Walk.nil (G := G) u).reduce = .nil u := rfl
@[simp, grind =] lemma Walk.reduce_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) :
    (Walk.consFwd e hs ht p).reduce = .consReduced (.fwd e) hs ht p.reduce := rfl
@[simp, grind =] lemma Walk.reduce_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) :
    (Walk.consBwd e ht hs p).reduce = .consReduced (.bwd e) ht hs p.reduce := rfl
@[simp, grind =] lemma Walk.reduce_consDir {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) :
    (Walk.consDir d hs ht p).reduce = .consReduced d hs ht p.reduce := by
  rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma Walk.reduce_cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : (p.cast hu hv).reduce = p.reduce.cast hu hv := by subst hu; subst hv; rfl

@[simp, grind =] lemma Walk.steps_reduce {u v : V} (p : G.Walk u v) :
    p.reduce.steps = Dir.reduceSteps p.steps := by
  induction p using Walk.recOnConsDir with
  | hnil _ => rfl
  | hcons d hs ht q ih =>
    rw [Walk.reduce_consDir, Walk.steps_consReduced, Walk.steps_consDir, ih]; rfl

@[simp, grind =] lemma Dir.reduceSteps_nil {E : Type*} :
    Dir.reduceSteps ([] : List (Dir E)) = [] := rfl
@[simp, grind =] lemma Dir.reduceSteps_singleton {E : Type*} (d : Dir E) :
    Dir.reduceSteps [d] = [d] := rfl
@[simp, grind =] lemma Dir.reduceSteps_cons_rev_cons {E : Type*} (d : Dir E) (l : List (Dir E)) :
    Dir.reduceSteps (d :: d.rev :: l) = Dir.reduceSteps l :=
  Dir.consReducedSteps_cancel d (Dir.isChain_reduceSteps l)
@[simp, grind =] lemma Dir.reduceSteps_idem {E : Type*} (l : List (Dir E)) :
    Dir.reduceSteps (Dir.reduceSteps l) = Dir.reduceSteps l :=
  Dir.reduceSteps_eq_of_isChain (Dir.isChain_reduceSteps l)

theorem Walk.reduce_isReduced {u v : V} (p : G.Walk u v) : p.reduce.IsReduced := by
  rw [Walk.isReduced_iff, p.steps_reduce]; exact Dir.isChain_reduceSteps p.steps
theorem Walk.IsReduced.reduce_eq {u v : V} {p : G.Walk u v} (hp : p.IsReduced) :
    p.reduce = p := Walk.eq_of_steps_eq (p.steps_reduce.trans (Dir.reduceSteps_eq_of_isChain hp))
@[simp, grind =] theorem Walk.reduce_idem {u v : V} (p : G.Walk u v) :
    p.reduce.reduce = p.reduce := p.reduce_isReduced.reduce_eq
@[simp, grind =] theorem Walk.reduce_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.reduce.append q).reduce = (p.append q).reduce :=
  Walk.eq_of_steps_eq <| by rw [Walk.steps_reduce, Walk.steps_append, Walk.steps_reduce,
    Dir.reduceSteps_reduceSteps_append, ← Walk.steps_append, ← Walk.steps_reduce]
@[simp, grind =] theorem Walk.reduce_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q.reduce).reduce = (p.append q).reduce :=
  Walk.eq_of_steps_eq <| by rw [Walk.steps_reduce, Walk.steps_append, Walk.steps_reduce,
    Dir.reduceSteps_append_reduceSteps, ← Walk.steps_append, ← Walk.steps_reduce]
@[simp, grind =] theorem Walk.reduce_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.reduce = p.reduce.reverse :=
  Walk.eq_of_steps_eq <| by rw [Walk.steps_reduce, Walk.steps_reverse,
    Dir.reduceSteps_reverse_map_rev, ← Walk.steps_reduce, ← Walk.steps_reverse]
@[simp, grind =] theorem Walk.reduce_append_self_reverse {u v : V} (p : G.Walk u v) :
    (p.append p.reverse).reduce = .nil u :=
  Walk.eq_of_steps_eq <| by rw [Walk.steps_reduce, Walk.steps_append, Walk.steps_reverse,
    Dir.reduceSteps_append_reverse_map_rev, Walk.steps_nil]
@[simp, grind =] theorem Walk.reduce_reverse_append_self {u v : V} (p : G.Walk u v) :
    (p.reverse.append p).reduce = .nil v :=
  Walk.eq_of_steps_eq <| by rw [Walk.steps_reduce, Walk.steps_append, Walk.steps_reverse,
    Dir.reduceSteps_reverse_map_rev_append, Walk.steps_nil]

private lemma mem_reduceSteps {E : Type*} {d : Dir E} {l : List (Dir E)}
    (h : d ∈ Dir.reduceSteps l) : d ∈ l := by
  classical
  induction l with
  | nil => cases h
  | cons d₀ rest ih =>
    dsimp [Dir.reduceSteps] at h
    cases hrest : Dir.reduceSteps rest with
    | nil => rw [hrest] at h; simp only [Dir.consReducedSteps, List.mem_singleton] at h; simp [h]
    | cons d₁ tl =>
      rw [hrest] at h; dsimp [Dir.consReducedSteps] at h; split_ifs at h with hc
      · exact List.mem_cons_of_mem d₀ (ih (by rw [hrest]; exact List.mem_cons_of_mem d₁ h))
      · rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem d₀ (ih (by rwa [hrest]))

/-- Canonical backtracking reduction only deletes cancelling step pairs, never introducing new
directed steps. -/
theorem Walk.mem_steps_reduce {u v : V} {p : G.Walk u v} {d : Dir BEdge}
    (hd : d ∈ p.reduce.steps) : d ∈ p.steps := by
  rw [Walk.steps_reduce] at hd; exact mem_reduceSteps hd

@[simp, grind =] lemma Walk.toChain_consDir {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) :
    (Walk.consDir d hs ht p).toChain = p.toChain + singleChain d.edge := by
  rcases d with ⟨_, _ | _⟩ <;> rfl

@[simp, grind =] lemma Walk.toChain_cast {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : (p.cast hu hv).toChain = p.toChain := by subst hu; subst hv; rfl

/-- Canonical backtracking reduction preserves the modulo-`2` `1`-chain `p.toChain`. -/
@[simp, grind =] theorem Walk.toChain_reduce {u v : V} (p : G.Walk u v) :
    p.reduce.toChain = p.toChain := by
  classical
  induction p using Walk.recOnConsDir with
  | hnil _ => rfl
  | hcons d hs ht q ih =>
    rw [Walk.reduce_consDir, Walk.toChain_consDir, ← ih]
    cases q.reduce with
    | nil _ => rw [Walk.consReduced_nil, Walk.toChain_consDir]
    | consFwd e hs' ht' r =>
      dsimp only [Walk.consReduced]; split_ifs with hc
      · have he : d.edge = e := by simpa using congrArg Dir.edge hc
        subst he; rw [Walk.toChain_cast, Walk.toChain_consFwd, add_assoc]
        ext e'; simp [CharTwo.add_self_eq_zero]
      · rw [Walk.toChain_consDir]
    | consBwd e ht' hs' r =>
      dsimp only [Walk.consReduced]; split_ifs with hc
      · have he : d.edge = e := by simpa using congrArg Dir.edge hc
        subst he; rw [Walk.toChain_cast, Walk.toChain_consBwd, add_assoc]
        ext e'; simp [CharTwo.add_self_eq_zero]
      · rw [Walk.toChain_consDir]

/-- If no directed step of `p` traverses `e`, then `p.toChain e = 0`. -/
theorem Walk.toChain_eq_zero_of_forall_edge_ne {u v : V} {p : G.Walk u v} {e : BEdge}
    (h : ∀ d ∈ p.steps, d.edge ≠ e) : p.toChain e = 0 := by
  induction p using Walk.recOnConsDir with
  | hnil _ => rfl
  | hcons d hs ht q ih =>
    rw [Walk.steps_consDir] at h
    rw [Walk.toChain_consDir, Pi.add_apply,
      ih (fun d' hd' ↦ h d' (List.mem_cons_of_mem d hd')),
      singleChain_of_ne (h d List.mem_cons_self).symm, add_zero]

end WalkReduction

/-! ### 2. Topological Walk-Cancellation & `GraphMap` Homotopy -/

section TopologicalWalkAndGraphMapHomotopy

section WalkPathHomotopy
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

/-- Canonical constant-speed path `Path (.vertex u) (.vertex v)` in `G.Point` traced by `p`. -/
noncomputable def Walk.toPath {u v : V} (p : G.Walk u v) :
    Path (Point.vertex u : G.Point) (.vertex v) where
  toFun t := p.evalAt (t.1 * p.length)
  continuous_toFun := p.continuous_evalAt.comp (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

@[simp, grind =] lemma Walk.toPath_apply {u v : V} (p : G.Walk u v) (t : unitInterval) :
    p.toPath t = p.evalAt (t.1 * p.length) := rfl
@[simp, grind =] lemma Walk.toPath_nil (u : V) :
    (Walk.nil (G := G) u).toPath = Path.refl (Point.vertex u : G.Point) := by ext; simp
@[simp, grind =] theorem Walk.toPath_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.toPath = p.toPath.symm := by
  ext t; change p.reverse.evalAt (t.1 * p.reverse.length) = p.evalAt ((1 - t.1) * p.length)
  rw [Walk.evalAt_reverse, Walk.length_reverse]; congr 1; ring

private noncomputable def appendReparamAux (L₁ L₂ : ℝ) (t : unitInterval) : ℝ :=
  if (t : ℝ) ≤ 1 / 2 then 2 * (t : ℝ) * L₁ / (L₁ + L₂)
  else (L₁ + (2 * (t : ℝ) - 1) * L₂) / (L₁ + L₂)

theorem Walk.toPath_append_homotopic {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Path.Homotopic (p.append q).toPath (p.toPath.trans q.toPath) := by
  have hL₁ := p.length_nonneg; have hL₂ := q.length_nonneg
  rcases eq_or_lt_of_le (add_nonneg hL₁ hL₂) with hzero | hpos
  · cases p with
    | consFwd e _ _ r | consBwd e _ _ r =>
      simp only [Walk.length_consFwd, Walk.length_consBwd] at hzero
      linarith [G.edgeLen_pos e, r.length_nonneg]
    | nil u =>
      cases q with
      | consFwd e _ _ r | consBwd e _ _ r =>
        simp only [Walk.length_nil, zero_add, Walk.length_consFwd, Walk.length_consBwd] at hzero
        linarith [G.edgeLen_pos e, r.length_nonneg]
      | nil u =>
        simpa [Walk.nil_append] using
          (Path.Homotopic.refl_trans (Path.refl (Point.vertex u : G.Point))).symm
  · let φ : unitInterval → unitInterval := fun t ↦ ⟨appendReparamAux p.length q.length t, by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      dsimp [appendReparamAux]; split_ifs <;>
        exact ⟨div_nonneg (by nlinarith) hpos.le, (div_le_one hpos).mpr (by nlinarith)⟩⟩
    have hφc : Continuous φ := (continuous_if_le (by fun_prop) continuous_const (by fun_prop)
      (by fun_prop) fun _ ht ↦ by rw [ht]; ring).subtype_mk _
    have hφ0 : φ 0 = 0 := Subtype.ext <| by
      change appendReparamAux p.length q.length 0 = 0; dsimp [appendReparamAux]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h]; norm_num
    have hφ1 : φ 1 = 1 := Subtype.ext <| by
      change appendReparamAux p.length q.length 1 = 1; dsimp [appendReparamAux]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        show p.length + (2 * (1 : ℝ) - 1) * q.length = p.length + q.length by ring,
        div_self hpos.ne']
    have hrep : p.toPath.trans q.toPath = (p.append q).toPath.reparam φ hφc hφ0 hφ1 := by
      ext t; simp only [Path.coe_reparam, Function.comp_apply, Walk.toPath_apply,
        Walk.length_append, Path.trans_apply]; dsimp [φ, appendReparamAux]; split_ifs with hle
      · rw [div_mul_cancel₀ _ hpos.ne', Walk.evalAt_append_left p q (by nlinarith [t.2.1])]
      · rw [div_mul_cancel₀ _ hpos.ne',
          Walk.evalAt_append_right p q (by nlinarith [not_le.mp hle, hL₂])]; congr 1; ring
    rw [hrep]; exact ⟨Path.Homotopy.reparam (p.append q).toPath φ hφc hφ0 hφ1⟩

private lemma toPath_consDir_homotopic {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (p : G.Walk v w) :
    Path.Homotopic (Walk.consDir d hs ht p).toPath
      (((Walk.singleDir d).cast hs ht).toPath.trans p.toPath) := by
  rw [show Walk.consDir d hs ht p = ((Walk.singleDir d).cast hs ht).append p from
    Walk.eq_of_steps_eq (by simp)]
  exact Walk.toPath_append_homotopic _ _

private lemma toPath_cancel_pair {u v w : V} (d : Dir BEdge) (hs : G.dirSrc d = u)
    (ht : G.dirTgt d = v) (q : G.Walk u w) :
    Path.Homotopic (Walk.consDir d hs ht (.consDir d.rev (by rw [G.dirSrc_rev, ht])
      (by rw [G.dirTgt_rev, hs]) q)).toPath q.toPath := by
  subst hs; subst ht
  refine (toPath_consDir_homotopic d rfl rfl _).trans ((Path.Homotopic.hcomp (.refl _)
    (toPath_consDir_homotopic d.rev (G.dirSrc_rev d) (G.dirTgt_rev d) q)).trans ?_)
  refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
  rw [Walk.cast_rfl, show ((Walk.singleDir (G := G) d.rev).cast (G.dirSrc_rev d)
      (G.dirTgt_rev d)).toPath = (Walk.singleDir (G := G) d).toPath.symm by
    rw [← Walk.toPath_reverse, Walk.reverse_singleDir]]
  exact (Path.Homotopic.hcomp (Path.Homotopic.trans_symm _) (.refl _)).trans
    (Path.Homotopic.refl_trans q.toPath)

/-- Every walk `p : G.Walk u v` has `p.toPath` homotopic rel endpoints to `p.reduce.toPath`. -/
theorem Walk.toPath_homotopic_reduce {u v : V} (p : G.Walk u v) :
    Path.Homotopic p.toPath p.reduce.toPath := by
  classical
  have hcr : ∀ {x y z : V} (d : Dir BEdge) (hs : G.dirSrc d = x) (ht : G.dirTgt d = y)
      (r : G.Walk y z),
      Path.Homotopic (Walk.consDir d hs ht r).toPath (Walk.consReduced d hs ht r).toPath := by
    intro _ _ _ d hs ht r; cases r with
    | nil _ => exact .refl _
    | consFwd e hs' ht' q =>
      dsimp only [Walk.consReduced]; split_ifs with h
      · have hd : d = .bwd e := by simpa using congrArg Dir.rev h
        subst hd; subst hs'; subst ht'; subst hs; exact toPath_cancel_pair (.bwd e) rfl rfl q
      · exact .refl _
    | consBwd e ht' hs' q =>
      dsimp only [Walk.consReduced]; split_ifs with h
      · have hd : d = .fwd e := by simpa using congrArg Dir.rev h
        subst hd; subst ht'; subst hs'; subst hs; exact toPath_cancel_pair (.fwd e) rfl rfl q
      · exact .refl _
  induction p using Walk.recOnConsDir with
  | hnil _ => exact .refl _
  | hcons d hs ht q ih =>
    rw [Walk.reduce_consDir]
    exact (toPath_consDir_homotopic d hs ht q).trans
      (((Path.Homotopic.hcomp (.refl _) ih).trans
        (toPath_consDir_homotopic d hs ht q.reduce).symm).trans (hcr d hs ht q.reduce))

end WalkPathHomotopy

section GraphMapHomotopy

private lemma mul_div_le_self_of_le {L E s : ℝ} (hL : 0 ≤ L) (hE : 0 < E) (hs : s ≤ E) :
    L / E * s ≤ L := by
  have h := mul_le_mul_of_nonneg_left ((div_le_one hE).mpr hs) hL
  linarith [show L * (s / E) = L / E * s by ring]

private lemma continuous_prod_point_of_edgeMap {V E Z : Type*} [TopologicalSpace Z]
    {G : MetricGraph V E Empty} [Fact G.IsPreconnected] [Finite E] (F : unitInterval × G.Point → Z)
    (hv : ∀ v : V, Continuous fun τ : unitInterval ↦ F (τ, .vertex v))
    (he : ∀ e : E, Continuous fun p : unitInterval × Set.Icc (0 : ℝ) (G.edgeLen e) ↦
      F (p.1, G.edgeMap e p.2.1)) : Continuous F := by
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE
    let q (e : E) : unitInterval × Set.Icc (0 : ℝ) (G.edgeLen e) → unitInterval × G.Point :=
      fun p ↦ (p.1, G.edgeMap e p.2.1)
    have hq_cl : ∀ e : E, IsClosedMap (q e) := fun e ↦ (continuous_fst.prodMk
      ((G.continuous_edgeMap e).comp (continuous_subtype_val.comp continuous_snd))).isClosedMap
    have hcover : ∀ z : unitInterval × G.Point, ∃ e : E, z ∈ Set.range (q e) := by
      rintro ⟨τ, x⟩; cases x with
      | ray r _ => exact r.elim
      | edge e t => exact ⟨e, ⟨τ, ⟨t.1, t.2.1.le, t.2.2.le⟩⟩, Prod.ext rfl (G.edgeMap_coe_Ioo e t)⟩
      | vertex v =>
        obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) v (G.src e₀); cases p with
        | nil _ => exact ⟨e₀, ⟨τ, ⟨0, le_rfl, G.edgeLen_nonneg e₀⟩⟩,
            Prod.ext rfl (G.edgeMap_zero e₀)⟩
        | consFwd e hs _ _ => exact ⟨e, ⟨τ, ⟨0, le_rfl, G.edgeLen_nonneg e⟩⟩,
            Prod.ext rfl ((G.edgeMap_zero e).trans (congrArg Point.vertex hs))⟩
        | consBwd e ht _ _ => exact ⟨e, ⟨τ, ⟨G.edgeLen e, G.edgeLen_nonneg e, le_rfl⟩⟩,
            Prod.ext rfl ((G.edgeMap_edgeLen e).trans (congrArg Point.vertex ht))⟩
    rw [continuous_iff_isClosed]; intro S hS
    have hpre : F ⁻¹' S = ⋃ e : E, q e '' ((F ∘ q e) ⁻¹' S) := Set.ext fun z ↦ by
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Function.comp_apply]
      exact ⟨fun hz ↦ let ⟨e, w, hw⟩ := hcover z; ⟨e, w, hw.symm ▸ hz, hw⟩,
        by rintro ⟨e, w, hw, rfl⟩; exact hw⟩
    rw [hpre]; exact isClosed_iUnion_of_finite fun e ↦ hq_cl e _ (hS.preimage (he e))
  · rw [not_nonempty_iff] at hE; by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      have hconst : ∀ x : G.Point, x = .vertex v₀ := fun x ↦ by
        cases x with
        | edge e _ => exact False.elim (hE.false e) | ray r _ => exact r.elim
        | vertex v =>
          obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) v v₀; cases p with
          | nil _ => rfl | consFwd e _ _ _ | consBwd e _ _ _ => exact False.elim (hE.false e)
      rw [show F = fun z ↦ F (z.1, .vertex v₀) from funext fun ⟨_, x⟩ ↦ by rw [hconst x]]
      exact (hv v₀).comp continuous_fst
    · rw [not_nonempty_iff] at hV
      have : IsEmpty (unitInterval × G.Point) := ⟨fun ⟨_, x⟩ ↦ by
        cases x with
        | vertex v => exact hV.false v | edge e _ => exact hE.false e | ray r _ => exact r.elim⟩
      exact continuous_of_discreteTopology

private lemma continuous_point_of_edgeMap {V E Z : Type*} [TopologicalSpace Z]
    {G : MetricGraph V E Empty} [Fact G.IsPreconnected] [Finite E] (g : G.Point → Z)
    (he : ∀ e : E, Continuous fun s : Set.Icc (0 : ℝ) (G.edgeLen e) ↦ g (G.edgeMap e s.1)) :
    Continuous g :=
  (continuous_prod_point_of_edgeMap (fun p ↦ g p.2) (fun _ ↦ by dsimp; exact continuous_const)
    fun e ↦ (he e).comp continuous_snd).comp
    (continuous_const (y := (0 : unitInterval)).prodMk continuous_id)

private lemma homotopic_of_vertex_edge {V₁ E₁ Z : Type*} [TopologicalSpace Z]
    {G₁ : MetricGraph V₁ E₁ Empty} [Fact G₁.IsPreconnected] [Finite E₁] {f₀ f₁ : C(G₁.Point, Z)}
    (vH : unitInterval → V₁ → Z) (eH : E₁ → unitInterval → ℝ → Z)
    (hv_c : ∀ v, Continuous fun τ ↦ vH τ v)
    (he_c : ∀ e, Continuous fun p : unitInterval × Set.Icc (0 : ℝ) (G₁.edgeLen e) ↦
      eH e p.1 p.2.1)
    (hsrc : ∀ τ e, eH e τ 0 = vH τ (G₁.src e))
    (htgt : ∀ τ e, eH e τ (G₁.edgeLen e) = vH τ (G₁.tgt e))
    (hv0 : ∀ v, vH 0 v = f₀ (.vertex v)) (hv1 : ∀ v, vH 1 v = f₁ (.vertex v))
    (he0 : ∀ e (t : Set.Ioo (0 : ℝ) (G₁.edgeLen e)), eH e 0 t.1 = f₀ (.edge e t))
    (he1 : ∀ e (t : Set.Ioo (0 : ℝ) (G₁.edgeLen e)), eH e 1 t.1 = f₁ (.edge e t)) :
    ContinuousMap.Homotopic f₀ f₁ := by
  let F : unitInterval × G₁.Point → Z := fun ⟨τ, x⟩ ↦ match x with
    | .vertex v => vH τ v | .edge e t => eH e τ t.1 | .ray r _ => r.elim
  refine ⟨{
    toFun := F
    continuous_toFun := continuous_prod_point_of_edgeMap F hv_c fun e ↦
      (he_c e).congr fun ⟨τ, s, hs0, hsl⟩ ↦ by
        rcases eq_or_lt_of_le hs0 with rfl | h0
        · rw [G₁.edgeMap_zero]; exact hsrc τ e
        · rcases eq_or_lt_of_le hsl with rfl | hl
          · rw [G₁.edgeMap_edgeLen]; exact htgt τ e
          · rw [G₁.edgeMap_of_mem_Ioo e ⟨h0, hl⟩]
    map_zero_left x := by cases x with
      | vertex v => exact hv0 v | edge e t => exact he0 e t | ray r _ => exact r.elim
    map_one_left x := by cases x with
      | vertex v => exact hv1 v | edge e t => exact he1 e t | ray r _ => exact r.elim }⟩

section MapWalkParam
variable {V₂ E₂ V₃ E₃ : Type*} {G₂ : MetricGraph V₂ E₂ Empty} {G₃ : MetricGraph V₃ E₃ Empty}
  (g : GraphMap G₂ G₃)

private noncomputable def mapWalkParam : ∀ {u v : V₂}, G₂.Walk u v → ℝ → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .consFwd e _ _ p, s | _, _, .consBwd e _ _ p, s => by
    classical
    exact if s ≤ G₂.edgeLen e then (g.onEdge e).length / G₂.edgeLen e * max 0 s
      else (g.onEdge e).length + mapWalkParam p (s - G₂.edgeLen e)

private lemma mapWalkParam_nonneg {u v : V₂} (w : G₂.Walk u v) (s : ℝ) :
    0 ≤ mapWalkParam g w s := by
  classical induction w generalizing s with
  | nil _ => exact le_rfl
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    dsimp [mapWalkParam]; split_ifs
    · exact mul_nonneg (div_nonneg (g.onEdge e).length_nonneg (G₂.edgeLen_nonneg e))
        (le_max_left _ _)
    · exact add_nonneg (g.onEdge e).length_nonneg (ih _)

private lemma mapWalkParam_of_le_zero {u v : V₂} (w : G₂.Walk u v) {s : ℝ} (hs : s ≤ 0) :
    mapWalkParam g w s = 0 := by
  classical cases w with
  | nil _ => rfl
  | consFwd e _ _ _ | consBwd e _ _ _ =>
    dsimp [mapWalkParam]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.trans (G₂.edgeLen_nonneg e)) h,
      max_eq_left hs, mul_zero]

private lemma mapWalkParam_length {u v : V₂} (w : G₂.Walk u v) :
    mapWalkParam g w w.length = (g.mapWalk w).length := by
  classical induction w with
  | nil _ => rfl
  | consFwd e _ _ p ih | consBwd e _ _ p ih =>
    dsimp [mapWalkParam]; split_ifs with hle
    · have hp0 : p.length = 0 := le_antisymm (by linarith) p.length_nonneg
      have hlen0 : (g.mapWalk p).length = 0 := by
        cases p with
        | nil _ => rfl
        | consFwd e' _ _ r | consBwd e' _ _ r =>
          simp only [Walk.length_consFwd, Walk.length_consBwd] at hp0
          linarith [G₂.edgeLen_pos e', r.length_nonneg]
      rw [hp0, add_zero, max_eq_right (G₂.edgeLen_nonneg e),
        div_mul_cancel₀ _ (G₂.edgeLen_ne_zero e)]; simp [hlen0]
    · rw [add_sub_cancel_left, ih]; simp

private lemma continuous_mapWalkParam {u v : V₂} (w : G₂.Walk u v) :
    Continuous (mapWalkParam g w) := by
  classical induction w with
  | nil _ => exact continuous_const
  | consFwd e _ _ p ih | consBwd e _ _ p ih =>
    dsimp [mapWalkParam]
    refine continuous_if_le continuous_id continuous_const (by fun_prop)
      (continuous_const.add (ih.comp (continuous_id.sub continuous_const))).continuousOn
      fun s hs ↦ ?_
    rw [hs, sub_self, mapWalkParam_of_le_zero g p le_rfl, add_zero,
      max_eq_right (G₂.edgeLen_nonneg e), div_mul_cancel₀ _ (G₂.edgeLen_ne_zero e)]

private lemma toFun_evalAt_eq_mapWalk {u v : V₂} (w : G₂.Walk u v) {s : ℝ}
    (hs : s ∈ Set.Icc 0 w.length) :
    g.toFun (w.evalAt s) = (g.mapWalk w).evalAt (mapWalkParam g w s) := by
  classical induction w generalizing s with
  | nil _ => simp [mapWalkParam]
  | consFwd e hsrc htgt p ih =>
    rcases hs with ⟨hs0, hsl⟩; rw [Walk.length_consFwd] at hsl
    rw [Walk.evalAt_consFwd, g.mapWalk_consFwd]; dsimp [mapWalkParam]; split_ifs with hle
    · rw [max_eq_right hs0, g.toFun_edgeMap e ⟨hs0, hle⟩]
      have hb := mul_div_le_self_of_le (g.onEdge e).length_nonneg (G₂.edgeLen_pos e) hle
      rw [Walk.evalAt_append_left _ _ (by simpa using hb), Walk.evalAt_cast]
    · rw [ih ⟨by linarith, by linarith⟩, Walk.evalAt_append_right _ _ (by
        rw [Walk.length_cast]; linarith [mapWalkParam_nonneg g p (s - G₂.edgeLen e)]),
        Walk.length_cast, add_sub_cancel_left]
  | consBwd e htgt hsrc p ih =>
    rcases hs with ⟨hs0, hsl⟩; rw [Walk.length_consBwd] at hsl
    rw [Walk.evalAt_consBwd, g.mapWalk_consBwd]; dsimp [mapWalkParam]; split_ifs with hle
    · rw [max_eq_right hs0]; change g.toFun (G₂.dirEdgeMap (.bwd e) s) = _
      rw [g.toFun_dirEdgeMap (.bwd e) ⟨hs0, hle⟩]
      change (g.onEdge e).reverse.evalAt ((g.onEdge e).reverse.length / G₂.edgeLen e * s) = _
      have hb := mul_div_le_self_of_le (g.onEdge e).length_nonneg (G₂.edgeLen_pos e) hle
      rw [Walk.length_reverse, Walk.evalAt_append_left _ _ (by simpa using hb), Walk.evalAt_cast]
    · rw [ih ⟨by linarith, by linarith⟩, Walk.evalAt_append_right _ _ (by
        rw [Walk.length_cast, Walk.length_reverse]
        linarith [mapWalkParam_nonneg g p (s - G₂.edgeLen e)]),
        Walk.length_cast, Walk.length_reverse, add_sub_cancel_left]

end MapWalkParam

/-- Combinatorial composition of `GraphMap`s commutes up to homotopy with composition of their
canonical continuous topological realizations. -/
theorem GraphMap.toContinuousMap_comp_homotopic {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty} {G₃ : MetricGraph V₃ E₃ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Fact G₃.IsPreconnected]
    [Finite E₁] [Finite E₂] (g : GraphMap G₂ G₃) (f : GraphMap G₁ G₂) :
    ContinuousMap.Homotopic (g.comp f).toContinuousMap
      (g.toContinuousMap.comp f.toContinuousMap) := by
  let φ₁ (e : E₁) (s : ℝ) : ℝ := ((g.comp f).onEdge e).length / G₁.edgeLen e * s
  let φ₂ (e : E₁) (s : ℝ) : ℝ :=
    mapWalkParam g (f.onEdge e) ((f.onEdge e).length / G₁.edgeLen e * s)
  have hφ₂c : ∀ e : E₁, Continuous (φ₂ e) := fun e ↦
    (continuous_mapWalkParam g (f.onEdge e)).comp (by fun_prop)
  refine homotopic_of_vertex_edge (fun _ v ↦ .vertex ((g.comp f).onVertex v))
    (fun e τ s ↦ ((g.comp f).onEdge e).evalAt ((1 - τ.1) * φ₁ e s + τ.1 * φ₂ e s))
    (fun _ ↦ continuous_const)
    (fun e ↦ ((g.comp f).onEdge e).continuous_evalAt.comp (by dsimp [φ₁]; fun_prop))
    (fun τ e ↦ by
      dsimp only [φ₁, φ₂]
      rw [mul_zero, mul_zero, mul_zero, mapWalkParam_of_le_zero g _ le_rfl, mul_zero, add_zero,
        Walk.evalAt_zero])
    (fun τ e ↦ by
      dsimp only [φ₁, φ₂]
      rw [div_mul_cancel₀ _ (G₁.edgeLen_ne_zero e), div_mul_cancel₀ _ (G₁.edgeLen_ne_zero e),
        mapWalkParam_length]
      have hlen : ((g.comp f).onEdge e).length = (g.mapWalk (f.onEdge e)).length := rfl
      rw [hlen, show (1 - τ.1) * (g.mapWalk (f.onEdge e)).length +
          τ.1 * (g.mapWalk (f.onEdge e)).length = (g.mapWalk (f.onEdge e)).length by ring,
        ← hlen, Walk.evalAt_length])
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e t ↦ by dsimp [φ₁]; simp [GraphMap.toFun_edge])
    (fun e t ↦ by
      change _ = g.toFun (f.toFun (.edge e t)); dsimp [φ₂]
      rw [sub_self, zero_mul, one_mul, zero_add]
      exact (toFun_evalAt_eq_mapWalk g (f.onEdge e)
        ⟨mul_nonneg (div_nonneg (f.onEdge e).length_nonneg (G₁.edgeLen_nonneg e)) t.2.1.le,
          mul_div_le_self_of_le (f.onEdge e).length_nonneg (G₁.edgeLen_pos e) t.2.2.le⟩).symm)

private lemma homotopic_of_onEdge_reduce_eq {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Finite E₁]
    (vMap : V₁ → V₂) (w₁ w₂ : ∀ e : E₁, G₂.Walk (vMap (G₁.src e)) (vMap (G₁.tgt e)))
    (hred : ∀ e : E₁, (w₁ e).reduce = (w₂ e).reduce) :
    ContinuousMap.Homotopic (GraphMap.mk vMap w₁).toContinuousMap
      (GraphMap.mk vMap w₂).toContinuousMap := by
  have hpath : ∀ e : E₁, Path.Homotopic (w₁ e).toPath (w₂ e).toPath := fun e ↦
    (w₁ e).toPath_homotopic_reduce.trans ((hred e) ▸ (w₂ e).toPath_homotopic_reduce.symm)
  let H (e : E₁) : Path.Homotopy (w₁ e).toPath (w₂ e).toPath := (hpath e).some
  let cl (e : E₁) (s : ℝ) : unitInterval :=
    ⟨max 0 (min 1 (s / G₁.edgeLen e)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl : ∀ (e : E₁) {s : ℝ}, s ∈ Set.Icc 0 (G₁.edgeLen e) → (cl e s).1 = s / G₁.edgeLen e :=
    fun e _ hs ↦ by
      dsimp [cl]
      rw [min_eq_right ((div_le_one (G₁.edgeLen_pos e)).mpr hs.2),
        max_eq_right (div_nonneg hs.1 (G₁.edgeLen_nonneg e))]
  refine homotopic_of_vertex_edge (fun _ v ↦ .vertex (vMap v)) (fun e τ s ↦ H e (τ, cl e s))
    (fun _ ↦ continuous_const)
    (fun e ↦ (H e).continuous.comp (continuous_fst.prodMk
      ((continuous_const.max (continuous_const.min
        ((continuous_subtype_val.comp continuous_snd).div_const _))).subtype_mk _)))
    (fun τ e ↦ by
      rw [show cl e 0 = 0 from Subtype.ext ((hcl e ⟨le_rfl, G₁.edgeLen_nonneg e⟩).trans
        (zero_div _)), (H e).source τ])
    (fun τ e ↦ by
      rw [show cl e (G₁.edgeLen e) = 1 from Subtype.ext
        ((hcl e ⟨G₁.edgeLen_nonneg e, le_rfl⟩).trans (div_self (G₁.edgeLen_ne_zero e))),
        (H e).target τ])
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e t ↦ by
      rw [(H e).apply_zero]; change (w₁ e).evalAt ((cl e t.1).1 * (w₁ e).length) =
        (w₁ e).evalAt ((w₁ e).length / G₁.edgeLen e * t.1)
      rw [hcl e ⟨t.2.1.le, t.2.2.le⟩]; congr 1; ring)
    (fun e t ↦ by
      rw [(H e).apply_one]; change (w₂ e).evalAt ((cl e t.1).1 * (w₂ e).length) =
        (w₂ e).evalAt ((w₂ e).length / G₁.edgeLen e * t.1)
      rw [hcl e ⟨t.2.1.le, t.2.2.le⟩]; congr 1; ring)

/-- Connecting-walk conjugation homotopy between `f₁.toContinuousMap` and `f₂.toContinuousMap`. -/
theorem GraphMap.homotopic_of_walk_conj {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Finite E₁]
    (f₁ f₂ : GraphMap G₁ G₂) (γ : ∀ v : V₁, G₂.Walk (f₁.onVertex v) (f₂.onVertex v))
    (hconj : ∀ e : E₁,
      ((f₁.onEdge e).append (γ (G₁.tgt e))).reduce =
        ((γ (G₁.src e)).append (f₂.onEdge e)).reduce) :
    ContinuousMap.Homotopic f₁.toContinuousMap f₂.toContinuousMap := by
  let wMid (e : E₁) : G₂.Walk (f₂.onVertex (G₁.src e)) (f₂.onVertex (G₁.tgt e)) :=
    (γ (G₁.src e)).reverse.append ((f₁.onEdge e).append (γ (G₁.tgt e)))
  let ξ (e : E₁) (τ : unitInterval) (u : ℝ) : ℝ :=
    (1 - u) * ((1 - τ.1) * (γ (G₁.src e)).length) +
      u * ((γ (G₁.src e)).length + (f₁.onEdge e).length + τ.1 * (γ (G₁.tgt e)).length)
  have hslide : ContinuousMap.Homotopic f₁.toContinuousMap
      (GraphMap.mk f₂.onVertex wMid).toContinuousMap :=
    homotopic_of_vertex_edge (fun τ v ↦ (γ v).evalAt (τ.1 * (γ v).length))
      (fun e τ s ↦ (wMid e).evalAt (ξ e τ (s / G₁.edgeLen e)))
      (fun v ↦ (γ v).continuous_evalAt.comp (by fun_prop))
      (fun e ↦ (wMid e).continuous_evalAt.comp (by dsimp [ξ]; fun_prop))
      (fun τ e ↦ by
        dsimp [wMid, ξ]; rw [zero_div, Walk.evalAt_append_left _ _ (by
          rw [Walk.length_reverse]; nlinarith [τ.2.1, (γ (G₁.src e)).length_nonneg]),
          Walk.evalAt_reverse]; congr 1; ring)
      (fun τ e ↦ by
        dsimp [wMid, ξ]; rw [div_self (G₁.edgeLen_ne_zero e), Walk.evalAt_append_right _ _ (by
          rw [Walk.length_reverse]
          nlinarith [τ.2.1, (f₁.onEdge e).length_nonneg, (γ (G₁.tgt e)).length_nonneg]),
          Walk.length_reverse, Walk.evalAt_append_right _ _
            (by nlinarith [τ.2.1, (γ (G₁.tgt e)).length_nonneg])]; congr 1; ring)
      (fun _ ↦ by simp)
      (fun v ↦ by
        change (γ v).evalAt ((1 : ℝ) * (γ v).length) = .vertex (f₂.onVertex v)
        rw [one_mul, Walk.evalAt_length])
      (fun e t ↦ by
        have hξ : ξ e 0 (t.1 / G₁.edgeLen e) =
            (γ (G₁.src e)).length + (f₁.onEdge e).length / G₁.edgeLen e * t.1 := by
          change (1 - t.1 / G₁.edgeLen e) * ((1 - (0 : ℝ)) * (γ (G₁.src e)).length) +
            t.1 / G₁.edgeLen e *
              ((γ (G₁.src e)).length + (f₁.onEdge e).length + (0 : ℝ) * (γ (G₁.tgt e)).length) = _
          ring
        rw [hξ]; dsimp [wMid]
        have hnn : 0 ≤ (f₁.onEdge e).length / G₁.edgeLen e * t.1 :=
          mul_nonneg (div_nonneg (f₁.onEdge e).length_nonneg (G₁.edgeLen_nonneg e)) t.2.1.le
        have hle := mul_div_le_self_of_le (f₁.onEdge e).length_nonneg (G₁.edgeLen_pos e) t.2.2.le
        rw [Walk.evalAt_append_right _ _ (by rw [Walk.length_reverse]; linarith),
          Walk.length_reverse, add_sub_cancel_left, Walk.evalAt_append_left _ _ hle]; rfl)
      (fun e t ↦ by
        change (wMid e).evalAt (ξ e 1 (t.1 / G₁.edgeLen e)) =
          (wMid e).evalAt ((wMid e).length / G₁.edgeLen e * t.1)
        congr 1; dsimp [wMid, ξ]; simp only [Walk.length_append, Walk.length_reverse]; ring)
  refine hslide.trans (homotopic_of_onEdge_reduce_eq f₂.onVertex wMid f₂.onEdge fun e ↦ ?_)
  dsimp [wMid]
  rw [← Walk.reduce_append_right (γ (G₁.src e)).reverse, hconj e, Walk.reduce_append_right,
    ← Walk.append_assoc, ← Walk.reduce_append_left ((γ (G₁.src e)).reverse.append (γ (G₁.src e))),
    Walk.reduce_reverse_append_self, Walk.nil_append]

end GraphMapHomotopy
end TopologicalWalkAndGraphMapHomotopy

/-! ### 3. Stallings Graph Morphisms -/

section StallingsGraphMorphisms

private lemma evalAt_consDir_nil {V E : Type*} (G : MetricGraph V E Empty) :
    ∀ {u v : V} (d : Dir E) (hs : G.dirSrc d = u) (ht : G.dirTgt d = v) {s : ℝ},
      s ≤ G.edgeLen d.edge → (Walk.consDir d hs ht (.nil v)).evalAt s = G.dirEdgeMap d s
  | _, _, ⟨e, false⟩, hs, ht, s, hle => by
    classical
    exact (Walk.evalAt_consBwd e hs ht (.nil _) s).trans (ite_eq_left_iff.mpr (absurd hle))
  | _, _, ⟨e, true⟩, hs, ht, s, hle => by
    classical
    exact (Walk.evalAt_consFwd e hs ht (.nil _) s).trans (ite_eq_left_iff.mpr (absurd hle))

/-- Combinatorial Stallings graph morphism between rayless metric multigraphs. -/
@[ext]
structure GraphMorphism {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MetricGraph V₁ E₁ Empty) (G₂ : MetricGraph V₂ E₂ Empty) where
  /-- Vertex map `V₁ → V₂`. -/
  onVertex : V₁ → V₂
  /-- Oriented edge image `E₁ → Dir E₂`. -/
  onEdgeDir : E₁ → Dir E₂
  /-- Source preservation for `onEdgeDir`. -/
  dirSrc_onEdgeDir : ∀ e : E₁, G₂.dirSrc (onEdgeDir e) = onVertex (G₁.src e)
  /-- Target preservation for `onEdgeDir`. -/
  dirTgt_onEdgeDir : ∀ e : E₁, G₂.dirTgt (onEdgeDir e) = onVertex (G₁.tgt e)

namespace GraphMorphism
variable {V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}
  {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}
  {G₃ : MetricGraph V₃ E₃ Empty} {G₄ : MetricGraph V₄ E₄ Empty}

/-- Action of `φ : GraphMorphism G₁ G₂` on oriented bounded edges `Dir E₁ → Dir E₂`. -/
def mapDir (φ : GraphMorphism G₁ G₂) (d : Dir E₁) : Dir E₂ :=
  if d.isFwd then φ.onEdgeDir d.edge else (φ.onEdgeDir d.edge).rev
lemma mapDir_def (φ : GraphMorphism G₁ G₂) (d : Dir E₁) :
    φ.mapDir d = if d.isFwd then φ.onEdgeDir d.edge else (φ.onEdgeDir d.edge).rev := rfl
@[simp, grind =] lemma mapDir_fwd (φ : GraphMorphism G₁ G₂) (e : E₁) :
    φ.mapDir (.fwd e) = φ.onEdgeDir e := rfl
@[simp, grind =] lemma mapDir_bwd (φ : GraphMorphism G₁ G₂) (e : E₁) :
    φ.mapDir (.bwd e) = (φ.onEdgeDir e).rev := rfl
@[simp, grind =] lemma mapDir_rev (φ : GraphMorphism G₁ G₂) (d : Dir E₁) :
    φ.mapDir d.rev = (φ.mapDir d).rev := by rcases d with ⟨_, _ | _⟩ <;> simp [mapDir]
@[simp, grind =] lemma edge_mapDir (φ : GraphMorphism G₁ G₂) (d : Dir E₁) :
    (φ.mapDir d).edge = (φ.onEdgeDir d.edge).edge := by rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] theorem dirSrc_mapDir (φ : GraphMorphism G₁ G₂) (d : Dir E₁) :
    G₂.dirSrc (φ.mapDir d) = φ.onVertex (G₁.dirSrc d) := by
  rcases d with ⟨e, _ | _⟩
  exacts [(G₂.dirSrc_rev _).trans (φ.dirTgt_onEdgeDir e), φ.dirSrc_onEdgeDir e]
@[simp, grind =] theorem dirTgt_mapDir (φ : GraphMorphism G₁ G₂) (d : Dir E₁) :
    G₂.dirTgt (φ.mapDir d) = φ.onVertex (G₁.dirTgt d) := by
  rcases d with ⟨e, _ | _⟩
  exacts [(G₂.dirTgt_rev _).trans (φ.dirSrc_onEdgeDir e), φ.dirTgt_onEdgeDir e]
theorem edge_ne_of_mapDir_eq {φ : GraphMorphism G₁ G₂} {d₁ d₂ : Dir E₁} (hne : d₁ ≠ d₂)
    (hmap : φ.mapDir d₁ = φ.mapDir d₂) : d₁.edge ≠ d₂.edge := by
  intro he; rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; dsimp at he; subst he
  cases b₁ <;> cases b₂
  exacts [hne rfl, Dir.rev_ne_self _ hmap, Dir.self_ne_rev _ hmap, hne rfl]
/-- Underlying combinatorial `GraphMap G₁ G₂` sending each edge `e` to `φ.onEdgeDir e`. -/
def toGraphMap (φ : GraphMorphism G₁ G₂) : GraphMap G₁ G₂ where
  onVertex := φ.onVertex
  onEdge e := .consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e) (.nil _)
@[simp, grind =] lemma toGraphMap_onVertex (φ : GraphMorphism G₁ G₂) :
    φ.toGraphMap.onVertex = φ.onVertex := rfl
@[simp, grind =] lemma toGraphMap_onEdge (φ : GraphMorphism G₁ G₂) (e : E₁) :
    φ.toGraphMap.onEdge e =
      .consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e) (.nil _) := rfl
theorem isNonCollapsing_toGraphMap (φ : GraphMorphism G₁ G₂) : φ.toGraphMap.IsNonCollapsing :=
  fun e ↦ by simp [toGraphMap_onEdge]
@[simp, grind =] lemma steps_mapWalk_toGraphMap (φ : GraphMorphism G₁ G₂) {u v : V₁}
    (p : G₁.Walk u v) : (φ.toGraphMap.mapWalk p).steps = p.steps.map φ.mapDir := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih =>
    rw [GraphMap.mapWalk_consFwd, Walk.steps_append, Walk.steps_cast, ih]; dsimp [toGraphMap]; simp
  | consBwd _ _ _ _ ih =>
    rw [GraphMap.mapWalk_consBwd, Walk.steps_append, Walk.steps_cast, Walk.steps_reverse, ih]
    dsimp [toGraphMap]; simp [mapDir_bwd]
theorem isPreconnected_of_surjective {φ : GraphMorphism G₁ G₂}
    (hsurj : Function.Surjective φ.onVertex) (hG₁ : G₁.IsPreconnected) : G₂.IsPreconnected := by
  intro u₂ v₂; obtain ⟨u₁, rfl⟩ := hsurj u₂; obtain ⟨v₁, rfl⟩ := hsurj v₂
  obtain ⟨p⟩ := hG₁ u₁ v₁; exact ⟨φ.toGraphMap.mapWalk p⟩
theorem isConnected_of_surjective {φ : GraphMorphism G₁ G₂}
    (hsurj : Function.Surjective φ.onVertex) (hG₁ : G₁.IsConnected) : G₂.IsConnected :=
  ⟨hG₁.nonempty.map φ.onVertex, φ.isPreconnected_of_surjective hsurj hG₁.isPreconnected⟩
/-- Identity Stallings graph morphism on `G`. -/
def id (G : MetricGraph V₁ E₁ Empty) : GraphMorphism G G :=
  ⟨_root_.id, Dir.fwd, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma id_onVertex (G : MetricGraph V₁ E₁ Empty) (v : V₁) :
    (GraphMorphism.id G).onVertex v = v := rfl
@[simp, grind =] lemma id_onEdgeDir (G : MetricGraph V₁ E₁ Empty) (e : E₁) :
    (GraphMorphism.id G).onEdgeDir e = .fwd e := rfl
@[simp, grind =] lemma id_mapDir (G : MetricGraph V₁ E₁ Empty) (d : Dir E₁) :
    (GraphMorphism.id G).mapDir d = d := by rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma id_toGraphMap (G : MetricGraph V₁ E₁ Empty) :
    (GraphMorphism.id G).toGraphMap = GraphMap.id G := rfl
@[simp, grind =] lemma toContinuousMap_id [Fact G₁.IsPreconnected] [Finite E₁] :
    (GraphMap.id G₁).toContinuousMap = ContinuousMap.id G₁.Point := by
  ext x; cases x with
  | vertex _ => rfl | ray r _ => exact r.elim
  | edge e t =>
    change (Walk.consFwd e rfl rfl (.nil (G₁.tgt e))).evalAt
      ((G₁.edgeLen e + 0) / G₁.edgeLen e * t.1) = .edge e t
    rw [add_zero, div_self (G₁.edgeLen_ne_zero e), one_mul]
    exact (evalAt_consDir_nil G₁ (.fwd e) rfl rfl t.2.2.le).trans (G₁.edgeMap_coe_Ioo e t)
/-- Composition of two Stallings graph morphisms. -/
def comp (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂) : GraphMorphism G₁ G₃ where
  onVertex := ψ.onVertex ∘ φ.onVertex
  onEdgeDir e := ψ.mapDir (φ.onEdgeDir e)
  dirSrc_onEdgeDir e := by rw [ψ.dirSrc_mapDir, φ.dirSrc_onEdgeDir]; rfl
  dirTgt_onEdgeDir e := by rw [ψ.dirTgt_mapDir, φ.dirTgt_onEdgeDir]; rfl
@[simp, grind =] lemma comp_onVertex (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂)
    (v : V₁) : (ψ.comp φ).onVertex v = ψ.onVertex (φ.onVertex v) := rfl
@[simp, grind =] lemma comp_onEdgeDir (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂)
    (e : E₁) : (ψ.comp φ).onEdgeDir e = ψ.mapDir (φ.onEdgeDir e) := rfl
@[simp, grind =] lemma comp_mapDir (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂)
    (d : Dir E₁) : (ψ.comp φ).mapDir d = ψ.mapDir (φ.mapDir d) := by
  rcases d with ⟨e, _ | _⟩ <;> cases h : (φ.onEdgeDir e).isFwd <;> simp [mapDir, comp, h]
@[simp, grind =] lemma comp_id (φ : GraphMorphism G₁ G₂) : φ.comp (GraphMorphism.id G₁) = φ :=
  GraphMorphism.ext rfl rfl
@[simp, grind =] lemma id_comp (φ : GraphMorphism G₁ G₂) : (GraphMorphism.id G₂).comp φ = φ :=
  GraphMorphism.ext rfl (funext fun _ ↦ id_mapDir G₂ _)
@[simp, grind =] lemma comp_assoc (χ : GraphMorphism G₃ G₄) (ψ : GraphMorphism G₂ G₃)
    (φ : GraphMorphism G₁ G₂) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  GraphMorphism.ext rfl (funext fun _ ↦ comp_mapDir χ ψ _)
@[simp, grind =] theorem comp_toGraphMap (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂) :
    (ψ.comp φ).toGraphMap = ψ.toGraphMap.comp φ.toGraphMap :=
  GraphMap.ext rfl (heq_of_eq (funext fun e ↦ Walk.eq_of_steps_eq <| by
    change ((ψ.comp φ).toGraphMap.onEdge e).steps =
      (ψ.toGraphMap.mapWalk (φ.toGraphMap.onEdge e)).steps
    rw [ψ.steps_mapWalk_toGraphMap]; dsimp [toGraphMap, comp]
    rw [Walk.steps_consDir, Walk.steps_consDir]; rfl))

/-- Proportional action of `φ.toGraphMap.toFun` along an oriented bounded edge `d`. -/
lemma toFun_toGraphMap_dirEdgeMap (φ : GraphMorphism G₁ G₂) (d : Dir E₁) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (G₁.edgeLen d.edge)) :
    φ.toGraphMap.toFun (G₁.dirEdgeMap d s) =
      G₂.dirEdgeMap (φ.mapDir d) (G₂.edgeLen (φ.mapDir d).edge / G₁.edgeLen d.edge * s) := by
  rcases d with ⟨e, _ | _⟩
  · rw [← Dir.bwd_def, φ.toGraphMap.toFun_dirEdgeMap (.bwd e) hs, Dir.bwd_edge]
    have hsb : G₂.dirSrc (φ.mapDir (.bwd e)) = φ.onVertex (G₁.tgt e) :=
      (φ.dirSrc_mapDir (.bwd e)).trans (congrArg φ.onVertex (G₁.dirSrc_bwd e))
    have htb : G₂.dirTgt (φ.mapDir (.bwd e)) = φ.onVertex (G₁.src e) :=
      (φ.dirTgt_mapDir (.bwd e)).trans (congrArg φ.onVertex (G₁.dirTgt_bwd e))
    change (Walk.consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
        (.nil (φ.onVertex (G₁.tgt e)))).reverse.evalAt
        ((Walk.consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
          (.nil (φ.onVertex (G₁.tgt e)))).reverse.length / G₁.edgeLen e * s) = _
    rw [show (Walk.consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
        (.nil (φ.onVertex (G₁.tgt e)))).reverse =
        Walk.consDir (φ.mapDir (.bwd e)) hsb htb (.nil _) from
      Walk.eq_of_steps_eq (by rw [Walk.steps_reverse, Walk.steps_consDir, Walk.steps_consDir]; rfl),
      Walk.length_consDir, Walk.length_nil, add_zero]
    exact evalAt_consDir_nil G₂ (φ.mapDir (.bwd e)) _ _
      (mul_div_le_self_of_le (G₂.edgeLen_nonneg _) (G₁.edgeLen_pos e) hs.2)
  · rw [← Dir.fwd_def, φ.toGraphMap.toFun_dirEdgeMap (.fwd e) hs, Dir.fwd_edge, φ.mapDir_fwd]
    change (Walk.consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
        (.nil (φ.onVertex (G₁.tgt e)))).evalAt
        ((Walk.consDir (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
          (.nil (φ.onVertex (G₁.tgt e)))).length / G₁.edgeLen e * s) = _
    rw [Walk.length_consDir, Walk.length_nil, add_zero]
    exact evalAt_consDir_nil G₂ (φ.onEdgeDir e) _ _
      (mul_div_le_self_of_le (G₂.edgeLen_nonneg _) (G₁.edgeLen_pos e) hs.2)

theorem toContinuousMap_comp [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    [Fact G₃.IsPreconnected] [Finite E₁] [Finite E₂]
    (ψ : GraphMorphism G₂ G₃) (φ : GraphMorphism G₁ G₂) :
    (ψ.comp φ).toGraphMap.toContinuousMap =
      ψ.toGraphMap.toContinuousMap.comp φ.toGraphMap.toContinuousMap := by
  ext x; cases x with
  | vertex _ => rfl | ray r _ => exact r.elim
  | edge e t =>
    simp only [GraphMap.toContinuousMap_apply, ContinuousMap.comp_apply]
    rw [← G₁.edgeMap_coe_Ioo e t, ← dirEdgeMap_fwd G₁ e]
    have ht : t.1 ∈ Set.Icc 0 (G₁.edgeLen (Dir.fwd e).edge) := ⟨t.2.1.le, t.2.2.le⟩
    rw [toFun_toGraphMap_dirEdgeMap (ψ.comp φ) (.fwd e) ht,
      toFun_toGraphMap_dirEdgeMap φ (.fwd e) ht]; dsimp only [Dir.fwd_edge]
    rw [toFun_toGraphMap_dirEdgeMap ψ (φ.mapDir (.fwd e))
      ⟨mul_nonneg (div_nonneg (G₂.edgeLen_nonneg _) (G₁.edgeLen_nonneg _)) t.2.1.le,
        mul_div_le_self_of_le (G₂.edgeLen_nonneg _) (G₁.edgeLen_pos e) t.2.2.le⟩, comp_mapDir]
    congr 1; field_simp [G₂.edgeLen_ne_zero _, G₁.edgeLen_ne_zero e]

end GraphMorphism
end StallingsGraphMorphisms

/-! ### 4. Subdivision of a Non-Collapsing `GraphMap` -/

section Subdivision

private lemma Walk.sum_edgeLen_steps_get {V E R : Type*} {G : MetricGraph V E R} {u v : V}
    (w : G.Walk u v) : ∑ r : Fin w.stepLength, G.edgeLen (w.steps.get r).edge = w.length := by
  induction w with
  | nil _ => exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 r
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    exact (Fin.sum_univ_succ _).trans (congrArg (G.edgeLen e + ·) ih)

namespace GraphMap
variable {V₁ E₁ V₂ E₂ : Type*} {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}

/-- Vertex type of the canonical subdivision of `G₁` along `f : GraphMap G₁ G₂`. -/
abbrev SubdivVertex (f : GraphMap G₁ G₂) :=
  V₁ ⊕ Σ e : E₁, Fin ((f.onEdge e).stepLength - 1)
/-- Bounded-edge type of the canonical subdivision of `G₁` along `f : GraphMap G₁ G₂`. -/
abbrev SubdivEdge (f : GraphMap G₁ G₂) :=
  Σ e : E₁, Fin (f.onEdge e).stepLength

/-- `i`-th vertex along the subdivided edge chain of `e : E₁` in `f.SubdivVertex`. -/
def subdivChainVertex (f : GraphMap G₁ G₂) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) : f.SubdivVertex :=
  if h0 : i.1 = 0 then .inl (G₁.src e)
  else if hlt : i.1 < (f.onEdge e).stepLength then .inr ⟨e, ⟨i.1 - 1, by omega⟩⟩
  else .inl (G₁.tgt e)

lemma subdivChainVertex_of_pos_lt (f : GraphMap G₁ G₂) (e : E₁)
    {i : Fin ((f.onEdge e).stepLength + 1)} (h0 : i.1 ≠ 0) (hlt : i.1 < (f.onEdge e).stepLength) :
    f.subdivChainVertex e i = .inr ⟨e, ⟨i.1 - 1, by omega⟩⟩ := by
  dsimp [subdivChainVertex]
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hlt)]
lemma subdivChainVertex_last (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    f.subdivChainVertex e (Fin.last (f.onEdge e).stepLength) = .inl (G₁.tgt e) := by
  dsimp [subdivChainVertex, Fin.last]
  rw [dite_eq_right_of_eq_false (eq_false (Nat.ne_of_gt (hf e))),
    dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
private lemma subdivChainVertex_inr (f : GraphMap G₁ G₂) (e : E₁)
    (j : Fin ((f.onEdge e).stepLength - 1)) :
    f.subdivChainVertex e ⟨j.1 + 1, by have := j.isLt; omega⟩ = .inr ⟨e, j⟩ := by
  have hj : j.1 + 1 < (f.onEdge e).stepLength := by have := j.isLt; omega
  rw [subdivChainVertex_of_pos_lt f e (Nat.succ_ne_zero _) hj]
  exact congrArg (fun k : Fin ((f.onEdge e).stepLength - 1) ↦
    (Sum.inr ⟨e, k⟩ : f.SubdivVertex)) (Fin.ext (Nat.add_sub_cancel j.1 1))

/-- Proportional subdivision of `G₁` into single-step edges along `f : GraphMap G₁ G₂`. -/
noncomputable def subdivGraph (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    MetricGraph f.SubdivVertex f.SubdivEdge Empty :=
  ofEdgeLen (fun r ↦ f.subdivChainVertex r.1 r.2.castSucc)
    (fun r ↦ f.subdivChainVertex r.1 r.2.succ)
    (fun r ↦ G₁.edgeLen r.1 * G₂.edgeLen ((f.onEdge r.1).steps.get r.2).edge /
      (f.onEdge r.1).length)
    (fun r ↦ div_pos (mul_pos (G₁.edgeLen_pos r.1) (G₂.edgeLen_pos _))
      (Walk.length_pos_of_stepLength_pos (hf r.1)))
    Empty.elim

@[simp, grind =] lemma subdivGraph_src (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (r : f.SubdivEdge) : (f.subdivGraph hf).src r = f.subdivChainVertex r.1 r.2.castSucc := rfl
@[simp, grind =] lemma subdivGraph_tgt (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (r : f.SubdivEdge) : (f.subdivGraph hf).tgt r = f.subdivChainVertex r.1 r.2.succ := rfl

/-- Suffix walk along subdivided edge `e` starting at step `k` with `d` steps remaining. -/
noncomputable def subdivSuffixAux (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    ∀ (d k : ℕ) (_ : k + d = (f.onEdge e).stepLength),
      (f.subdivGraph hf).Walk (f.subdivChainVertex e ⟨k, by omega⟩) (.inl (G₁.tgt e))
  | 0, k, h => .cast (.nil _) rfl
      ((congrArg (f.subdivChainVertex e) (Fin.ext (show k = (Fin.last _).1 by
        dsimp [Fin.last]; omega))).trans (subdivChainVertex_last f hf e))
  | d + 1, k, h =>
      .consFwd ⟨e, ⟨k, by omega⟩⟩ (f.subdivGraph_src hf _) (f.subdivGraph_tgt hf _)
        (subdivSuffixAux f hf e d (k + 1) (by omega))

private lemma subdivSuffixAux_length (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    ∀ (d k : ℕ) (h : k + d = (f.onEdge e).stepLength),
      (subdivSuffixAux f hf e d k h).length =
        ∑ r : Fin (f.onEdge e).stepLength,
          if k ≤ r.1 then (f.subdivGraph hf).edgeLen ⟨e, r⟩ else 0
  | 0, k, h => by
    rw [subdivSuffixAux, Walk.length_cast, Walk.length_nil]
    symm; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hkr ↦
      absurd hkr (by have := r.isLt; omega)
  | d + 1, k, h => by
    let r₀ : Fin (f.onEdge e).stepLength := ⟨k, by omega⟩
    rw [subdivSuffixAux, Walk.length_consFwd, subdivSuffixAux_length f hf e d (k + 1) _,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
      ← Finset.add_sum_erase (f := fun r : Fin _ ↦ if k ≤ r.1 then _ else 0) _ (Finset.mem_univ r₀),
      ite_eq_right_iff.mpr (by dsimp [r₀]; omega), zero_add,
      ite_eq_left_iff.mpr fun hle ↦ absurd (le_rfl : k ≤ r₀.1) hle]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r.1 ≠ k := fun heq ↦ (Finset.mem_erase.mp hr).1 (Fin.ext heq)
    split_ifs <;> first | rfl | omega

private lemma sum_subdivEdgeLen (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    ∑ r : Fin (f.onEdge e).stepLength, (f.subdivGraph hf).edgeLen ⟨e, r⟩ = G₁.edgeLen e := by
  simp only [subdivGraph, ofEdgeLen_edgeLen]
  have hsum : (∑ x : Fin (f.onEdge e).stepLength,
      G₁.edgeLen e * G₂.edgeLen ((f.onEdge e).steps.get x).edge / (f.onEdge e).length) =
      G₁.edgeLen e / (f.onEdge e).length *
        ∑ x : Fin (f.onEdge e).stepLength, G₂.edgeLen ((f.onEdge e).steps.get x).edge := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Walk.sum_edgeLen_steps_get,
    div_mul_cancel₀ _ (Walk.length_pos_of_stepLength_pos (hf e)).ne']

/-- Subdivision lift `GraphMap G₁ (f.subdivGraph hf)` sending each edge `e` to its subdivided
edge chain. -/
noncomputable def subdivLiftMap (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    GraphMap G₁ (f.subdivGraph hf) where
  onVertex := Sum.inl
  onEdge e := subdivSuffixAux f hf e (f.onEdge e).stepLength 0 (Nat.zero_add _)

/-- Lift a combinatorial walk `p : G₁.Walk u v` to `(f.subdivGraph hf).Walk (.inl u) (.inl v)`. -/
noncomputable def subdivLiftWalk (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) {u v : V₁}
    (p : G₁.Walk u v) : (f.subdivGraph hf).Walk (.inl u) (.inl v) :=
  (f.subdivLiftMap hf).mapWalk p

theorem isPreconnected_subdivGraph (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (hG₁ : G₁.IsPreconnected) : (f.subdivGraph hf).IsPreconnected := by
  have htoInl : ∀ w : f.SubdivVertex, ∃ v : V₁, Nonempty ((f.subdivGraph hf).Walk w (.inl v)) := by
    rintro (v | ⟨e, j⟩)
    · exact ⟨v, ⟨.nil (Sum.inl v)⟩⟩
    · exact ⟨G₁.tgt e, ⟨(subdivSuffixAux f hf e ((f.onEdge e).stepLength - (j.1 + 1)) (j.1 + 1)
        (by have := j.isLt; omega)).cast (subdivChainVertex_inr f e j) rfl⟩⟩
  intro w₁ w₂
  obtain ⟨v₁, ⟨p₁⟩⟩ := htoInl w₁; obtain ⟨v₂, ⟨p₂⟩⟩ := htoInl w₂; obtain ⟨q⟩ := hG₁ v₁ v₂
  exact ⟨p₁.append ((f.subdivLiftWalk hf q).append p₂.reverse)⟩

theorem isConnected_subdivGraph (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (hG₁ : G₁.IsConnected) : (f.subdivGraph hf).IsConnected :=
  ⟨hG₁.nonempty.map Sum.inl, f.isPreconnected_subdivGraph hf hG₁.isPreconnected⟩

/-- Propagate `[Fact G₁.IsPreconnected]` to `f.subdivGraph hf`. -/
instance instFactIsPreconnectedSubdivGraph [Fact G₁.IsPreconnected] (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) : Fact (f.subdivGraph hf).IsPreconnected :=
  ⟨f.isPreconnected_subdivGraph hf Fact.out⟩
/-- Propagate `[Fact G₁.IsConnected]` to `f.subdivGraph hf`. -/
instance instFactIsConnectedSubdivGraph [Fact G₁.IsConnected] (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) : Fact (f.subdivGraph hf).IsConnected :=
  ⟨f.isConnected_subdivGraph hf Fact.out⟩

theorem bettiNumber_subdivGraph [Fintype V₁] [Fintype E₁] (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) : (f.subdivGraph hf).bettiNumber = G₁.bettiNumber := by
  rw [bettiNumber_def, bettiNumber_def, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ e : E₁, (f.onEdge e).stepLength) =
      (∑ e : E₁, ((f.onEdge e).stepLength - 1)) + Fintype.card E₁ := by
    calc (∑ e : E₁, (f.onEdge e).stepLength)
        = ∑ e : E₁, ((f.onEdge e).stepLength - 1 + 1) :=
            Finset.sum_congr rfl fun e _ ↦ (Nat.sub_add_cancel (hf e)).symm
      _ = (∑ e : E₁, ((f.onEdge e).stepLength - 1)) + Fintype.card E₁ := by
            simp [Finset.sum_add_distrib]
  rw [hsum]; omega

lemma onVertex_subdivChainVertex (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) :
    (match f.subdivChainVertex e i with
      | .inl v => f.onVertex v
      | .inr ⟨e', j⟩ => (f.onEdge e').vertexAt ⟨j.1 + 1, by have := j.isLt; omega⟩) =
      (f.onEdge e).vertexAt i := by
  by_cases h0 : i.1 = 0
  · have hi : i = 0 := Fin.ext h0
    subst hi; exact (f.onEdge e).vertexAt_zero.symm
  · by_cases hlt : i.1 < (f.onEdge e).stepLength
    · rw [subdivChainVertex_of_pos_lt f e h0 hlt]
      exact congrArg (f.onEdge e).vertexAt (Fin.ext (by dsimp; omega))
    · have hi : i = Fin.last (f.onEdge e).stepLength :=
        Fin.ext (by have := i.is_le; dsimp [Fin.last]; omega)
      subst hi; rw [subdivChainVertex_last f hf e]; exact (f.onEdge e).vertexAt_last.symm

/-- Canonical Stallings `GraphMorphism (f.subdivGraph hf) G₂` evaluating each subdivided edge as a
single step of `f.onEdge e`. -/
def subdivMorphism (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    GraphMorphism (f.subdivGraph hf) G₂ where
  onVertex
    | .inl v => f.onVertex v
    | .inr ⟨e, j⟩ => (f.onEdge e).vertexAt ⟨j.1 + 1, by have := j.isLt; omega⟩
  onEdgeDir r := (f.onEdge r.1).steps.get r.2
  dirSrc_onEdgeDir := fun ⟨e, r⟩ ↦
    (Walk.dirSrc_steps_get (f.onEdge e) r).trans (onVertex_subdivChainVertex f hf e r.castSucc).symm
  dirTgt_onEdgeDir := fun ⟨e, r⟩ ↦
    (Walk.dirTgt_steps_get (f.onEdge e) r).trans (onVertex_subdivChainVertex f hf e r.succ).symm

private lemma steps_map_subdivMorphism (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    ∀ (d k : ℕ) (h : k + d = (f.onEdge e).stepLength),
      (subdivSuffixAux f hf e d k h).steps.map (f.subdivMorphism hf).mapDir =
        (f.onEdge e).steps.drop k
  | 0, k, h => by
    have hk : k = (f.onEdge e).stepLength := by omega
    subst hk; rw [subdivSuffixAux, Walk.steps_cast, Walk.steps_nil]
    simp [Walk.stepLength_def]
  | d + 1, k, h => by
    rw [subdivSuffixAux, Walk.steps_consFwd, List.map_cons,
      steps_map_subdivMorphism f hf e d (k + 1) (by omega)]
    exact List.cons_getElem_drop_succ (l := (f.onEdge e).steps) (n := k)
      (h := by rw [← Walk.stepLength_def]; omega)

@[simp, grind =] theorem subdivMorphism_comp_subdivLiftMap (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) : (f.subdivMorphism hf).toGraphMap.comp (f.subdivLiftMap hf) = f :=
  GraphMap.ext rfl (heq_of_eq (funext fun e ↦ Walk.eq_of_steps_eq <| by
    change ((f.subdivMorphism hf).toGraphMap.mapWalk ((f.subdivLiftMap hf).onEdge e)).steps = _
    rw [(f.subdivMorphism hf).steps_mapWalk_toGraphMap]
    exact steps_map_subdivMorphism f hf e (f.onEdge e).stepLength 0 (Nat.zero_add _)))

@[simp, grind =] theorem subdivMorphism_mapWalk_subdivLiftWalk (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) {u v : V₁} (p : G₁.Walk u v) :
    (f.subdivMorphism hf).toGraphMap.mapWalk (f.subdivLiftWalk hf p) = f.mapWalk p :=
  Walk.eq_of_steps_eq <| by
    have h := congrArg Walk.steps
      (GraphMap.mapWalk_comp (f.subdivMorphism hf).toGraphMap (f.subdivLiftMap hf) p)
    exact h.symm.trans (congrArg (fun g : GraphMap G₁ G₂ ↦ (g.mapWalk p).steps)
      (subdivMorphism_comp_subdivLiftMap f hf))

/-- Cumulative arc-length offset at vertex `i` along subdivided edge `e` in `f.subdivGraph hf`. -/
noncomputable def subdivPrefixLen (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) : ℝ :=
  ∑ x : Fin (f.onEdge e).stepLength,
    if x.1 < i.1 then (f.subdivGraph hf).edgeLen ⟨e, x⟩ else 0

private lemma subdivPrefixLen_zero (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    f.subdivPrefixLen hf e 0 = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
private lemma subdivPrefixLen_last (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    f.subdivPrefixLen hf e (Fin.last (f.onEdge e).stepLength) = G₁.edgeLen e := by
  dsimp [subdivPrefixLen, Fin.last]; simpa [Fin.is_lt] using sum_subdivEdgeLen f hf e
private lemma subdivPrefixLen_nonneg (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) : 0 ≤ f.subdivPrefixLen hf e i :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [(f.subdivGraph hf).edgeLen_nonneg _, le_rfl]
private lemma subdivPrefixLen_le_edgeLen (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) : f.subdivPrefixLen hf e i ≤ G₁.edgeLen e := by
  rw [← sum_subdivEdgeLen f hf e]; refine Finset.sum_le_sum fun _ _ ↦ ?_
  split_ifs; exacts [le_rfl, (f.subdivGraph hf).edgeLen_nonneg _]
private lemma subdivPrefixLen_succ (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (r : Fin (f.onEdge e).stepLength) :
    f.subdivPrefixLen hf e r.succ =
      f.subdivPrefixLen hf e r.castSucc + (f.subdivGraph hf).edgeLen ⟨e, r⟩ := by
  dsimp [subdivPrefixLen]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add (f := fun x : Fin _ ↦ if x.1 < r.1 then _ else 0) _ (Finset.mem_univ r)]
  simp only [lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, add_zero]
  congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hne : x.1 ≠ r.1 := fun heq ↦ (Finset.mem_erase.mp hx).1 (Fin.ext heq)
  split_ifs <;> first | rfl | omega

private lemma subdivLiftMap_onEdge_length (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁) :
    ((f.subdivLiftMap hf).onEdge e).length = G₁.edgeLen e := by
  change (subdivSuffixAux f hf e (f.onEdge e).stepLength 0 (Nat.zero_add _)).length = G₁.edgeLen e
  rw [subdivSuffixAux_length]; simpa using sum_subdivEdgeLen f hf e

private lemma subdivSuffixAux_evalAt_edgeMap (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (r : Fin (f.onEdge e).stepLength) {s : ℝ}
    (hs : s ∈ Set.Icc 0 ((f.subdivGraph hf).edgeLen ⟨e, r⟩)) :
    ∀ (a k : ℕ) (_ : k + a = r.1) (hd : ℕ) (hkd : k + hd = (f.onEdge e).stepLength),
      (subdivSuffixAux f hf e hd k hkd).evalAt
        (f.subdivPrefixLen hf e r.castSucc - f.subdivPrefixLen hf e ⟨k, by omega⟩ + s) =
        (f.subdivGraph hf).edgeMap ⟨e, r⟩ s
  | 0, k, ha, 0, hkd => by have := r.isLt; omega
  | 0, k, ha, hd + 1, hkd => by
    have hk : k = r.1 := by omega
    subst hk
    have hsub : f.subdivPrefixLen hf e r.castSucc - f.subdivPrefixLen hf e ⟨r.1, by omega⟩ = 0 :=
      sub_eq_zero.mpr rfl
    rw [subdivSuffixAux, hsub, zero_add, Walk.evalAt_consFwd]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  | a + 1, k, ha, 0, hkd => by have := r.isLt; omega
  | a + 1, k, ha, hd + 1, hkd => by
    have hk_lt : k < (f.onEdge e).stepLength := by omega
    have hstep := subdivPrefixLen_succ f hf e ⟨k, hk_lt⟩
    rw [subdivSuffixAux, Walk.evalAt_consFwd]
    let u := f.subdivPrefixLen hf e r.castSucc - f.subdivPrefixLen hf e ⟨k + 1, by omega⟩ + s
    have harg : f.subdivPrefixLen hf e r.castSucc - f.subdivPrefixLen hf e ⟨k, by omega⟩ + s =
        (f.subdivGraph hf).edgeLen ⟨e, ⟨k, hk_lt⟩⟩ + u := by
      dsimp [u]
      linarith [show f.subdivPrefixLen hf e ⟨k + 1, by omega⟩ =
        f.subdivPrefixLen hf e (⟨k, hk_lt⟩ : Fin _).succ from rfl,
        show f.subdivPrefixLen hf e ⟨k, by omega⟩ =
          f.subdivPrefixLen hf e (⟨k, hk_lt⟩ : Fin _).castSucc from rfl]
    have hdiff_nn : 0 ≤ f.subdivPrefixLen hf e r.castSucc -
        f.subdivPrefixLen hf e ⟨k + 1, by omega⟩ := by
      rw [sub_nonneg]; dsimp [subdivPrefixLen]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs <;> first | exact le_rfl | exact (f.subdivGraph hf).edgeLen_nonneg _ | omega
    have hu_nn : 0 ≤ u := by dsimp [u]; linarith [hs.1]
    rw [harg]
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hs0 : s = 0 := by dsimp [u] at hu0; linarith [hs.1]
      have ha0 : a = 0 := by
        by_contra hane
        have hk1_lt : k + 1 < r.1 := by omega
        have hpos_k1 : 0 < (f.subdivGraph hf).edgeLen ⟨e, ⟨k + 1, by omega⟩⟩ :=
          (f.subdivGraph hf).edgeLen_pos _
        have hlt_sum : f.subdivPrefixLen hf e ⟨k + 1, by omega⟩ <
            f.subdivPrefixLen hf e r.castSucc := by
          dsimp [subdivPrefixLen]
          refine Finset.sum_lt_sum (fun x _ ↦ by
            split_ifs <;> first | exact le_rfl | exact (f.subdivGraph hf).edgeLen_nonneg _ | omega)
            ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, by
              rw [ite_eq_right_iff.mpr (by dsimp; omega),
                ite_eq_left_iff.mpr fun h ↦ absurd hk1_lt h]
              exact hpos_k1⟩
        dsimp [u] at hu0; linarith [hs.1]
      rw [← hu0, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        (f.subdivGraph hf).edgeMap_edgeLen, hs0, (f.subdivGraph hf).edgeMap_zero]
      dsimp [subdivGraph]
      exact congrArg (fun idx ↦ Point.vertex (f.subdivChainVertex e idx))
        (Fin.ext (by dsimp; omega))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), add_sub_cancel_left]
      exact subdivSuffixAux_evalAt_edgeMap f hf e r hs a (k + 1) (by omega) hd (by omega)

private lemma subdivLiftMap_onEdge_evalAt_edgeMap (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (e : E₁) (r : Fin (f.onEdge e).stepLength) {s : ℝ}
    (hs : s ∈ Set.Icc 0 ((f.subdivGraph hf).edgeLen ⟨e, r⟩)) :
    ((f.subdivLiftMap hf).onEdge e).evalAt (f.subdivPrefixLen hf e r.castSucc + s) =
      (f.subdivGraph hf).edgeMap ⟨e, r⟩ s := by
  have h := subdivSuffixAux_evalAt_edgeMap f hf e r hs r.1 0 (Nat.zero_add _)
    (f.onEdge e).stepLength (Nat.zero_add _)
  have hz : f.subdivPrefixLen hf e ⟨0, _⟩ = 0 := subdivPrefixLen_zero f hf e
  rwa [hz, sub_zero] at h

private lemma exists_subdiv_interval (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G₁.edgeLen e)) :
    ∃ r : Fin (f.onEdge e).stepLength,
      t ∈ Set.Icc (f.subdivPrefixLen hf e r.castSucc) (f.subdivPrefixLen hf e r.succ) := by
  have aux : ∀ (d k : ℕ) (_ : k + (d + 1) = (f.onEdge e).stepLength),
      f.subdivPrefixLen hf e ⟨k, by omega⟩ ≤ t →
      ∃ r : Fin (f.onEdge e).stepLength,
        t ∈ Set.Icc (f.subdivPrefixLen hf e r.castSucc) (f.subdivPrefixLen hf e r.succ) := by
    intro d; induction d with
    | zero =>
      intro k hk hlo; refine ⟨⟨k, by omega⟩, hlo, ?_⟩
      have heq : (⟨k, by omega⟩ : Fin (f.onEdge e).stepLength).succ =
          Fin.last (f.onEdge e).stepLength := Fin.ext (by dsimp [Fin.last]; omega)
      rw [heq, subdivPrefixLen_last]; exact ht.2
    | succ d ih =>
      intro k hk hlo
      by_cases hhi : t ≤ f.subdivPrefixLen hf e (⟨k, by omega⟩ : Fin _).succ
      · exact ⟨⟨k, by omega⟩, hlo, hhi⟩
      · exact ih (k + 1) (by omega) (le_of_not_ge hhi)
  exact aux ((f.onEdge e).stepLength - 1) 0 (by have := hf e; omega)
    (by rw [show (⟨0, Nat.succ_pos _⟩ : Fin _) = 0 from rfl, subdivPrefixLen_zero]; exact ht.1)

/-- Inverse point map `(f.subdivGraph hf).Point → G₁.Point` collapsing subdivision vertices. -/
noncomputable def subdivInvFun (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    (f.subdivGraph hf).Point → G₁.Point
  | .vertex (.inl v) => .vertex v
  | .vertex (.inr ⟨e, j⟩) =>
      G₁.edgeMap e (f.subdivPrefixLen hf e ⟨j.1 + 1, by have := j.isLt; omega⟩)
  | .edge ⟨e, r⟩ s => G₁.edgeMap e (f.subdivPrefixLen hf e r.castSucc + s.1)
  | .ray r _ => r.elim

private lemma subdivInvFun_vertex_chain (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) (e : E₁)
    (i : Fin ((f.onEdge e).stepLength + 1)) :
    f.subdivInvFun hf (.vertex (f.subdivChainVertex e i)) =
      G₁.edgeMap e (f.subdivPrefixLen hf e i) := by
  by_cases h0 : i.1 = 0
  · have hi : i = 0 := Fin.ext h0
    subst hi; rw [subdivPrefixLen_zero, G₁.edgeMap_zero]; rfl
  · by_cases hlt : i.1 < (f.onEdge e).stepLength
    · rw [subdivChainVertex_of_pos_lt f e h0 hlt]; dsimp [subdivInvFun]
      exact congrArg (G₁.edgeMap e ∘ f.subdivPrefixLen hf e) (Fin.ext (by dsimp; omega))
    · have hi : i = Fin.last (f.onEdge e).stepLength :=
        Fin.ext (by have := i.is_le; dsimp [Fin.last]; omega)
      subst hi; rw [subdivChainVertex_last f hf e, subdivPrefixLen_last, G₁.edgeMap_edgeLen]; rfl

private lemma subdivInvFun_edgeMap (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (er : f.SubdivEdge) {s : ℝ} (hs : s ∈ Set.Icc 0 ((f.subdivGraph hf).edgeLen er)) :
    f.subdivInvFun hf ((f.subdivGraph hf).edgeMap er s) =
      G₁.edgeMap er.1 (f.subdivPrefixLen hf er.1 er.2.castSucc + s) := by
  rcases er with ⟨e, r⟩; rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [(f.subdivGraph hf).edgeMap_zero, add_zero]
    exact subdivInvFun_vertex_chain f hf e r.castSucc
  · rcases eq_or_lt_of_le hs.2 with rfl | hsl
    · rw [(f.subdivGraph hf).edgeMap_edgeLen, ← subdivPrefixLen_succ f hf e r]
      exact subdivInvFun_vertex_chain f hf e r.succ
    · rw [(f.subdivGraph hf).edgeMap_of_mem_Ioo ⟨e, r⟩ ⟨hs0, hsl⟩]; rfl

/-- Canonical topological homeomorphism `G₁.Point ≃ₜ (f.subdivGraph hf).Point` induced by
proportional edge subdivision. -/
noncomputable def subdivHomeomorph [Fact G₁.IsPreconnected] [Finite E₁] (f : GraphMap G₁ G₂)
    (hf : f.IsNonCollapsing) : G₁.Point ≃ₜ (f.subdivGraph hf).Point where
  toFun := (f.subdivLiftMap hf).toFun
  invFun := f.subdivInvFun hf
  left_inv x := by
    cases x with
    | vertex _ => rfl | ray r _ => exact r.elim
    | edge e t =>
      obtain ⟨r, hr0, hr1⟩ := exists_subdiv_interval f hf e ⟨t.2.1.le, t.2.2.le⟩
      have hs : t.1 - f.subdivPrefixLen hf e r.castSucc ∈
          Set.Icc 0 ((f.subdivGraph hf).edgeLen ⟨e, r⟩) :=
        ⟨by linarith, by linarith [subdivPrefixLen_succ f hf e r]⟩
      have heval : (f.subdivLiftMap hf).toFun (.edge e t) =
          (f.subdivGraph hf).edgeMap ⟨e, r⟩ (t.1 - f.subdivPrefixLen hf e r.castSucc) := by
        rw [GraphMap.toFun_edge, subdivLiftMap_onEdge_length f hf e,
          div_self (G₁.edgeLen_ne_zero e), one_mul]
        have h := subdivLiftMap_onEdge_evalAt_edgeMap f hf e r hs
        rwa [add_sub_cancel] at h
      rw [heval, subdivInvFun_edgeMap f hf ⟨e, r⟩ hs, add_sub_cancel, G₁.edgeMap_coe_Ioo]
  right_inv y := by
    have hedge : ∀ (er : f.SubdivEdge) {s : ℝ}
        (hs : s ∈ Set.Icc 0 ((f.subdivGraph hf).edgeLen er)),
        (f.subdivLiftMap hf).toFun (f.subdivInvFun hf ((f.subdivGraph hf).edgeMap er s)) =
          (f.subdivGraph hf).edgeMap er s := by
      rintro ⟨e, r⟩ s hs; rw [subdivInvFun_edgeMap f hf ⟨e, r⟩ hs]
      have ht : f.subdivPrefixLen hf e r.castSucc + s ∈ Set.Icc 0 (G₁.edgeLen e) :=
        ⟨add_nonneg (subdivPrefixLen_nonneg f hf e _) hs.1, by
          linarith [hs.2, subdivPrefixLen_succ f hf e r, subdivPrefixLen_le_edgeLen f hf e r.succ]⟩
      rw [(f.subdivLiftMap hf).toFun_edgeMap e ht, subdivLiftMap_onEdge_length f hf e,
        div_self (G₁.edgeLen_ne_zero e), one_mul]
      exact subdivLiftMap_onEdge_evalAt_edgeMap f hf e r hs
    cases y with
    | ray r _ => exact r.elim
    | edge er s =>
      rw [← (f.subdivGraph hf).edgeMap_coe_Ioo er s]; exact hedge er ⟨s.2.1.le, s.2.2.le⟩
    | vertex w =>
      rcases w with v | ⟨e, j⟩
      · rfl
      · have hj : j.1 < (f.onEdge e).stepLength := by have := j.isLt; omega
        have hv : (Point.vertex (.inr ⟨e, j⟩) : (f.subdivGraph hf).Point) =
            (f.subdivGraph hf).edgeMap ⟨e, ⟨j.1, hj⟩⟩
              ((f.subdivGraph hf).edgeLen ⟨e, ⟨j.1, hj⟩⟩) := by
          rw [(f.subdivGraph hf).edgeMap_edgeLen]; dsimp [subdivGraph]
          exact congrArg Point.vertex (subdivChainVertex_inr f e j).symm
        rw [hv]; exact hedge _ ⟨(f.subdivGraph hf).edgeLen_nonneg _, le_rfl⟩
  continuous_toFun := (f.subdivLiftMap hf).continuous_toFun
  continuous_invFun := by
    exact continuous_point_of_edgeMap _ fun er ↦
      ((G₁.continuous_edgeMap er.1).comp
        (continuous_const.add continuous_subtype_val)).congr fun s ↦
        (subdivInvFun_edgeMap f hf er s.2).symm

@[simp, grind =] lemma subdivHomeomorph_toContinuousMap [Fact G₁.IsPreconnected] [Finite E₁]
    (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    (f.subdivHomeomorph hf : C(G₁.Point, (f.subdivGraph hf).Point)) =
      (f.subdivLiftMap hf).toContinuousMap := rfl

theorem subdivMorphism_comp_subdivHomeomorph_homotopic [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] [Finite E₁] (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing) :
    ContinuousMap.Homotopic
      ((f.subdivMorphism hf).toGraphMap.toContinuousMap.comp
        (f.subdivHomeomorph hf : C(G₁.Point, (f.subdivGraph hf).Point)))
      f.toContinuousMap := by
  rw [subdivHomeomorph_toContinuousMap]
  simpa [subdivMorphism_comp_subdivLiftMap] using
    (toContinuousMap_comp_homotopic (f.subdivMorphism hf).toGraphMap (f.subdivLiftMap hf)).symm

end GraphMap
end Subdivision

end MetricGraph
