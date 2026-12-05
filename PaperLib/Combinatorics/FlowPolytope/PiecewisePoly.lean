module

public import PaperLib.Combinatorics.FlowPolytope.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise Polynomiality of Flow-Polytope Sums (Sturmfels's Theorem)

standard Lean axioms, elementary proof of Sturmfels's flow-polytope piecewise polynomiality
theorem with
sharp degree bound `deg Q + b₁(G)` on arbitrary `G : OrderedDigraph m E`.
-/

@[expose] public section
namespace FlowPolytope
open Finset
open scoped Matrix

/-! ### 1. Integer Net Flows, Cut Functionals, Nonnegative & Positive Flow Spaces -/

section NetFlows
variable {m : ℕ} {E : Type*}

/-- Integer net flow at vertex `i` of an edge weighting `f : E → ℤ`: outgoing minus incoming. -/
def OrderedDigraph.intNetFlow [Fintype E] (G : OrderedDigraph m E) (f : E → ℤ) (i : Fin m) : ℤ :=
  (∑ e ∈ univ.filter (G.src · = i), f e) - (∑ e ∈ univ.filter (G.dst · = i), f e)

theorem OrderedDigraph.intNetFlow_def [Fintype E] (G : OrderedDigraph m E) (f : E → ℤ) (i : Fin m) :
    G.intNetFlow f i =
      (∑ e ∈ univ.filter (G.src · = i), f e) - (∑ e ∈ univ.filter (G.dst · = i), f e) := rfl

@[simp, grind =] theorem OrderedDigraph.intNetFlow_zero [Fintype E] (G : OrderedDigraph m E)
    (i : Fin m) : G.intNetFlow 0 i = 0 := by simp [intNetFlow_def]

@[simp, grind =] theorem OrderedDigraph.intNetFlow_add [Fintype E] (G : OrderedDigraph m E)
    (f g : E → ℤ) (i : Fin m) : G.intNetFlow (f + g) i = G.intNetFlow f i + G.intNetFlow g i := by
  simp only [intNetFlow_def, Pi.add_apply, sum_add_distrib]; ring

@[simp, grind =] theorem OrderedDigraph.intNetFlow_sub [Fintype E] (G : OrderedDigraph m E)
    (f g : E → ℤ) (i : Fin m) : G.intNetFlow (f - g) i = G.intNetFlow f i - G.intNetFlow g i := by
  simp only [intNetFlow_def, Pi.sub_apply, sum_sub_distrib]; ring

@[simp, grind =] theorem OrderedDigraph.intNetFlow_neg [Fintype E] (G : OrderedDigraph m E)
    (f : E → ℤ) (i : Fin m) : G.intNetFlow (-f) i = -G.intNetFlow f i := by
  simp only [intNetFlow_def, Pi.neg_apply, sum_neg_distrib]; ring

/-- The sum of integer net flows over all vertices vanishes identically. -/
theorem OrderedDigraph.sum_intNetFlow_eq_zero [Fintype E] (G : OrderedDigraph m E) (f : E → ℤ) :
    ∑ i : Fin m, G.intNetFlow f i = 0 := by
  simp only [intNetFlow_def, sum_sub_distrib]
  rw [sum_fiberwise_of_maps_to (g := G.src) (fun _ _ ↦ mem_univ _),
    sum_fiberwise_of_maps_to (g := G.dst) (fun _ _ ↦ mem_univ _), sub_self]

/-- Prefix-cut identity: summing `G.intNetFlow f` over `{j ≤ i}` gives the cut flow `(≤ i, > i)`. -/
theorem OrderedDigraph.sum_prefix_intNetFlow [Fintype E] (G : OrderedDigraph m E) (f : E → ℤ)
    (i : Fin m) : ∑ j ∈ univ.filter (· ≤ i), G.intNetFlow f j =
      ∑ e ∈ univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e), f e := by
  classical
  simp only [intNetFlow_def, sum_sub_distrib]
  have hfib (g : E → Fin m) : ∑ j ∈ univ.filter (· ≤ i), ∑ e ∈ univ.filter (g · = j), f e =
      ∑ e ∈ univ.filter (g · ≤ i), f e := by
    rw [← sum_fiberwise_of_maps_to (g := g) (t := univ.filter (· ≤ i)) (fun _ h ↦ by simpa using h)]
    refine sum_congr rfl fun j hj ↦ congrArg (fun s ↦ ∑ e ∈ s, f e) (ext fun e ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨fun h ↦ ⟨h ▸ hj, h⟩, And.right⟩
  have hunion : univ.filter (G.src · ≤ i) = univ.filter (G.dst · ≤ i) ∪
      univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun hle ↦ if hd : G.dst e ≤ i then Or.inl hd else Or.inr ⟨hle, lt_of_not_ge hd⟩,
      fun h ↦ h.elim (fun hd ↦ le_of_lt ((G.src_lt_dst e).trans_le hd)) And.left⟩
  rw [hfib G.src, hfib G.dst, hunion,
    sum_union (disjoint_filter.2 fun _ _ hd hgt ↦ not_lt_of_ge hd hgt.2)]; ring

/-- Net degree of vertex `i` in `G`: outdegree minus indegree, equal to the net flow of `1`. -/
def OrderedDigraph.netDegree [Fintype E] (G : OrderedDigraph m E) (i : Fin m) : ℤ :=
  (G.outdeg i : ℤ) - (G.indeg i : ℤ)

theorem OrderedDigraph.netDegree_def [Fintype E] (G : OrderedDigraph m E) (i : Fin m) :
    G.netDegree i = (G.outdeg i : ℤ) - (G.indeg i : ℤ) := rfl

@[simp, grind =] theorem OrderedDigraph.intNetFlow_one [Fintype E] (G : OrderedDigraph m E)
    (i : Fin m) : G.intNetFlow (fun _ ↦ 1) i = G.netDegree i := by
  simp [intNetFlow_def, netDegree_def, outdeg_def, indeg_def]

/-- Cut functional `∑_{i ∈ S} a_i` associated to a vertex subset `S ⊆ Fin m`. -/
def cutFunctional (S : Finset (Fin m)) (a : Fin m → ℤ) : ℤ := ∑ i ∈ S, a i

theorem cutFunctional_def (S : Finset (Fin m)) (a : Fin m → ℤ) :
    cutFunctional S a = ∑ i ∈ S, a i := rfl

@[simp, grind =] theorem cutFunctional_empty (a : Fin m → ℤ) : cutFunctional ∅ a = 0 := by
  simp [cutFunctional_def]

@[simp, grind =] theorem cutFunctional_singleton (i : Fin m) (a : Fin m → ℤ) :
    cutFunctional {i} a = a i := by simp [cutFunctional_def]

@[simp, grind =] theorem cutFunctional_insert {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S)
    (a : Fin m → ℤ) : cutFunctional (insert i S) a = a i + cutFunctional S a := by
  simp [cutFunctional_def, sum_insert hi]

/-- Sign-pattern equivalence of two net-flow vectors on all cut functionals `∑_{i ∈ S} ·`. -/
def SameCutSigns (a b : Fin m → ℤ) : Prop := ∀ S : Finset (Fin m),
  (cutFunctional S a < 0 ↔ cutFunctional S b < 0) ∧ (cutFunctional S a = 0 ↔ cutFunctional S b = 0)

theorem sameCutSigns_def (a b : Fin m → ℤ) : SameCutSigns a b = ∀ S : Finset (Fin m),
    (cutFunctional S a < 0 ↔ cutFunctional S b < 0) ∧
    (cutFunctional S a = 0 ↔ cutFunctional S b = 0) := rfl

@[simp, grind =] theorem sameCutSigns_iff (a b : Fin m → ℤ) : SameCutSigns a b ↔
    ∀ S : Finset (Fin m), (cutFunctional S a < 0 ↔ cutFunctional S b < 0) ∧
      (cutFunctional S a = 0 ↔ cutFunctional S b = 0) := Iff.rfl

/-- Reflexivity of `SameCutSigns`. -/
theorem SameCutSigns.refl (a : Fin m → ℤ) : SameCutSigns a a := fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩

/-- Symmetry of `SameCutSigns`. -/
theorem SameCutSigns.symm {a b : Fin m → ℤ} (h : SameCutSigns a b) : SameCutSigns b a :=
  fun S ↦ ⟨(h S).1.symm, (h S).2.symm⟩

/-- Transitivity of `SameCutSigns`. -/
theorem SameCutSigns.trans {a b c : Fin m → ℤ} (h1 : SameCutSigns a b) (h2 : SameCutSigns b c) :
    SameCutSigns a c := fun S ↦ ⟨(h1 S).1.trans (h2 S).1, (h1 S).2.trans (h2 S).2⟩

/-- A nonnegative integer flow on `G` with prescribed net-flow vector `a : Fin m → ℤ`. -/
@[ext] structure NonnegFlow [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) where
  /-- Nonnegative integer flow on each edge. -/ edge : E → ℕ
  /-- Conservation of net flow at every vertex. -/
  balance : ∀ i : Fin m, G.intNetFlow (fun e ↦ (edge e : ℤ)) i = a i

/-- Every edge value of a nonnegative flow is bounded above by the prefix cut sum at its source. -/
theorem NonnegFlow.edge_le_prefix_cut [Fintype E] {G : OrderedDigraph m E} {a : Fin m → ℤ}
    (F : NonnegFlow G a) (e : E) : (F.edge e : ℤ) ≤ ∑ j ∈ univ.filter (· ≤ G.src e), a j := by
  have hpref := G.sum_prefix_intNetFlow (fun e' ↦ (F.edge e' : ℤ)) (G.src e)
  rw [sum_congr rfl fun j _ ↦ F.balance j] at hpref; rw [hpref]
  exact single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (by simp [G.src_lt_dst e])

/-- Natural-number form of the prefix-cut bound on each edge flow. -/
theorem NonnegFlow.edge_le_toNat_prefix_cut [Fintype E] {G : OrderedDigraph m E} {a : Fin m → ℤ}
    (F : NonnegFlow G a) (e : E) : F.edge e ≤ (∑ j ∈ univ.filter (· ≤ G.src e), a j).toNat := by
  have := F.edge_le_prefix_cut e; omega

/-- Finiteness of nonnegative integer flows with fixed net-flow vector. -/
instance NonnegFlow.instFinite [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) :
    Finite (NonnegFlow G a) :=
  Finite.of_injective (fun (F : NonnegFlow G a) (e : E) ↦
    (⟨F.edge e, Nat.lt_succ_of_le (F.edge_le_toNat_prefix_cut e)⟩ :
      Fin ((∑ j ∈ univ.filter (· ≤ G.src e), a j).toNat + 1)))
    fun _ _ h ↦ NonnegFlow.ext (funext fun e ↦ congrArg Fin.val (congrFun h e))

/-- Canonical `Fintype` instance on `NonnegFlow G a`. -/
noncomputable instance NonnegFlow.instFintype [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) :
    Fintype (NonnegFlow G a) := Fintype.ofFinite _

/-- A strictly positive integer flow on `G` with prescribed net-flow vector `a : Fin m → ℤ`. -/
@[ext] structure PosFlow [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) where
  /-- Positive integer flow on each edge. -/ edge : E → ℕ
  /-- Positivity of the flow on every edge. -/ edge_pos : ∀ e : E, 0 < edge e
  /-- Conservation of net flow at every vertex. -/
  balance : ∀ i : Fin m, G.intNetFlow (fun e ↦ (edge e : ℤ)) i = a i

/-- Shift bijection `PosFlow G a ≃ NonnegFlow G (a - G.netDegree)` via `w e ↦ w e - 1`. -/
def posFlowEquivNonnegFlow [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) :
    PosFlow G a ≃ NonnegFlow G (a - G.netDegree) where
  toFun F := ⟨fun e ↦ F.edge e - 1, fun i ↦ by
    rw [show (fun e ↦ ((F.edge e - 1 : ℕ) : ℤ)) = (fun e ↦ (F.edge e : ℤ)) - fun _ ↦ 1 from
        funext fun e ↦ by have := F.edge_pos e; simp only [Pi.sub_apply]; omega,
      G.intNetFlow_sub, F.balance i, G.intNetFlow_one, Pi.sub_apply]⟩
  invFun F := ⟨fun e ↦ F.edge e + 1, fun _ ↦ Nat.succ_pos _, fun i ↦ by
    rw [show (fun e ↦ ((F.edge e + 1 : ℕ) : ℤ)) = (fun e ↦ (F.edge e : ℤ)) + fun _ ↦ 1 from
        funext fun _ ↦ by simp, G.intNetFlow_add, F.balance i, G.intNetFlow_one, Pi.sub_apply]
    ring⟩
  left_inv F := by ext e; have := F.edge_pos e; dsimp; omega
  right_inv _ := by ext; rfl

@[simp, grind =] theorem posFlowEquivNonnegFlow_apply_edge [Fintype E] (G : OrderedDigraph m E)
    (a : Fin m → ℤ) (F : PosFlow G a) (e : E) :
    (posFlowEquivNonnegFlow G a F).edge e = F.edge e - 1 := rfl

@[simp, grind =] theorem posFlowEquivNonnegFlow_symm_apply_edge [Fintype E] (G : OrderedDigraph m E)
    (a : Fin m → ℤ) (F : NonnegFlow G (a - G.netDegree)) (e : E) :
    ((posFlowEquivNonnegFlow G a).symm F).edge e = F.edge e + 1 := rfl

/-- Finiteness of strictly positive integer flows with fixed net-flow vector. -/
instance PosFlow.instFinite [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) :
    Finite (PosFlow G a) := Finite.of_equiv _ (posFlowEquivNonnegFlow G a).symm

/-- Canonical `Fintype` instance on `PosFlow G a`. -/
noncomputable instance PosFlow.instFintype [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℤ) :
    Fintype (PosFlow G a) := Fintype.ofFinite _

/-- Sum of `Q : MvPolynomial E ℚ` over all nonnegative integer flows on `G` at net flow `a`. -/
noncomputable def weightedFlowSum [Fintype E] (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ)
    (a : Fin m → ℤ) : ℚ := ∑ F : NonnegFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q

theorem weightedFlowSum_def [Fintype E] (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ)
    (a : Fin m → ℤ) : weightedFlowSum G Q a =
      ∑ F : NonnegFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q := rfl

/-- Sum of `Q : MvPolynomial E ℚ` over all strictly positive flows on `G` at net flow `a`. -/
noncomputable def weightedPosFlowSum [Fintype E] (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ)
    (a : Fin m → ℤ) : ℚ := ∑ F : PosFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q

theorem weightedPosFlowSum_def [Fintype E] (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ)
    (a : Fin m → ℤ) : weightedPosFlowSum G Q a =
      ∑ F : PosFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q := rfl

private theorem eval_aeval_rat {σ τ : Type*} (v : τ → ℚ) (g : σ → MvPolynomial τ ℚ)
    (P : MvPolynomial σ ℚ) : MvPolynomial.eval v (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval v (g s)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) :
    (MvPolynomial.eval v).comp (MvPolynomial.aeval g).toRingHom = _) P

/-- Shifting variables by `+1` reduces positive-flow sums to nonnegative-flow sums. -/
theorem weightedPosFlowSum_eq_weightedFlowSum [Fintype E] (G : OrderedDigraph m E)
    (Q : MvPolynomial E ℚ) (a : Fin m → ℤ) : weightedPosFlowSum G Q a =
      weightedFlowSum G (MvPolynomial.aeval (fun e ↦ MvPolynomial.X e + 1) Q)
        (a - G.netDegree) := by
  refine Fintype.sum_equiv (posFlowEquivNonnegFlow G a) _ _ fun F ↦ ?_
  rw [eval_aeval_rat]; refine congrArg (MvPolynomial.eval · Q) (funext fun e ↦ ?_)
  simp only [map_add, MvPolynomial.eval_X, map_one, posFlowEquivNonnegFlow_apply_edge]
  exact_mod_cast (Nat.sub_add_cancel (F.edge_pos e)).symm
end NetFlows

/-! ### 2. Incidence Map, Cycle Space Rank, Connectivity, and Leaf-or-Cycle Dichotomy -/

section CycleRank
variable {m : ℕ} {E : Type*}

/-- The `ℚ`-linear vertex--edge incidence map sending `w : E → ℚ` to its net flow at each vertex. -/
def OrderedDigraph.incidenceMap [Fintype E] (G : OrderedDigraph m E) :
    (E → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun w i := (∑ e ∈ univ.filter (G.src · = i), w e) - (∑ e ∈ univ.filter (G.dst · = i), w e)
  map_add' _ _ := by ext; simp only [Pi.add_apply, sum_add_distrib]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; ring

@[simp, grind =] theorem OrderedDigraph.incidenceMap_apply [Fintype E] (G : OrderedDigraph m E)
    (w : E → ℚ) (i : Fin m) : G.incidenceMap w i =
      (∑ e ∈ univ.filter (G.src · = i), w e) - (∑ e ∈ univ.filter (G.dst · = i), w e) := rfl

/-- On integer edge weightings cast to `ℚ`, `G.incidenceMap` agrees with `G.intNetFlow`. -/
theorem OrderedDigraph.incidenceMap_intCast [Fintype E] (G : OrderedDigraph m E) (f : E → ℤ)
    (i : Fin m) : G.incidenceMap (fun e ↦ (f e : ℚ)) i = (G.intNetFlow f i : ℚ) := by
  simp [incidenceMap_apply, intNetFlow_def]

/-- First Betti number (cycle space rank) of `G`, equal to `dim_ℚ (ker G.incidenceMap)`. -/
noncomputable def OrderedDigraph.cycleRank [Fintype E] (G : OrderedDigraph m E) : ℕ :=
  Module.finrank ℚ (LinearMap.ker G.incidenceMap)

theorem OrderedDigraph.cycleRank_def [Fintype E] (G : OrderedDigraph m E) :
    G.cycleRank = Module.finrank ℚ (LinearMap.ker G.incidenceMap) := rfl

/-- Restrict an ordered directed multigraph `G` to edges satisfying a predicate `p`. -/
def OrderedDigraph.restrict (G : OrderedDigraph m E) (p : E → Prop) :
    OrderedDigraph m {e : E // p e} :=
  ⟨fun e ↦ G.src e.1, fun e ↦ G.dst e.1, fun e ↦ G.src_lt_dst e.1⟩

@[simp, grind =] theorem OrderedDigraph.restrict_src (G : OrderedDigraph m E) (p : E → Prop)
    (e : {e : E // p e}) : (G.restrict p).src e = G.src e.1 := rfl

@[simp, grind =] theorem OrderedDigraph.restrict_dst (G : OrderedDigraph m E) (p : E → Prop)
    (e : {e : E // p e}) : (G.restrict p).dst e = G.dst e.1 := rfl

private theorem sum_filter_extend_zero {R : Type*} [AddCommMonoid R] [Fintype E] (q p : E → Prop)
    [DecidablePred q] [DecidablePred p] (w : {e : E // p e} → R) :
    ∑ e ∈ univ.filter q, (if h : p e then w ⟨e, h⟩ else 0) =
      ∑ e ∈ univ.filter (fun e : {e : E // p e} ↦ q e.1), w e := by
  rw [(sum_filter_of_ne (p := p) fun e _ hne ↦ by by_contra hp; simp [hp] at hne).symm]
  exact sum_bij (fun e he ↦ ⟨e, (mem_filter.1 he).2⟩)
    (fun _ he ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 he).1).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ ⟨e.1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩, e.2⟩, rfl⟩)
    fun _ he ↦ by simp [(mem_filter.1 he).2]

private theorem intNetFlow_restrict_dite [Fintype E] (G : OrderedDigraph m E) (p : E → Prop)
    [DecidablePred p] (w : {e : E // p e} → ℤ) (i : Fin m) :
    G.intNetFlow (fun e ↦ if h : p e then w ⟨e, h⟩ else 0) i = (G.restrict p).intNetFlow w i :=
  congrArg₂ (· - ·) (sum_filter_extend_zero (G.src · = i) p w)
    (sum_filter_extend_zero (G.dst · = i) p w)

private def extendByZero (p : E → Prop) [DecidablePred p] : ({e : E // p e} → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun w e := if h : p e then w ⟨e, h⟩ else 0
  map_add' _ _ := by ext e; by_cases h : p e <;> simp [h]
  map_smul' _ _ := by ext e; by_cases h : p e <;> simp [h]

private theorem finrank_map_extendByZero (p : E → Prop) [DecidablePred p]
    (K : Submodule ℚ ({e : E // p e} → ℚ)) :
    Module.finrank ℚ (K.map (extendByZero p)) = Module.finrank ℚ K := by
  have hinj : Function.Injective (extendByZero p) := fun _ _ h ↦ by
    ext ⟨e, he⟩; simpa [extendByZero, he] using congrFun h e
  rw [show K.map (extendByZero p) = LinearMap.range ((extendByZero p).comp K.subtype) by
    rw [LinearMap.range_comp, Submodule.range_subtype]]
  exact LinearMap.finrank_range_of_inj (hinj.comp Subtype.val_injective)

private theorem incidenceMap_extendByZero [Fintype E] (G : OrderedDigraph m E) (p : E → Prop)
    [DecidablePred p] (w : {e : E // p e} → ℚ) :
    G.incidenceMap (extendByZero p w) = (G.restrict p).incidenceMap w :=
  funext fun i ↦ congrArg₂ (· - ·) (sum_filter_extend_zero (G.src · = i) p w)
    (sum_filter_extend_zero (G.dst · = i) p w)

/-- Deleting edges cannot increase the cycle space rank. -/
theorem OrderedDigraph.cycleRank_restrict_le [Fintype E] (G : OrderedDigraph m E) (p : E → Prop)
    [DecidablePred p] : (G.restrict p).cycleRank ≤ G.cycleRank := by
  rw [cycleRank_def, cycleRank_def, ← finrank_map_extendByZero p]
  exact Submodule.finrank_mono fun _ ⟨w, hw, hrfl⟩ ↦ by
    rw [← hrfl, LinearMap.mem_ker, incidenceMap_extendByZero]; exact hw

/-- Deleting an edge carrying nonzero flow in an integer circulation strictly lowers `cycleRank`. -/
theorem OrderedDigraph.cycleRank_restrict_lt [Fintype E] (G : OrderedDigraph m E) (p : E → Prop)
    [DecidablePred p] (χ : E → ℤ) (hχ : ∀ i, G.intNetFlow χ i = 0) (e₀ : E) (he₀ : ¬ p e₀)
    (hχ0 : χ e₀ ≠ 0) : (G.restrict p).cycleRank < G.cycleRank := by
  rw [cycleRank_def, cycleRank_def, ← finrank_map_extendByZero p]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun heq ↦ ?_)
  · rintro _ ⟨w, hw, rfl⟩; rw [LinearMap.mem_ker, incidenceMap_extendByZero]; exact hw
  · have hv : (fun e ↦ (χ e : ℚ)) ∈ LinearMap.ker G.incidenceMap := by
      rw [LinearMap.mem_ker]; ext i; rw [G.incidenceMap_intCast, hχ i]; simp
    rw [← heq] at hv; rcases hv with ⟨w, _, hw⟩
    have h0 : (if h : p e₀ then w ⟨e₀, h⟩ else 0) = (χ e₀ : ℚ) := congrFun hw e₀
    simp only [he₀, dite_false] at h0; exact hχ0 (Int.cast_eq_zero.1 h0.symm)

/-- Undirected adjacency relation on `Fin m` induced by the edges of `G`. -/
def OrderedDigraph.UndirAdj (G : OrderedDigraph m E) (u v : Fin m) : Prop :=
  ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

theorem OrderedDigraph.undirAdj_def (G : OrderedDigraph m E) (u v : Fin m) :
    G.UndirAdj u v = ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := rfl

/-- Symmetry of undirected adjacency. -/
theorem OrderedDigraph.UndirAdj.symm {G : OrderedDigraph m E} {u v : Fin m} (h : G.UndirAdj u v) :
    G.UndirAdj v u := let ⟨e, he⟩ := h; ⟨e, he.symm⟩

/-- Undirected connected-component equivalence relation on `Fin m`. -/
def OrderedDigraph.SameComp (G : OrderedDigraph m E) (u v : Fin m) : Prop :=
  Relation.ReflTransGen G.UndirAdj u v

theorem OrderedDigraph.sameComp_def (G : OrderedDigraph m E) (u v : Fin m) :
    G.SameComp u v = Relation.ReflTransGen G.UndirAdj u v := rfl

/-- Reflexivity of `OrderedDigraph.SameComp`. -/
theorem OrderedDigraph.sameComp_refl (G : OrderedDigraph m E) (u : Fin m) : G.SameComp u u :=
  Relation.ReflTransGen.refl

/-- Symmetry of `OrderedDigraph.SameComp`. -/
theorem OrderedDigraph.SameComp.symm {G : OrderedDigraph m E} {u v : Fin m} (h : G.SameComp u v) :
    G.SameComp v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Transitivity of `OrderedDigraph.SameComp`. -/
theorem OrderedDigraph.SameComp.trans {G : OrderedDigraph m E} {u v w : Fin m} (h1 : G.SameComp u v)
    (h2 : G.SameComp v w) : G.SameComp u w := Relation.ReflTransGen.trans h1 h2

/-- Setoid of undirected connected components of `G` on `Fin m`. -/
def OrderedDigraph.compSetoid (G : OrderedDigraph m E) : Setoid (Fin m) :=
  ⟨G.SameComp, G.sameComp_refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Number of undirected connected components of `G` on `Fin m`. -/
noncomputable def OrderedDigraph.numComponents (G : OrderedDigraph m E) : ℕ :=
  Nat.card (Quotient G.compSetoid)

theorem OrderedDigraph.numComponents_def (G : OrderedDigraph m E) :
    G.numComponents = Nat.card (Quotient G.compSetoid) := rfl

private def incidenceMatrix (G : OrderedDigraph m E) : Matrix (Fin m) E ℚ :=
  Matrix.of fun i e ↦ (if G.src e = i then (1 : ℚ) else 0) - (if G.dst e = i then 1 else 0)

private theorem incidenceMatrix_transpose_mulVecLin (G : OrderedDigraph m E) (φ : Fin m → ℚ)
    (e : E) : (incidenceMatrix G)ᵀ.mulVecLin φ e = φ (G.src e) - φ (G.dst e) := by
  change (∑ i : Fin m, ((if G.src e = i then (1 : ℚ) else 0) -
    (if G.dst e = i then 1 else 0)) * φ i) = _; simp [sub_mul, sum_sub_distrib]

/-- Euler--Poincare rank-nullity identity `b₁(G) + m = |E| + c(G)`. -/
theorem OrderedDigraph.cycleRank_add_vertex_card [Fintype E] (G : OrderedDigraph m E) :
    G.cycleRank + m = Fintype.card E + G.numComponents := by
  classical
  let M := incidenceMatrix G
  have hM : M.mulVecLin = G.incidenceMap := LinearMap.ext fun w ↦ funext fun i ↦ by
    simp [M, incidenceMatrix, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, sum_filter]
  have h1 : M.rank + G.cycleRank = Fintype.card E := by
    rw [Matrix.rank, hM, cycleRank_def]
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker G.incidenceMap
  have h2 : Mᵀ.rank + Module.finrank ℚ (LinearMap.ker Mᵀ.mulVecLin) = m := by
    rw [Matrix.rank]
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  let _ : Fintype (Quotient G.compSetoid) := Fintype.ofFinite _
  let equivKer : (Quotient G.compSetoid → ℚ) ≃ₗ[ℚ] LinearMap.ker Mᵀ.mulVecLin :=
    { toFun := fun ψ ↦ ⟨fun v ↦ ψ ⟦v⟧, by
        rw [LinearMap.mem_ker]; ext e; change (incidenceMatrix G)ᵀ.mulVecLin _ e = 0
        rw [incidenceMatrix_transpose_mulVecLin,
          Quotient.sound (Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩), sub_self]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨φ, hφ⟩ ↦ Quotient.lift φ fun u v huv ↦ by
        induction huv with
        | refl => rfl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          · have he : (incidenceMatrix G)ᵀ.mulVecLin φ e = 0 := congrFun hφ e
            rw [incidenceMatrix_transpose_mulVecLin] at he
            first | exact ih.trans (sub_eq_zero.1 he) | exact ih.trans (sub_eq_zero.1 he).symm
      left_inv := fun ψ ↦ by ext q; refine Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  rw [← equivKer.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    ← numComponents_def] at h2
  have := Matrix.rank_transpose M; omega

/-- For an undirected-connected ordered digraph on `m > 0` vertices, `b₁(G) + m = |E| + 1`. -/
theorem OrderedDigraph.cycleRank_of_connected [Fintype E] (G : OrderedDigraph m E) (hm : 0 < m)
    (hconn : ∀ u v : Fin m, G.SameComp u v) : G.cycleRank + m = Fintype.card E + 1 := by
  let _ : Unique (Quotient G.compSetoid) :=
    ⟨⟨⟦⟨0, hm⟩⟧⟩, fun q ↦ Quotient.inductionOn q fun v ↦ Quotient.sound (hconn v ⟨0, hm⟩)⟩
  rw [← (by rw [numComponents_def]; exact Nat.card_unique : G.numComponents = 1)]
  exact G.cycleRank_add_vertex_card

private theorem sum_filter_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (e₀ : α) (c : ℤ)
    (P : α → Prop) [DecidablePred P] :
    (∑ e ∈ univ.filter P, if e = e₀ then c else 0) = if P e₀ then c else 0 := by
  by_cases hP : P e₀
  · simp only [hP, ite_true]
    exact (sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne])
      fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, hP⟩) h).trans (by simp)
  · simp only [hP, ite_false]
    exact sum_eq_zero fun e he ↦ by simp [show e ≠ e₀ from fun h ↦ hP (h ▸ (mem_filter.1 he).2)]

/-- Forest--cycle dichotomy: if `Nonempty E`, either `G` has a leaf vertex incident to a unique
edge, or `G` admits a `{-1, 0, 1}`-valued circulation `χ` taking both `+1` and `-1`. -/
theorem OrderedDigraph.exists_leaf_or_cycle [Fintype E] (G : OrderedDigraph m E) [Nonempty E] :
    (∃ v : Fin m, ∃! e : E, G.src e = v ∨ G.dst e = v) ∨
      ∃ χ : E → ℤ, (∀ e, χ e = -1 ∨ χ e = 0 ∨ χ e = 1) ∧
        (∀ i, G.intNetFlow χ i = 0) ∧ (∃ e, χ e = 1) ∧ (∃ e, χ e = -1) := by
  classical
  by_cases hleaf : ∃ v : Fin m, ∃! e : E, G.src e = v ∨ G.dst e = v
  · exact Or.inl hleaf
  right
  have hdeg2 (v : Fin m) (e : E) (hinc : G.src e = v ∨ G.dst e = v) :
      ∃ e' : E, e' ≠ e ∧ (G.src e' = v ∨ G.dst e' = v) := by
    by_contra hnone; push Not at hnone
    exact hleaf ⟨v, e, hinc, fun e' h' ↦
      by_contra fun hne ↦ h'.elim (hnone e' hne).1 (hnone e' hne).2⟩
  let otherEnd (v : Fin m) (e : E) : Fin m := if G.src e = v then G.dst e else G.src e
  have hother (v : Fin m) (e : E) (h : G.src e = v ∨ G.dst e = v) :
      G.src e = otherEnd v e ∨ G.dst e = otherEnd v e :=
    h.elim (fun hs ↦ Or.inr (by simp [otherEnd, hs]))
      fun hd ↦ Or.inl (by simp [otherEnd, ne_of_lt (hd ▸ G.src_lt_dst e)])
  let walk : ℕ → {p : Fin m × E // G.src p.2 = p.1 ∨ G.dst p.2 = p.1} :=
    Nat.rec ⟨(G.src (Classical.arbitrary E), Classical.arbitrary E), Or.inl rfl⟩ fun _ prev ↦
      let ex := hdeg2 (otherEnd prev.1.1 prev.1.2) prev.1.2 (hother prev.1.1 prev.1.2 prev.2)
      ⟨(otherEnd prev.1.1 prev.1.2, ex.choose), ex.choose_spec.2⟩
  let V (k : ℕ) := (walk k).1.1; let Ed (k : ℕ) := (walk k).1.2
  have hV_succ (k : ℕ) : V (k + 1) = otherEnd (V k) (Ed k) := rfl
  have hEd_ne (k : ℕ) : Ed (k + 1) ≠ Ed k :=
    (hdeg2 (otherEnd (V k) (Ed k)) (Ed k) (hother (V k) (Ed k) (walk k).2)).choose_spec.1
  have hEd_ends (k : ℕ) : (G.src (Ed k) = V k ∧ G.dst (Ed k) = V (k + 1)) ∨
      (G.dst (Ed k) = V k ∧ G.src (Ed k) = V (k + 1)) := by
    have hwk : G.src (Ed k) = V k ∨ G.dst (Ed k) = V k := (walk k).2
    rw [hV_succ k]; exact hwk.elim (fun hs ↦ Or.inl ⟨hs, by simp [otherEnd, hs]⟩)
      fun hd ↦ Or.inr ⟨hd, by simp [otherEnd, ne_of_lt (hd ▸ G.src_lt_dst (Ed k))]⟩
  have hexRep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, V a = V (a + d) := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (m + 1) ↦ V i.val) (by simp)
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun h ↦ ⟨j.val - i.val, Nat.sub_pos_of_lt h, i.val,
        by simpa [Nat.add_sub_of_le h.le] using heq⟩)
      (fun h ↦ ⟨i.val - j.val, Nat.sub_pos_of_lt h, j.val,
        by simpa [Nat.add_sub_of_le h.le] using heq.symm⟩)
  set d := Nat.find hexRep
  obtain ⟨hd_pos, a, hVa⟩ : 0 < d ∧ ∃ a : ℕ, V a = V (a + d) := Nat.find_spec hexRep
  have hV_inj (i j : ℕ) (_ : a ≤ i) (hij : i < j) (_ : j < a + d) (heq : V i = V j) : False :=
    Nat.find_min hexRep (m := j - i) (by omega)
      ⟨by omega, i, by simpa [Nat.add_sub_of_le hij.le] using heq⟩
  have hEd_inj (r s : ℕ) (hrs : r < s) (hsd : s < d) : Ed (a + r) ≠ Ed (a + s) := fun heq ↦ by
    have hpair : (V (a + r) = V (a + s) ∧ V (a + r + 1) = V (a + s + 1)) ∨
        (V (a + r) = V (a + s + 1) ∧ V (a + r + 1) = V (a + s)) := by
      rcases hEd_ends (a + r) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hEd_ends (a + s) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.symm.trans (heq ▸ h3), h2.symm.trans (heq ▸ h4)⟩
      · exact Or.inr ⟨h1.symm.trans (heq ▸ h4), h2.symm.trans (heq ▸ h3)⟩
      · exact Or.inr ⟨h1.symm.trans (heq ▸ h4), h2.symm.trans (heq ▸ h3)⟩
      · exact Or.inl ⟨h1.symm.trans (heq ▸ h3), h2.symm.trans (heq ▸ h4)⟩
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hV_inj (a + r) (a + s) (by omega) (by omega) (by omega) h1
    · have hs1 : a + s + 1 = a + d := by
        by_contra; exact hV_inj (a + r) (a + s + 1) (by omega) (by omega) (by omega) h1
      have hr0 : r = 0 := by
        by_contra; exact hV_inj a (a + r) le_rfl (by omega) (by omega) (hVa.trans (hs1 ▸ h1.symm))
      have hrs1 : r + 1 = s := by
        by_contra hne; exact (lt_or_gt_of_ne hne).elim
          (fun _ ↦ hV_inj (a + r + 1) (a + s) (by omega) (by omega) (by omega) h2) fun _ ↦ by omega
      exact hEd_ne (a + r) (by simpa [hrs1, Nat.add_assoc] using heq.symm)
  let stepVec (r : ℕ) (e : E) : ℤ :=
    if e = Ed (a + r) then (if G.src (Ed (a + r)) = V (a + r) then 1 else -1) else 0
  let χ (e : E) : ℤ := ∑ r ∈ range d, stepVec r e
  have hχ_at (r₀ : ℕ) (hr₀ : r₀ ∈ range d) : χ (Ed (a + r₀)) = stepVec r₀ (Ed (a + r₀)) :=
    sum_eq_single r₀ (fun r hr hne ↦ by
      simp [stepVec, (lt_or_gt_of_ne hne).elim (fun h ↦ (hEd_inj r r₀ h (mem_range.1 hr₀)).symm)
        (fun h ↦ hEd_inj r₀ r h (mem_range.1 hr))]) fun h ↦ absurd hr₀ h
  have hχ_vals (e : E) : χ e = -1 ∨ χ e = 0 ∨ χ e = 1 := by
    by_cases hex : ∃ r ∈ range d, e = Ed (a + r)
    · rcases hex with ⟨r₀, hr₀, rfl⟩; rw [hχ_at r₀ hr₀]
      by_cases hs : G.src (Ed (a + r₀)) = V (a + r₀) <;> simp [stepVec, hs]
    · right; left; push Not at hex; exact sum_eq_zero fun r hr ↦ by simp [stepVec, hex r hr]
  have hχ_flow (v : Fin m) : G.intNetFlow χ v = 0 := by
    have hstep (r : ℕ) : G.intNetFlow (stepVec r) v =
        (if V (a + r) = v then (1 : ℤ) else 0) - (if V (a + (r + 1)) = v then 1 else 0) := by
      rw [OrderedDigraph.intNetFlow_def, sum_filter_ite_eq, sum_filter_ite_eq, ← Nat.add_assoc]
      rcases hEd_ends (a + r) with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · simp only [hs, hd, ite_true]
      · rw [show (if G.src (Ed (a + r)) = V (a + r) then (1 : ℤ) else -1) = -1 by
          simp [ne_of_lt (hd ▸ G.src_lt_dst (Ed (a + r)))], hs, hd]
        by_cases h1 : V (a + r + 1) = v <;> by_cases h2 : V (a + r) = v <;> simp [h1, h2]
    have hlin : G.intNetFlow χ v = ∑ r ∈ range d, G.intNetFlow (stepVec r) v := by
      simp only [OrderedDigraph.intNetFlow_def, χ, sum_sub_distrib]
      rw [sum_comm, sum_comm (s := univ.filter (G.dst · = v))]
    rw [hlin, sum_congr rfl fun r _ ↦ hstep r,
      sum_range_sub' (fun r ↦ (if V (a + r) = v then (1 : ℤ) else 0)) d]; simp [hVa]
  have hχ_ea : χ (Ed (a + 0)) ≠ 0 := by
    rw [hχ_at 0 (mem_range.2 hd_pos)]; dsimp only [stepVec]
    rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    by_cases hs : G.src (Ed a) = V a <;> simp [hs]
  let act := univ.filter fun v ↦ ∃ e : E, χ e ≠ 0 ∧ (G.src e = v ∨ G.dst e = v)
  have hact : act.Nonempty :=
    ⟨G.src (Ed (a + 0)), mem_filter.2 ⟨mem_univ _, Ed (a + 0), hχ_ea, Or.inl rfl⟩⟩
  let vmin := act.min' hact
  have hdst0 (e : E) (hd : G.dst e = vmin) : χ e = 0 := by
    by_contra hne; have hlt : G.src e < vmin := hd ▸ G.src_lt_dst e
    exact not_lt_of_ge (min'_le act _ (mem_filter.2 ⟨mem_univ _, e, hne, Or.inl rfl⟩)) hlt
  have hsrc_sum : ∑ e ∈ univ.filter (G.src · = vmin), χ e = 0 := by
    have h0 := hχ_flow vmin; rw [OrderedDigraph.intNetFlow_def] at h0
    have := sum_eq_zero (s := univ.filter (G.dst · = vmin)) (f := χ)
      fun e he ↦ hdst0 e (mem_filter.1 he).2; omega
  obtain ⟨eMin, heMin_ne, heMin_inc⟩ := (mem_filter.1 (min'_mem act hact)).2
  have heMin_src : eMin ∈ univ.filter (G.src · = vmin) :=
    mem_filter.2 ⟨mem_univ _, heMin_inc.resolve_right fun hd ↦ heMin_ne (hdst0 eMin hd)⟩
  have hsgn (s : ℤ) (hs : s = 1 ∨ s = -1) : ∃ e, χ e = s := by
    by_contra hno; push Not at hno
    have hpos : 0 < ∑ e ∈ univ.filter (G.src · = vmin), (-s) * χ e := sum_pos'
      (fun e _ ↦ by
        rcases hs with rfl | rfl <;> rcases hχ_vals e with h | h | h <;>
          first | omega | exact absurd h (hno e))
      ⟨eMin, heMin_src, by
        rcases hs with rfl | rfl <;> rcases hχ_vals eMin with h | h | h <;>
          first | omega | exact absurd h (hno eMin)⟩
    rw [← mul_sum, hsrc_sum, mul_zero] at hpos; omega
  exact ⟨χ, hχ_vals, hχ_flow, hsgn 1 (Or.inl rfl), hsgn (-1) (Or.inr rfl)⟩
end CycleRank

/-! ### 3. Polynomial Degree Bounds and Discrete Antiderivatives Along a Cycle -/

section DiscreteAntideriv

private theorem totalDegree_aeval_le {σ τ : Type*} (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ x, (f x).totalDegree ≤ 1) (p : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  change (MvPolynomial.C (p.coeff s)).totalDegree + _ ≤ _
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans ((sum_le_sum fun x _ ↦
    (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (hf x)).trans (Nat.mul_one _).le)).trans
    (MvPolynomial.le_totalDegree hs))

private theorem exists_poly_diff_eq_X_pow (d : ℕ) :
    ∃ B : Polynomial ℚ, B.natDegree ≤ d + 1 ∧ B - B.comp (Polynomial.X - 1) = Polynomial.X ^ d := by
  refine ⟨Polynomial.C (((d + 1 : ℚ))⁻¹) * (Polynomial.bernoulli (d + 1)).comp (Polynomial.X + 1),
    ?_, ?_⟩
  · refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_C, zero_add]
    have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    refine Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hX1).trans ?_)
    rw [mul_one, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [Polynomial.coeff_bernoulli]; simp [show ¬ k ≤ d + 1 by omega]
  · have h1 := Polynomial.bernoulli_comp_one_add_X (d + 1)
    rw [nsmul_eq_mul, Nat.add_sub_cancel, ← Polynomial.C_eq_natCast] at h1
    have hcomp : ((Polynomial.bernoulli (d + 1)).comp (Polynomial.X + 1)).comp (Polynomial.X - 1) =
        Polynomial.bernoulli (d + 1) := by rw [Polynomial.comp_assoc]; simp
    have hne : (d + 1 : ℚ) ≠ 0 := by positivity
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hcomp, add_comm Polynomial.X 1, h1,
      add_sub_cancel_left, ← mul_assoc, ← map_mul, Nat.cast_add_one, inv_mul_cancel₀ hne,
      map_one, one_mul]

/-- Discrete antiderivative along `χ : E → ℤ` with `χ e₀ = 1` increasing total degree by `≤ 1`. -/
theorem exists_discreteAntideriv_along_cycle {E : Type*} (χ : E → ℤ) (e₀ : E) (hχ0 : χ e₀ = 1)
    (Q : MvPolynomial E ℚ) : ∃ R : MvPolynomial E ℚ, R.totalDegree ≤ Q.totalDegree + 1 ∧
      ∀ w : E → ℚ, MvPolynomial.eval w R - MvPolynomial.eval (fun e ↦ w e - (χ e : ℚ)) R =
        MvPolynomial.eval w Q := by
  classical
  let f₁ (e : E) : MvPolynomial E ℚ := if e = e₀ then MvPolynomial.X e₀
    else MvPolynomial.X e + MvPolynomial.C (χ e : ℚ) * MvPolynomial.X e₀
  let f₂ (e : E) : MvPolynomial E ℚ := if e = e₀ then MvPolynomial.X e₀
    else MvPolynomial.X e - MvPolynomial.C (χ e : ℚ) * MvPolynomial.X e₀
  have hf_deg (sgn : ℚ) (e : E) :
      (if e = e₀ then MvPolynomial.X e₀
       else MvPolynomial.X e + MvPolynomial.C (sgn * (χ e : ℚ)) * MvPolynomial.X e₀).totalDegree
        ≤ 1 := by
    by_cases he : e = e₀
    · simp [he]
    · simp only [he, ite_false]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C]; simp
  have hf₁ (e : E) : (f₁ e).totalDegree ≤ 1 := by simpa [f₁] using hf_deg 1 e
  have hf₂ (e : E) : (f₂ e).totalDegree ≤ 1 := by
    simpa [f₂, sub_eq_add_neg, neg_mul, map_neg] using hf_deg (-1) e
  let Q₁ := MvPolynomial.aeval f₁ Q; let Bpoly (d : ℕ) := (exists_poly_diff_eq_X_pow d).choose
  let term (s : E →₀ ℕ) : MvPolynomial E ℚ := MvPolynomial.C (Q₁.coeff s) *
    Polynomial.aeval (MvPolynomial.X e₀ : MvPolynomial E ℚ) (Bpoly (s e₀)) *
    ∏ e ∈ s.support.erase e₀, (MvPolynomial.X e) ^ (s e)
  let R₁ := ∑ s ∈ Q₁.support, term s
  have hBdeg (d : ℕ) :
      (Polynomial.aeval (MvPolynomial.X e₀ : MvPolynomial E ℚ) (Bpoly d)).totalDegree ≤ d + 1 := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (Bpoly d), map_sum]
    refine (MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_).trans
      (exists_poly_diff_eq_X_pow d).choose_spec.1
    simp only [mem_range] at hk; rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (MvPolynomial.C ((Bpoly d).coeff k) * (MvPolynomial.X e₀) ^ k).totalDegree ≤
      (Bpoly d).natDegree
    have := MvPolynomial.totalDegree_mul (MvPolynomial.C ((Bpoly d).coeff k))
      ((MvPolynomial.X e₀ : MvPolynomial E ℚ) ^ k)
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow] at this; omega
  have hR₁_deg : R₁.totalDegree ≤ Q₁.totalDegree + 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    have hmul : (term s).totalDegree ≤
        (Polynomial.aeval (MvPolynomial.X e₀ : MvPolynomial E ℚ) (Bpoly (s e₀))).totalDegree +
        ∑ e ∈ s.support.erase e₀, s e := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Q₁.coeff s))
        (Polynomial.aeval (MvPolynomial.X e₀ : MvPolynomial E ℚ) (Bpoly (s e₀)))
      rw [MvPolynomial.totalDegree_C, zero_add] at h1
      exact Nat.add_le_add h1 ((MvPolynomial.totalDegree_finsetProd _ _).trans
        (le_of_eq (sum_congr rfl fun _ _ ↦ MvPolynomial.totalDegree_X_pow _ _)))
    have hB := hBdeg (s e₀)
    have h4 : ∑ e ∈ s.support, s e ≤ Q₁.totalDegree := MvPolynomial.le_totalDegree hs
    have h3 : s e₀ + ∑ e ∈ s.support.erase e₀, s e = ∑ e ∈ s.support, s e :=
      if hm : e₀ ∈ s.support then add_sum_erase _ _ hm
      else by rw [Finsupp.notMem_support_iff.1 hm, zero_add, erase_eq_of_notMem hm]
    exact hmul.trans (by omega)
  have hR₁_diff (u : E → ℚ) :
      MvPolynomial.eval u R₁ - MvPolynomial.eval (Function.update u e₀ (u e₀ - 1)) R₁ =
        MvPolynomial.eval u Q₁ := by
    rw [map_sum, map_sum, ← sum_sub_distrib]; conv_rhs => rw [MvPolynomial.as_sum Q₁, map_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have hBeval : (Bpoly (s e₀)).eval (u e₀) - (Bpoly (s e₀)).eval (u e₀ - 1) =
        (u e₀) ^ (s e₀) := by
      simpa [Bpoly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_pow] using
        congrArg (Polynomial.eval (u e₀)) (exists_poly_diff_eq_X_pow (s e₀)).choose_spec.2
    have hprod : ∏ e ∈ s.support.erase e₀, (Function.update u e₀ (u e₀ - 1) e) ^ (s e) =
        ∏ e ∈ s.support.erase e₀, (u e) ^ (s e) :=
      prod_congr rfl fun e he ↦ by rw [Function.update_of_ne (ne_of_mem_erase he)]
    have hmon : MvPolynomial.eval u (MvPolynomial.monomial s (Q₁.coeff s)) =
        Q₁.coeff s * (u e₀) ^ (s e₀) * ∏ e ∈ s.support.erase e₀, (u e) ^ (s e) := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      by_cases hm : e₀ ∈ s.support
      · rw [← mul_prod_erase _ _ hm]; ring
      · rw [Finsupp.notMem_support_iff.1 hm, pow_zero, mul_one, erase_eq_of_notMem hm]
    have haev (v : E → ℚ) : MvPolynomial.eval v
        (Polynomial.aeval (MvPolynomial.X e₀ : MvPolynomial E ℚ) (Bpoly (s e₀))) =
          (Bpoly (s e₀)).eval (v e₀) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
        Polynomial.eval_eq_sum_range]
      exact sum_congr rfl fun _ _ ↦ by simp [map_mul, map_pow]
    simp only [term, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hprod, hmon]
    rw [haev u, haev (Function.update u e₀ (u e₀ - 1)), Function.update_self, ← sub_mul,
      ← mul_sub, hBeval]
  refine ⟨MvPolynomial.aeval f₂ R₁, (totalDegree_aeval_le f₂ hf₂ R₁).trans
    (hR₁_deg.trans (Nat.add_le_add_right (totalDegree_aeval_le f₁ hf₁ Q) 1)), fun w ↦ ?_⟩
  let u (e : E) : ℚ := if e = e₀ then w e₀ else w e - (χ e : ℚ) * w e₀
  rw [eval_aeval_rat w f₂ R₁, eval_aeval_rat _ f₂ R₁,
    show (fun e ↦ MvPolynomial.eval w (f₂ e)) = u from
      funext fun e ↦ by by_cases he : e = e₀ <;> simp [f₂, u, he],
    show (fun e ↦ MvPolynomial.eval (fun e' ↦ w e' - (χ e' : ℚ)) (f₂ e)) =
        Function.update u e₀ (u e₀ - 1) from funext fun e ↦ by
      rcases eq_or_ne e e₀ with rfl | he
      · simp [f₂, u, hχ0]
      · simp only [f₂, u, he, ite_false, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Function.update_of_ne he, hχ0, Int.cast_one]; ring,
    hR₁_diff u, eval_aeval_rat u f₁ Q,
    show (fun e ↦ MvPolynomial.eval u (f₁ e)) = w from funext fun e ↦ by
      rcases eq_or_ne e e₀ with rfl | he
      · simp [f₁, u]
      · simp only [f₁, u, he, ite_false, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          ite_true]; ring]
end DiscreteAntideriv

/-! ### 4. Cycle Telescoping, Inclusion-Exclusion, and Sturmfels Piecewise Polynomiality -/

section PiecewisePoly
universe u

private def leafSgn {m : ℕ} {E : Type*} (G : OrderedDigraph m E) (v₀ : Fin m) (e₀ : E) : ℤ :=
  if G.src e₀ = v₀ then 1 else -1

private def leafOther {m : ℕ} {E : Type*} (G : OrderedDigraph m E) (v₀ : Fin m) (e₀ : E) : Fin m :=
  if G.src e₀ = v₀ then G.dst e₀ else G.src e₀

private theorem leaf_shift_sameCutSigns {m : ℕ} {v₀ u₀ : Fin m} (hu₀_ne : u₀ ≠ v₀)
    {a a₀ : Fin m → ℤ} (ha : SameCutSigns a a₀) :
    SameCutSigns (fun v ↦ if v = v₀ then 0 else if v = u₀ then a v + a v₀ else a v)
      (fun v ↦ if v = v₀ then 0 else if v = u₀ then a₀ v + a₀ v₀ else a₀ v) := fun S ↦ by
  let sh (b : Fin m → ℤ) (v : Fin m) : ℤ :=
    if v = v₀ then 0 else if v = u₀ then b v + b v₀ else b v
  have hcut : ∃ S' : Finset (Fin m), ∀ b : Fin m → ℤ,
      cutFunctional S (sh b) = cutFunctional S' b := by
    by_cases hv : v₀ ∈ S <;> by_cases hu : u₀ ∈ S
    · refine ⟨S, fun b ↦ ?_⟩; simp only [cutFunctional_def]
      have hu' : u₀ ∈ S.erase v₀ := mem_erase.2 ⟨hu₀_ne, hu⟩
      rw [← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv,
        ← add_sum_erase _ _ hu', ← add_sum_erase _ _ hu']
      have := sum_congr (s₁ := (S.erase v₀).erase u₀) rfl fun x hx ↦
        (by simp [sh, ne_of_mem_erase (mem_of_mem_erase hx), ne_of_mem_erase hx] : sh b x = b x)
      simp only [sh, ite_true, hu₀_ne, ite_false] at this ⊢; linarith
    · refine ⟨S.erase v₀, fun b ↦ ?_⟩
      simp only [cutFunctional_def, ← add_sum_erase _ _ hv, sh, ite_true, zero_add]
      exact sum_congr rfl fun x hx ↦ by
        simp [ne_of_mem_erase hx, show x ≠ u₀ from fun h ↦ hu (h ▸ mem_of_mem_erase hx)]
    · refine ⟨insert v₀ S, fun b ↦ ?_⟩
      simp only [cutFunctional_def, sum_insert hv, ← add_sum_erase _ _ hu]
      have := sum_congr (s₁ := S.erase u₀) rfl fun x hx ↦ (by
        simp [sh, show x ≠ v₀ from fun h ↦ hv (h ▸ mem_of_mem_erase hx), ne_of_mem_erase hx] :
          sh b x = b x)
      simp only [sh, hu₀_ne, ite_false, ite_true] at this ⊢; linarith
    · exact ⟨S, fun b ↦ sum_congr rfl fun x hx ↦ by
        simp [sh, show x ≠ v₀ from fun h ↦ hv (h ▸ hx), show x ≠ u₀ from fun h ↦ hu (h ▸ hx)]⟩
  obtain ⟨S', hS'⟩ := hcut; change (_ ∧ _); rw [hS' a, hS' a₀]; exact ha S'

private theorem leaf_netFlow_split {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (G : OrderedDigraph m E) {v₀ : Fin m} {e₀ : E} (he₀_inc : G.src e₀ = v₀ ∨ G.dst e₀ = v₀)
    (he₀_uniq : ∀ e : E, (G.src e = v₀ ∨ G.dst e = v₀) → e = e₀) (f : E → ℤ) :
    G.intNetFlow f v₀ = leafSgn G v₀ e₀ * f e₀ ∧ ∀ v : Fin m,
      G.intNetFlow f v = (G.restrict (· ≠ e₀)).intNetFlow (fun e ↦ f e.1) v +
        (if v = v₀ then leafSgn G v₀ e₀ * f e₀
         else if v = leafOther G v₀ e₀ then -(leafSgn G v₀ e₀ * f e₀) else 0) := by
  have hu₀_ne : leafOther G v₀ e₀ ≠ v₀ := he₀_inc.elim
    (fun hs ↦ by simp only [leafOther, hs, ite_true]; exact ne_of_gt (hs ▸ G.src_lt_dst e₀))
    fun hd ↦ by simp [leafOther, ne_of_lt (hd ▸ G.src_lt_dst e₀)]
  have hall (v : Fin m) : G.intNetFlow f v = (G.restrict (· ≠ e₀)).intNetFlow (fun e ↦ f e.1) v +
      (if v = v₀ then leafSgn G v₀ e₀ * f e₀
       else if v = leafOther G v₀ e₀ then -(leafSgn G v₀ e₀ * f e₀) else 0) := by
    conv_lhs => rw [show f = (fun e ↦ if e ≠ e₀ then f e else 0) +
      (fun e ↦ if e = e₀ then f e₀ else 0) from funext fun e ↦ by by_cases h : e = e₀ <;> simp [h]]
    rw [G.intNetFlow_add]
    refine congrArg₂ (· + ·) (intNetFlow_restrict_dite G (· ≠ e₀) (fun e ↦ f e.1) v) ?_
    rw [OrderedDigraph.intNetFlow_def, sum_filter_ite_eq, sum_filter_ite_eq]
    have hcase (u : Fin m) (hu : u ≠ v₀) (c : ℤ) :
        (if v₀ = v then c else 0) - (if u = v then c else 0) =
          if v = v₀ then c else if v = u then -c else 0 := by
      by_cases hv : v = v₀
      · rw [hv]; simp [hu]
      · by_cases hvu : v = u
        · rw [hvu]; simp [hu, Ne.symm hu]
        · simp [hv, hvu, Ne.symm hv, Ne.symm hvu]
    rcases he₀_inc with hs | hd
    · rw [hs, ← (by simp [leafOther, hs] : leafOther G v₀ e₀ = G.dst e₀),
        show leafSgn G v₀ e₀ = 1 by simp [leafSgn, hs], one_mul]
      exact hcase _ hu₀_ne (f e₀)
    · have hs : G.src e₀ ≠ v₀ := ne_of_lt (hd ▸ G.src_lt_dst e₀)
      rw [hd, ← (by simp [leafOther, hs] : leafOther G v₀ e₀ = G.src e₀),
        show leafSgn G v₀ e₀ = -1 by simp [leafSgn, hs], neg_one_mul, neg_neg]
      have hc := hcase _ hu₀_ne (-f e₀); simp only [neg_neg] at hc; rw [← hc]; split_ifs <;> ring
  refine ⟨?_, hall⟩; rw [hall v₀]; simp only [ite_true]
  rw [OrderedDigraph.intNetFlow_def, sum_eq_zero fun e he ↦ absurd (he₀_uniq e.1
    (Or.inl (mem_filter.1 he).2)) e.2, sum_eq_zero fun e he ↦ absurd (he₀_uniq e.1
    (Or.inr (mem_filter.1 he).2)) e.2, sub_self, zero_add]

private theorem leaf_step_poly {m : ℕ} {E : Type u} [Fintype E] (G : OrderedDigraph m E)
    (Q : MvPolynomial E ℚ) (a₀ : Fin m → ℤ) (v₀ : Fin m) (e₀ : E)
    (he₀_inc : G.src e₀ = v₀ ∨ G.dst e₀ = v₀)
    (he₀_uniq : ∀ e : E, (G.src e = v₀ ∨ G.dst e = v₀) → e = e₀)
    (ih : ∀ {E' : Type u} [Fintype E'] (G' : OrderedDigraph m E')
      (Q' : MvPolynomial E' ℚ) (a₀' : Fin m → ℤ), Fintype.card E' < Fintype.card E →
      ∃ P' : MvPolynomial (Fin m) ℚ, P'.totalDegree ≤ Q'.totalDegree + G'.cycleRank ∧
        ∀ a' : Fin m → ℤ, SameCutSigns a' a₀' →
          weightedFlowSum G' Q' a' = MvPolynomial.eval (fun i ↦ (a' i : ℚ)) P') :
    ∃ P : MvPolynomial (Fin m) ℚ, P.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
      ∀ a : Fin m → ℤ, SameCutSigns a a₀ →
        weightedFlowSum G Q a = MvPolynomial.eval (fun i ↦ (a i : ℚ)) P := by
  classical
  let sgn := leafSgn G v₀ e₀; let u₀ := leafOther G v₀ e₀
  have hu₀_ne : u₀ ≠ v₀ := he₀_inc.elim
    (fun hs ↦ by simp only [u₀, leafOther, hs, ite_true]; exact ne_of_gt (hs ▸ G.src_lt_dst e₀))
    fun hd ↦ by simp [u₀, leafOther, ne_of_lt (hd ▸ G.src_lt_dst e₀)]
  have hsgn2 : sgn * sgn = 1 := by by_cases hs : G.src e₀ = v₀ <;> simp [sgn, leafSgn, hs]
  have hprod (b : ℤ) : sgn * (sgn * b) = b := by rw [← mul_assoc, hsgn2, one_mul]
  have hval (a : Fin m → ℤ) (F : NonnegFlow G a) : (F.edge e₀ : ℤ) = sgn * a v₀ := by
    have hbal := F.balance v₀; rw [(leaf_netFlow_split G he₀_inc he₀_uniq _).1] at hbal
    rw [← one_mul (F.edge e₀ : ℤ), ← hsgn2, mul_assoc, hbal]
  have hsgn_neg_iff (a : Fin m → ℤ) (ha : SameCutSigns a a₀) :
      sgn * a v₀ < 0 ↔ sgn * a₀ v₀ < 0 := by
    have hlt : a v₀ < 0 ↔ a₀ v₀ < 0 := by simpa using (ha {v₀}).1
    have heq : a v₀ = 0 ↔ a₀ v₀ = 0 := by simpa using (ha {v₀}).2
    by_cases hs : G.src e₀ = v₀ <;>
      simp only [sgn, leafSgn, hs, ite_true, ite_false, one_mul, neg_mul] <;> omega
  by_cases hneg : sgn * a₀ v₀ < 0
  · refine ⟨0, by simp, fun a ha ↦ ?_⟩
    have hnega := (hsgn_neg_iff a ha).2 hneg
    have : IsEmpty (NonnegFlow G a) := ⟨fun F ↦ by have := hval a F; omega⟩
    rw [weightedFlowSum_def, Fintype.sum_empty, map_zero]
  · let E' : Type u := {e : E // e ≠ e₀}; let G' : OrderedDigraph m E' := G.restrict (· ≠ e₀)
    have hcard' : Fintype.card E' < Fintype.card E := Fintype.card_subtype_lt (not_not.2 rfl)
    have hrank' : G'.cycleRank ≤ G.cycleRank := G.cycleRank_restrict_le (· ≠ e₀)
    let shift (a : Fin m → ℤ) (v : Fin m) : ℤ :=
      if v = v₀ then 0 else if v = u₀ then a v + a v₀ else a v
    let optEquiv : E ≃ Option E' :=
      { toFun := fun e ↦ if h : e = e₀ then none else some ⟨e, h⟩
        invFun := fun o ↦ o.elim e₀ Subtype.val
        left_inv := fun e ↦ by by_cases h : e = e₀ <;> simp [h]
        right_inv := fun o ↦ by cases o with | none => simp | some e => simp [e.2] }
    let Qopt : Polynomial (MvPolynomial E' ℚ) :=
      MvPolynomial.optionEquivLeft ℚ E' (MvPolynomial.renameEquiv ℚ optEquiv Q)
    have hIH (k : ℕ) := ih G' (Qopt.coeff k) (shift a₀) hcard'
    let shiftPoly (v : Fin m) : MvPolynomial (Fin m) ℚ := if v = v₀ then 0
      else if v = u₀ then MvPolynomial.X u₀ + MvPolynomial.X v₀ else MvPolynomial.X v
    have hsp_deg (v : Fin m) : (shiftPoly v).totalDegree ≤ 1 := by
      rcases eq_or_ne v v₀ with rfl | hv
      · simp [shiftPoly]
      · rcases eq_or_ne v u₀ with rfl | hvu
        · simp only [shiftPoly, hu₀_ne, ite_false, ite_true]
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
        · simp [shiftPoly, hv, hvu]
    let P := ∑ k ∈ Qopt.support, (MvPolynomial.C (sgn : ℚ) * MvPolynomial.X v₀) ^ k *
      MvPolynomial.aeval shiftPoly (hIH k).choose
    refine ⟨P, MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_, fun a ha ↦ ?_⟩
    · have hk_le : k ≤ (MvPolynomial.renameEquiv ℚ optEquiv Q).totalDegree :=
        (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.1 hk)).trans
          ((MvPolynomial.natDegree_optionEquivLeft ℚ _).trans_le
            (MvPolynomial.degreeOf_le_totalDegree _ none))
      have hQk : (Qopt.coeff k).totalDegree + k ≤ Q.totalDegree :=
        (MvPolynomial.totalDegree_coeff_optionEquivLeft_add_le ℚ E' _ k hk_le).trans
          (MvPolynomial.totalDegree_renameEquiv optEquiv Q).le
      have hdeg1 : ((MvPolynomial.C (sgn : ℚ) * MvPolynomial.X v₀) ^ k).totalDegree ≤ k := by
        refine (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ ?_).trans
          (Nat.mul_one _).le)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C]; simp
      have hdeg2 := (totalDegree_aeval_le shiftPoly hsp_deg _).trans (hIH k).choose_spec.1
      have := MvPolynomial.totalDegree_mul ((MvPolynomial.C (sgn : ℚ) * MvPolynomial.X v₀) ^ k)
        (MvPolynomial.aeval shiftPoly (hIH k).choose); omega
    · have hnn : 0 ≤ sgn * a v₀ := not_lt.1 fun h ↦ hneg ((hsgn_neg_iff a ha).1 h)
      let eEquiv : NonnegFlow G a ≃ NonnegFlow G' (shift a) :=
        { toFun := fun F ↦ ⟨fun e ↦ F.edge e.1, fun v ↦ by
            have hbal := F.balance v
            rw [(leaf_netFlow_split G he₀_inc he₀_uniq _).2 v, hval a F] at hbal
            change G'.intNetFlow (fun e ↦ (F.edge e.1 : ℤ)) v + (if v = v₀ then sgn * (sgn * a v₀)
              else if v = u₀ then -(sgn * (sgn * a v₀)) else 0) = a v at hbal
            rw [hprod] at hbal; by_cases hv : v = v₀
            · rw [hv] at hbal ⊢; simp only [shift, ite_true] at hbal ⊢; linarith
            · by_cases hvu : v = u₀
              · rw [hvu] at hbal ⊢; simp only [shift, hu₀_ne, ite_false, ite_true] at hbal ⊢
                linarith
              · simp only [shift, hv, hvu, ite_false, add_zero] at hbal ⊢; exact hbal⟩
          invFun := fun F' ↦ ⟨fun e ↦ if h : e = e₀ then (sgn * a v₀).toNat else F'.edge ⟨e, h⟩,
            fun v ↦ by
              rw [(leaf_netFlow_split G he₀_inc he₀_uniq _).2 v,
                show (fun e : E' ↦ ((if h : e.1 = e₀ then (sgn * a v₀).toNat
                    else F'.edge ⟨e.1, h⟩ : ℕ) : ℤ)) = fun e ↦ (F'.edge e : ℤ) from
                  funext fun ⟨_, he⟩ ↦ by simp [he], F'.balance v]
              simp only [dite_true]
              change shift a v + (if v = v₀ then sgn * ((sgn * a v₀).toNat : ℤ)
                else if v = u₀ then -(sgn * ((sgn * a v₀).toNat : ℤ)) else 0) = a v
              rw [Int.toNat_of_nonneg hnn, hprod]; by_cases hv : v = v₀
              · simp [shift, hv]
              · by_cases hvu : v = u₀
                · rw [hvu]; simp [shift, hu₀_ne]
                · simp [shift, hv, hvu]⟩
          left_inv := fun F ↦ by
            ext e; rcases eq_or_ne e e₀ with rfl | h
            · have := hval a F; dsimp; simp only [ite_true]; omega
            · simp [h]
          right_inv := fun _ ↦ by ext ⟨_, he⟩; simp [he] }
      rw [weightedFlowSum_def]
      have hexpand (F : NonnegFlow G a) : MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q =
          ∑ k ∈ Qopt.support, ((sgn : ℚ) * (a v₀ : ℚ)) ^ k *
            MvPolynomial.eval (fun e : E' ↦ ((eEquiv F).edge e : ℚ)) (Qopt.coeff k) := by
        have h1 := MvPolynomial.optionEquivLeft_elim_eval (R := ℚ) (S₁ := E')
          (fun e : E' ↦ ((eEquiv F).edge e : ℚ)) ((sgn : ℚ) * (a v₀ : ℚ))
          (MvPolynomial.renameEquiv ℚ optEquiv Q)
        rw [show MvPolynomial.eval (Option.elim · ((sgn : ℚ) * (a v₀ : ℚ))
              fun e : E' ↦ ((eEquiv F).edge e : ℚ)) (MvPolynomial.renameEquiv ℚ optEquiv Q) =
            MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q by
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
          refine congrArg (MvPolynomial.eval · Q) (funext fun e ↦ ?_)
          by_cases h : e = e₀
          · subst h; simp only [Function.comp_apply, optEquiv, Equiv.coe_fn_mk, dite_true,
              Option.elim_none]; exact_mod_cast (hval a F).symm
          · simp [optEquiv, h, eEquiv]] at h1
        rw [h1, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
        exact sum_congr (by simp [Qopt]) fun k _ ↦ mul_comm _ _
      simp_rw [hexpand]; rw [sum_comm]
      simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sum]; congr 1
      rw [show ∑ F : NonnegFlow G a,
            MvPolynomial.eval (fun e : E' ↦ ((eEquiv F).edge e : ℚ)) (Qopt.coeff k) =
            weightedFlowSum G' (Qopt.coeff k) (shift a) from
          Fintype.sum_equiv eEquiv _ _ fun _ ↦ rfl,
        (hIH k).choose_spec.2 (shift a) (leaf_shift_sameCutSigns hu₀_ne ha), eval_aeval_rat]
      refine congrArg (MvPolynomial.eval · (hIH k).choose) (funext fun v ↦ ?_).symm
      by_cases hv : v = v₀
      · simp [shiftPoly, shift, hv]
      · by_cases hvu : v = u₀
        · rw [hvu]; simp [shiftPoly, shift, hu₀_ne]
        · simp [shiftPoly, shift, hv, hvu]

private theorem sum_ite_exists_eq_alternating {α ι : Type*} [Fintype α] [DecidableEq ι]
    (C : Finset ι) (P : α → ι → Prop) [∀ x i, Decidable (P x i)] (g : α → ℚ) :
    (∑ x : α, if (∃ i ∈ C, P x i) then g x else 0) =
      ∑ J ∈ C.powerset.erase ∅, (-1 : ℚ) ^ (J.card - 1) *
        ∑ x : α, if (∀ i ∈ J, P x i) then g x else 0 := by
  classical
  have hpoint (x : α) : (if (∃ i ∈ C, P x i) then g x else 0) =
      ∑ J ∈ C.powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (J.card + 1) * if (∀ i ∈ J, P x i) then g x else 0 := by
    have h := indicator_biUnion_eq_sum_powerset C (fun i ↦ {y : α | P y i}) g x
    simp only [Set.indicator, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Set.mem_iInter,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
    exact h
  simp_rw [hpoint]; rw [sum_comm]
  refine sum_congr (ext fun J ↦ by simp [nonempty_iff_ne_empty, and_comm]) fun J hJ ↦ ?_
  rw [← mul_sum]; refine congrArg (· * _) ?_
  have hpos := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hJ))
  conv_lhs => rw [show J.card + 1 = (J.card - 1) + 2 by omega, pow_add]
  norm_num

private theorem cycle_telescope_sum {m : ℕ} {E : Type*} [Fintype E] (G : OrderedDigraph m E)
    (Q R : MvPolynomial E ℚ) (χ : E → ℤ) (Cpos Cneg : Finset E)
    (hCpos : ∀ e, e ∈ Cpos ↔ χ e = 1) (hCneg : ∀ e, e ∈ Cneg ↔ χ e = -1)
    (hχ_vals : ∀ e, χ e = -1 ∨ χ e = 0 ∨ χ e = 1) (hχ_flow : ∀ i, G.intNetFlow χ i = 0)
    (hR_diff : ∀ w : E → ℚ, MvPolynomial.eval w R - MvPolynomial.eval (fun e ↦ w e - (χ e : ℚ)) R =
      MvPolynomial.eval w Q) (a : Fin m → ℤ) :
    weightedFlowSum G Q a =
      (∑ F : NonnegFlow G a,
          if (∃ e ∈ Cneg, F.edge e = 0) then MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) R else 0) -
      (∑ F : NonnegFlow G a, if (∃ e ∈ Cpos, F.edge e = 0) then
          MvPolynomial.eval (fun e ↦ (F.edge e : ℚ) - (χ e : ℚ)) R else 0) := by
  classical
  simp_rw [← sum_filter]
  rw [weightedFlowSum_def, show ∑ F : NonnegFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) Q =
      (∑ F : NonnegFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) R) -
      (∑ F : NonnegFlow G a, MvPolynomial.eval (fun e ↦ (F.edge e : ℚ) - (χ e : ℚ)) R) by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun F _ ↦ (hR_diff (fun e ↦ (F.edge e : ℚ))).symm]
  have hsplit1 := sum_filter_add_sum_filter_not univ
    (fun F : NonnegFlow G a ↦ ∃ e ∈ Cneg, F.edge e = 0)
    (fun F ↦ MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) R)
  have hsplit2 := sum_filter_add_sum_filter_not univ
    (fun F : NonnegFlow G a ↦ ∃ e ∈ Cpos, F.edge e = 0)
    (fun F ↦ MvPolynomial.eval (fun e ↦ (F.edge e : ℚ) - (χ e : ℚ)) R)
  have hnn (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (F : NonnegFlow G a)
      (hF : ∀ e, χ e = -sgn → F.edge e ≠ 0) (e : E) : 0 ≤ (F.edge e : ℤ) + sgn * χ e := by
    rcases hsgn with rfl | rfl <;> rcases hχ_vals e with h | h | h <;>
      first | omega | (have := hF e h; omega)
  let shFlow (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (F : NonnegFlow G a)
      (hF : ∀ e, χ e = -sgn → F.edge e ≠ 0) : NonnegFlow G a :=
    ⟨fun e ↦ ((F.edge e : ℤ) + sgn * χ e).toNat, fun i ↦ by
      have hχs : G.intNetFlow (fun e ↦ sgn * χ e) i = 0 := hsgn.elim
        (fun h ↦ by subst h; simpa using hχ_flow i) fun h ↦ by
          subst h; rw [show (fun e ↦ (-1 : ℤ) * χ e) = -χ from funext fun _ ↦ by simp,
            G.intNetFlow_neg, hχ_flow i, neg_zero]
      rw [show (fun e ↦ (((F.edge e : ℤ) + sgn * χ e).toNat : ℤ)) =
          (fun e ↦ (F.edge e : ℤ)) + fun e ↦ sgn * χ e from
            funext fun e ↦ Int.toNat_of_nonneg (hnn sgn hsgn F hF e),
        G.intNetFlow_add, F.balance i, hχs, add_zero]⟩
  have hfwd (F : NonnegFlow G a) (hF : ¬ ∃ e ∈ Cneg, F.edge e = 0) :
      ∀ e, χ e = -(1 : ℤ) → F.edge e ≠ 0 := fun e he h0 ↦ hF ⟨e, (hCneg e).2 he, h0⟩
  have hbwd (F' : NonnegFlow G a) (hF' : ¬ ∃ e ∈ Cpos, F'.edge e = 0) :
      ∀ e, χ e = -(-1 : ℤ) → F'.edge e ≠ 0 := fun e he h0 ↦ hF' ⟨e, (hCpos e).2 (by omega), h0⟩
  have hcancel : ∑ F ∈ univ.filter (fun F : NonnegFlow G a ↦ ¬ ∃ e ∈ Cneg, F.edge e = 0),
        MvPolynomial.eval (fun e ↦ (F.edge e : ℚ)) R =
      ∑ F ∈ univ.filter (fun F : NonnegFlow G a ↦ ¬ ∃ e ∈ Cpos, F.edge e = 0),
        MvPolynomial.eval (fun e ↦ (F.edge e : ℚ) - (χ e : ℚ)) R :=
    sum_bij (fun F hF ↦ shFlow 1 (Or.inl rfl) F (hfwd F (mem_filter.1 hF).2))
      (fun _ _ ↦ mem_filter.2 ⟨mem_univ _, fun ⟨e, heC, he0⟩ ↦ by
        have := (hCpos e).1 heC; dsimp [shFlow] at he0; omega⟩)
      (fun F₁ hF₁ F₂ hF₂ heq ↦ by
        ext e; have h1 := hnn 1 (Or.inl rfl) F₁ (hfwd F₁ (mem_filter.1 hF₁).2) e
        have h2 := hnn 1 (Or.inl rfl) F₂ (hfwd F₂ (mem_filter.1 hF₂).2) e
        have he := congrArg (fun F : NonnegFlow G a ↦ F.edge e) heq; dsimp [shFlow] at he; omega)
      (fun F' hF' ↦ by
        let F := shFlow (-1) (Or.inr rfl) F' (hbwd F' (mem_filter.1 hF').2)
        have hFnot : ¬ ∃ e ∈ Cneg, F.edge e = 0 := fun ⟨e, heC, he0⟩ ↦ by
          have := (hCneg e).1 heC; dsimp [F, shFlow] at he0; omega
        refine ⟨F, mem_filter.2 ⟨mem_univ _, hFnot⟩, ?_⟩
        ext e; have := hnn (-1) (Or.inr rfl) F' (hbwd F' (mem_filter.1 hF').2) e
        dsimp [shFlow, F]; omega)
      fun F hF ↦ congrArg (MvPolynomial.eval · R) (funext fun e ↦ by
        have hspec : ((shFlow 1 (Or.inl rfl) F (hfwd F (mem_filter.1 hF).2)).edge e : ℤ) =
            (F.edge e : ℤ) + 1 * χ e :=
          Int.toNat_of_nonneg (hnn 1 (Or.inl rfl) F (hfwd F (mem_filter.1 hF).2) e)
        have hq : (((shFlow 1 (Or.inl rfl) F (hfwd F (mem_filter.1 hF).2)).edge e : ℤ) : ℚ) =
            ((F.edge e : ℤ) : ℚ) + (χ e : ℚ) := by
          simpa using congrArg (Int.cast (R := ℚ)) hspec
        simp only [Int.cast_natCast] at hq; linarith)
  rw [← hsplit1, ← hsplit2, hcancel]; ring

private theorem cycle_step_poly {m : ℕ} {E : Type u} [Fintype E] (G : OrderedDigraph m E)
    (Q : MvPolynomial E ℚ) (a₀ : Fin m → ℤ) (χ : E → ℤ)
    (hχ_vals : ∀ e, χ e = -1 ∨ χ e = 0 ∨ χ e = 1) (hχ_flow : ∀ i, G.intNetFlow χ i = 0)
    (ePos : E) (hePos : χ ePos = 1)
    (ih : ∀ {E' : Type u} [Fintype E'] (G' : OrderedDigraph m E')
      (Q' : MvPolynomial E' ℚ) (a₀' : Fin m → ℤ), Fintype.card E' < Fintype.card E →
      ∃ P' : MvPolynomial (Fin m) ℚ, P'.totalDegree ≤ Q'.totalDegree + G'.cycleRank ∧
        ∀ a' : Fin m → ℤ, SameCutSigns a' a₀' →
          weightedFlowSum G' Q' a' = MvPolynomial.eval (fun i ↦ (a' i : ℚ)) P') :
    ∃ P : MvPolynomial (Fin m) ℚ, P.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
      ∀ a : Fin m → ℤ, SameCutSigns a a₀ →
        weightedFlowSum G Q a = MvPolynomial.eval (fun i ↦ (a i : ℚ)) P := by
  classical
  obtain ⟨R, hR_deg, hR_diff⟩ := exists_discreteAntideriv_along_cycle χ ePos hePos Q
  let Cpos := univ.filter (χ · = 1); let Cneg := univ.filter (χ · = -1)
  have hsubPoly (J : Finset E) (hex : ∃ e₁ ∈ J, χ e₁ ≠ 0) (sh : E → ℚ) :
      ∃ PJ : MvPolynomial (Fin m) ℚ, PJ.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
        ∀ (a : Fin m → ℤ) (ha : SameCutSigns a a₀),
          (∑ x : NonnegFlow G a, if (∀ i ∈ J, x.edge i = 0) then
              MvPolynomial.eval (fun e ↦ (x.edge e : ℚ) - sh e) R else 0) =
            MvPolynomial.eval (fun i ↦ (a i : ℚ)) PJ := by
    obtain ⟨e₁, he₁J, hχ1⟩ := hex
    let E_J : Type u := {e : E // e ∉ J}; let G_J := G.restrict (· ∉ J)
    have hcard_J : Fintype.card E_J < Fintype.card E := Fintype.card_subtype_lt (not_not.2 he₁J)
    have hrank_J : G_J.cycleRank + 1 ≤ G.cycleRank :=
      G.cycleRank_restrict_lt (· ∉ J) χ hχ_flow e₁ (not_not.2 he₁J) hχ1
    let subMap (e : E) : MvPolynomial E_J ℚ :=
      (if h : e ∉ J then MvPolynomial.X ⟨e, h⟩ else 0) - MvPolynomial.C (sh e)
    have hsm_deg (e : E) : (subMap e).totalDegree ≤ 1 := by
      by_cases h : e ∈ J
      · simp [subMap, h, MvPolynomial.totalDegree_neg]
      · simp only [subMap, h, not_false_eq_true, dite_true, sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    obtain ⟨PJ, hPJ_deg, hPJ_eval⟩ := ih G_J (MvPolynomial.aeval subMap R) a₀ hcard_J
    have hRJ_deg := (totalDegree_aeval_le subMap hsm_deg R).trans hR_deg
    refine ⟨PJ, by omega, fun a ha ↦ ?_⟩
    rw [← sum_filter, ← hPJ_eval a ha, weightedFlowSum_def]
    exact sum_bij (fun F hF ↦ ⟨fun e ↦ F.edge e.1, fun i ↦ by
        have hzero := (mem_filter.1 hF).2; have hbal := F.balance i
        rw [show (fun e : E ↦ (F.edge e : ℤ)) =
              fun e ↦ if h : e ∉ J then (F.edge e : ℤ) else 0 from
            funext fun e ↦ by by_cases h : e ∈ J <;> simp [h, hzero e],
          intNetFlow_restrict_dite G (· ∉ J) (fun e : E_J ↦ (F.edge e.1 : ℤ)) i] at hbal
        exact hbal⟩)
      (fun _ _ ↦ mem_univ _)
      (fun F₁ hF₁ F₂ hF₂ heq ↦ by
        ext e; by_cases h : e ∈ J
        · rw [(mem_filter.1 hF₁).2 e h, (mem_filter.1 hF₂).2 e h]
        · exact congrArg (fun F : NonnegFlow G_J a ↦ F.edge ⟨e, h⟩) heq)
      (fun F' _ ↦ ⟨⟨fun e ↦ if h : e ∉ J then F'.edge ⟨e, h⟩ else 0, fun i ↦ by
          rw [show (fun e : E ↦ ((if h : e ∉ J then F'.edge ⟨e, h⟩ else 0 : ℕ) : ℤ)) =
              fun e : E ↦ if h : e ∉ J then (F'.edge ⟨e, h⟩ : ℤ) else 0 from
            funext fun e ↦ by by_cases h : e ∈ J <;> simp [h],
            intNetFlow_restrict_dite G (· ∉ J) (fun e : E_J ↦ (F'.edge e : ℤ)) i]
          exact F'.balance i⟩,
        mem_filter.2 ⟨mem_univ _, fun e he ↦ by simp [he]⟩, by ext ⟨e, he⟩; simp [he]⟩)
      fun F hF ↦ by
        have hzero := (mem_filter.1 hF).2; rw [eval_aeval_rat]
        exact congrArg (MvPolynomial.eval · R)
          (funext fun e ↦ by by_cases h : e ∈ J <;> simp [subMap, h, hzero e]).symm
  let Pterm (sh : E → ℚ) (J : Finset E) : MvPolynomial (Fin m) ℚ :=
    if h : ∃ e₁ ∈ J, χ e₁ ≠ 0 then
      MvPolynomial.C ((-1 : ℚ) ^ (J.card - 1)) * (hsubPoly J h sh).choose else 0
  have hPterm_deg (sh : E → ℚ) (S : Finset (Finset E)) :
      (∑ J ∈ S, Pterm sh J).totalDegree ≤ Q.totalDegree + G.cycleRank := by
    refine MvPolynomial.totalDegree_finsetSum_le fun J _ ↦ ?_
    by_cases h : ∃ e₁ ∈ J, χ e₁ ≠ 0
    · simp only [Pterm, h, dite_true]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (hsubPoly J h sh).choose_spec.1
    · simp [Pterm, h]
  have hside (C : Finset E) (hC : ∀ e ∈ C, χ e ≠ 0) (sh : E → ℚ) (a : Fin m → ℤ)
      (ha : SameCutSigns a a₀) :
      (∑ F : NonnegFlow G a, if (∃ e ∈ C, F.edge e = 0) then
          MvPolynomial.eval (fun e ↦ (F.edge e : ℚ) - sh e) R else 0) =
        ∑ J ∈ C.powerset.erase ∅, MvPolynomial.eval (fun i ↦ (a i : ℚ)) (Pterm sh J) := by
    rw [sum_ite_exists_eq_alternating C (fun (x : NonnegFlow G a) e ↦ x.edge e = 0)]
    refine sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨e₁, he₁J⟩ := nonempty_iff_ne_empty.2 (ne_of_mem_erase hJ)
    have hex : ∃ e₁ ∈ J, χ e₁ ≠ 0 := ⟨e₁, he₁J, hC e₁ (mem_powerset.1 (mem_of_mem_erase hJ) he₁J)⟩
    simp only [Pterm, hex, dite_true, map_mul, MvPolynomial.eval_C]; congr 1
    rw [← (hsubPoly J hex sh).choose_spec.2 a ha]
    exact sum_congr rfl fun x _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨(∑ J ∈ Cneg.powerset.erase ∅, Pterm (fun _ ↦ 0) J) -
      (∑ J ∈ Cpos.powerset.erase ∅, Pterm (fun e ↦ (χ e : ℚ)) J), ?_, fun a ha ↦ ?_⟩
  · rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hPterm_deg _ _) ?_)
    rw [MvPolynomial.totalDegree_neg]; exact hPterm_deg _ _
  · rw [cycle_telescope_sum G Q R χ Cpos Cneg (fun e ↦ by simp [Cpos]) (fun e ↦ by simp [Cneg])
        hχ_vals hχ_flow hR_diff a, map_sub, map_sum, map_sum]
    refine congrArg₂ (· - ·) ?_
      (hside Cpos (fun e he ↦ by have := (mem_filter.1 he).2; omega) (fun e ↦ (χ e : ℚ)) a ha)
    simpa [sub_zero] using hside Cneg (fun e he ↦ by have := (mem_filter.1 he).2; omega)
      (fun _ ↦ 0) a ha

/-- **Sturmfels's Piecewise Polynomiality Theorem (Nonnegative Integer Flows)**:
`weightedFlowSum G Q a` is represented by a polynomial of total degree `≤ deg Q + b₁(G)` on the
cut sign-pattern cell `SameCutSigns a a₀` of any base net-flow vector `a₀ : Fin m → ℤ`. -/
theorem exists_poly_weightedFlowSum_on_cutRegion {m : ℕ} {E : Type u} [Fintype E]
    (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ) (a₀ : Fin m → ℤ) :
    ∃ P : MvPolynomial (Fin m) ℚ, P.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
      ∀ a : Fin m → ℤ, SameCutSigns a a₀ →
        weightedFlowSum G Q a = MvPolynomial.eval (fun i ↦ (a i : ℚ)) P := by
  classical
  have aux : ∀ n : ℕ, ∀ {E' : Type u} [Fintype E'] (G' : OrderedDigraph m E')
      (Q' : MvPolynomial E' ℚ) (a₀' : Fin m → ℤ), Fintype.card E' = n →
      ∃ P : MvPolynomial (Fin m) ℚ, P.totalDegree ≤ Q'.totalDegree + G'.cycleRank ∧
        ∀ a : Fin m → ℤ, SameCutSigns a a₀' →
          weightedFlowSum G' Q' a = MvPolynomial.eval (fun i ↦ (a i : ℚ)) P := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E₁ _ G₁ Q₁ a₁ hcard
      by_cases hE : IsEmpty E₁
      · by_cases ha0 : ∀ i : Fin m, a₁ i = 0
        · refine ⟨MvPolynomial.C (MvPolynomial.eval (0 : E₁ → ℚ) Q₁), by simp, fun a ha ↦ ?_⟩
          have ha_iff (i : Fin m) : a i = 0 ↔ a₁ i = 0 := by simpa using (ha {i}).2
          let _ : Unique (NonnegFlow G₁ a) :=
            ⟨⟨⟨fun e ↦ (IsEmpty.false e).elim, fun i ↦ by
                rw [(ha_iff i).2 (ha0 i), OrderedDigraph.intNetFlow_def]; simp⟩⟩,
              fun _ ↦ by ext e; exact (IsEmpty.false e).elim⟩
          rw [weightedFlowSum_def, Fintype.sum_unique, MvPolynomial.eval_C]
          exact congrArg (MvPolynomial.eval · Q₁) (funext fun e ↦ (IsEmpty.false e).elim)
        · push Not at ha0; obtain ⟨i₀, hi₀⟩ := ha0
          refine ⟨0, by simp, fun a ha ↦ ?_⟩
          have ha_iff : a i₀ = 0 ↔ a₁ i₀ = 0 := by simpa using (ha {i₀}).2
          have : IsEmpty (NonnegFlow G₁ a) := ⟨fun F ↦ by
            have hbal := F.balance i₀; rw [OrderedDigraph.intNetFlow_def] at hbal; simp at hbal
            exact hi₀ (ha_iff.1 hbal.symm)⟩
          rw [weightedFlowSum_def, Fintype.sum_empty, map_zero]
      · have hne : Nonempty E₁ := not_isEmpty_iff.1 hE
        have ih' : ∀ {E₂ : Type u} [Fintype E₂] (G₂ : OrderedDigraph m E₂)
            (Q₂ : MvPolynomial E₂ ℚ) (a₂ : Fin m → ℤ), Fintype.card E₂ < Fintype.card E₁ →
            ∃ P' : MvPolynomial (Fin m) ℚ, P'.totalDegree ≤ Q₂.totalDegree + G₂.cycleRank ∧
              ∀ a' : Fin m → ℤ, SameCutSigns a' a₂ →
                weightedFlowSum G₂ Q₂ a' = MvPolynomial.eval (fun i ↦ (a' i : ℚ)) P' :=
          fun G₂ Q₂ a₂ hlt ↦ ih _ (hcard ▸ hlt) G₂ Q₂ a₂ rfl
        rcases @OrderedDigraph.exists_leaf_or_cycle m E₁ _ G₁ hne with
          ⟨v₀, e₀, he₀_inc, he₀_uniq⟩ | ⟨χ, hχ_vals, hχ_flow, ⟨ePos, hePos⟩, _⟩
        · exact leaf_step_poly G₁ Q₁ a₁ v₀ e₀ he₀_inc he₀_uniq ih'
        · exact cycle_step_poly G₁ Q₁ a₁ χ hχ_vals hχ_flow ePos hePos ih'
  exact aux (Fintype.card E) G Q a₀ rfl

/-- **Sturmfels's Piecewise Polynomiality Theorem (Strictly Positive Integer Flows)**:
`weightedPosFlowSum G Q a` is represented by a polynomial of total degree `≤ deg Q + b₁(G)` on
every shifted cut sign-pattern cell `SameCutSigns (a - G.netDegree) (a₀ - G.netDegree)`. -/
theorem exists_poly_weightedPosFlowSum_on_cutRegion {m : ℕ} {E : Type*} [Fintype E]
    (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ) (a₀ : Fin m → ℤ) :
    ∃ P : MvPolynomial (Fin m) ℚ, P.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
      ∀ a : Fin m → ℤ, SameCutSigns (a - G.netDegree) (a₀ - G.netDegree) →
        weightedPosFlowSum G Q a = MvPolynomial.eval (fun i ↦ (a i : ℚ)) P := by
  let Q' := MvPolynomial.aeval (fun e ↦ (MvPolynomial.X e : MvPolynomial E ℚ) + 1) Q
  have hQ' : Q'.totalDegree ≤ Q.totalDegree := totalDegree_aeval_le _
    (fun _ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))) Q
  obtain ⟨P', hP'_deg, hP'_eval⟩ :=
    exists_poly_weightedFlowSum_on_cutRegion G Q' (a₀ - G.netDegree)
  let sb (i : Fin m) : MvPolynomial (Fin m) ℚ :=
    MvPolynomial.X i - MvPolynomial.C (G.netDegree i : ℚ)
  have hsb (i : Fin m) : (sb i).totalDegree ≤ 1 := by
    simp only [sb, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  refine ⟨MvPolynomial.aeval sb P', (totalDegree_aeval_le sb hsb P').trans
      (hP'_deg.trans (Nat.add_le_add_right hQ' G.cycleRank)), fun a ha ↦ ?_⟩
  rw [weightedPosFlowSum_eq_weightedFlowSum, hP'_eval (a - G.netDegree) ha, eval_aeval_rat]
  exact congrArg (MvPolynomial.eval · P') (funext fun i ↦ by simp [sb]).symm

/-- Affine-pullback form of positive-flow piecewise polynomiality preserving `deg Q + b₁(G)`. -/
theorem exists_poly_weightedPosFlowSum_affinePullback {m : ℕ} {E ι : Type*} [Fintype E]
    (G : OrderedDigraph m E) (Q : MvPolynomial E ℚ) (L : Fin m → MvPolynomial ι ℚ)
    (hL : ∀ j : Fin m, (L j).totalDegree ≤ 1) (L_int : (ι → ℤ) → (Fin m → ℤ))
    (hLint : ∀ (x : ι → ℤ) (j : Fin m),
      (L_int x j : ℚ) = MvPolynomial.eval (fun a ↦ (x a : ℚ)) (L j)) (x₀ : ι → ℤ) :
    ∃ P : MvPolynomial ι ℚ, P.totalDegree ≤ Q.totalDegree + G.cycleRank ∧
      ∀ x : ι → ℤ, SameCutSigns (L_int x - G.netDegree) (L_int x₀ - G.netDegree) →
        weightedPosFlowSum G Q (L_int x) = MvPolynomial.eval (fun a ↦ (x a : ℚ)) P := by
  obtain ⟨P₀, hP₀_deg, hP₀_eval⟩ := exists_poly_weightedPosFlowSum_on_cutRegion G Q (L_int x₀)
  refine ⟨MvPolynomial.aeval L P₀, (totalDegree_aeval_le L hL P₀).trans hP₀_deg, fun x hx ↦ ?_⟩
  rw [hP₀_eval (L_int x) hx, eval_aeval_rat]
  exact congrArg (MvPolynomial.eval · P₀) (funext fun j ↦ (hLint x j).symm).symm
end PiecewisePoly

/-! ### 5. Nontrivial Witnesses: Parallel Digon and Complete Bipartite `K_{2,2}` -/

section Witnesses

/-- Parallel-edge digon on `Fin 2` with two edges `0 → 1`. -/
def digonDigraph : OrderedDigraph 2 (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by decide⟩

/-- The parallel digon on `Fin 2` has cycle space rank `1`. -/
theorem cycleRank_digonDigraph : digonDigraph.cycleRank = 1 := by
  have h01 : digonDigraph.SameComp 0 1 := Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have h := digonDigraph.cycleRank_of_connected (by decide) fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact digonDigraph.sameComp_refl 0
    · exact h01
    · exact h01.symm
    · exact digonDigraph.sameComp_refl 1
  simp at h; omega

private theorem digon_netFlow (f : Fin 2 → ℤ) :
    digonDigraph.intNetFlow f 0 = f 0 + f 1 ∧ digonDigraph.intNetFlow f 1 = -(f 0 + f 1) := by
  simp [OrderedDigraph.intNetFlow_def, digonDigraph, Fin.sum_univ_two]

private def digonPosFlowEquiv (N : ℤ) (hN : 1 ≤ N) :
    PosFlow digonDigraph ![N, -N] ≃ Fin (N - 1).toNat where
  toFun F := ⟨F.edge 0 - 1, by
    have h0 := F.balance 0; rw [(digon_netFlow _).1] at h0
    have := F.edge_pos 0; have := F.edge_pos 1; simp only [Matrix.cons_val_zero] at h0; omega⟩
  invFun k := ⟨fun e ↦ if e = 0 then k.val + 1 else (N - 1).toNat - k.val,
    fun e ↦ by have := k.isLt; fin_cases e <;> dsimp <;> omega, fun i ↦ by
      have := k.isLt; obtain ⟨e0, e1⟩ := digon_netFlow
        (fun e ↦ ((if e = 0 then k.val + 1 else (N - 1).toNat - k.val : ℕ) : ℤ))
      fin_cases i
      · change digonDigraph.intNetFlow _ 0 = N; rw [e0]
        simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]; omega
      · change digonDigraph.intNetFlow _ 1 = -N; rw [e1]
        simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]; omega⟩
  left_inv F := by
    have h0 := F.balance 0; rw [(digon_netFlow _).1] at h0; simp only [Matrix.cons_val_zero] at h0
    have := F.edge_pos 0; have := F.edge_pos 1; ext e; fin_cases e <;> dsimp <;> omega
  right_inv _ := by ext; simp

/-- For `N ≥ 1`, the parallel digon has `N - 1` positive flows at `![N, -N]` (degree `1`). -/
theorem weightedPosFlowSum_digon_one (N : ℤ) (hN : 1 ≤ N) :
    weightedPosFlowSum digonDigraph 1 ![N, -N] = (N : ℚ) - 1 := by
  rw [weightedPosFlowSum_def,
    Fintype.sum_equiv (digonPosFlowEquiv N hN) _ (fun _ ↦ (1 : ℚ)) (fun _ ↦ by simp)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((N - 1).toNat : ℤ) = N - 1)

/-- Weighting the digon by `X 0 * X 1` gives `(N - 1) N (N + 1) / 6` (sharp degree `3`). -/
theorem weightedPosFlowSum_digon_mul (N : ℤ) (hN : 1 ≤ N) :
    weightedPosFlowSum digonDigraph (MvPolynomial.X 0 * MvPolynomial.X 1) ![N, -N] =
      ((N : ℚ) - 1) * (N : ℚ) * ((N : ℚ) + 1) / 6 := by
  set n := (N - 1).toNat
  have hn_cast : (n : ℚ) = (N : ℚ) - 1 := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : (n : ℤ) = N - 1)
  rw [weightedPosFlowSum_def, Fintype.sum_equiv (digonPosFlowEquiv N hN) _
      (fun k : Fin n ↦ ((k.val + 1 : ℕ) : ℚ) * ((n - k.val : ℕ) : ℚ))]
  · have htri (m : ℕ) : ∑ k ∈ range m, ((k + 1 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
      induction m with | zero => simp | succ r ihr => rw [sum_range_succ, ihr]; push_cast; ring
    have hfin : ∑ k : Fin n, ((k.val + 1 : ℕ) : ℚ) * ((n - k.val : ℕ) : ℚ) =
        (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k + 1 : ℕ) : ℚ) * ((n - k : ℕ) : ℚ)) n]
      induction n with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, show ∑ k ∈ range m, ((k + 1 : ℕ) : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
            (∑ k ∈ range m, ((k + 1 : ℕ) : ℚ) * ((m - k : ℕ) : ℚ)) +
            (∑ k ∈ range m, ((k + 1 : ℕ) : ℚ)) by
          rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_; have := mem_range.1 hk
          rw [show ((m + 1 - k : ℕ) : ℚ) = ((m - k : ℕ) : ℚ) + 1 by
            exact_mod_cast (by omega : m + 1 - k = (m - k) + 1)]; ring,
          ih, htri m, show m + 1 - m = 1 by omega]; push_cast; ring
    rw [hfin, hn_cast]; ring
  · intro F; have h0 := F.balance 0; rw [(digon_netFlow _).1] at h0
    simp only [Matrix.cons_val_zero] at h0; have := F.edge_pos 0; have := F.edge_pos 1
    simp only [map_mul, MvPolynomial.eval_X, digonPosFlowEquiv, Equiv.coe_fn_mk]; congr 1
    · exact_mod_cast (by omega : F.edge 0 = (F.edge 0 - 1) + 1)
    · have : (n : ℤ) = N - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (by omega : F.edge 1 = n - (F.edge 0 - 1))

/-- For `N ≤ 1`, the parallel digon admits no strictly positive flow at `![N, -N]`. -/
theorem weightedPosFlowSum_digon_eq_zero (Q : MvPolynomial (Fin 2) ℚ) (N : ℤ) (hN : N ≤ 1) :
    weightedPosFlowSum digonDigraph Q ![N, -N] = 0 := by
  have : IsEmpty (PosFlow digonDigraph ![N, -N]) := ⟨fun F ↦ by
    have h0 := F.balance 0; rw [(digon_netFlow _).1] at h0
    have := F.edge_pos 0; have := F.edge_pos 1; simp only [Matrix.cons_val_zero] at h0; omega⟩
  rw [weightedPosFlowSum_def, Fintype.sum_empty]

/-- Complete bipartite ordered digraph `K_{2,2}` on `Fin 4` with edges `{0, 1} → {2, 3}`. -/
def bipartiteTwoTwoDigraph : OrderedDigraph 4 (Fin 2 × Fin 2) :=
  ⟨fun p ↦ ⟨p.1.val, by omega⟩, fun p ↦ ⟨p.2.val + 2, by omega⟩,
    fun p ↦ by change p.1.val < p.2.val + 2; omega⟩

/-- The complete bipartite ordered digraph `K_{2,2}` has cycle space rank `1`. -/
theorem cycleRank_bipartiteTwoTwoDigraph : bipartiteTwoTwoDigraph.cycleRank = 1 := by
  have h0 : ∀ v : Fin 4, bipartiteTwoTwoDigraph.SameComp 0 v := fun v ↦ by
    have h02 : bipartiteTwoTwoDigraph.SameComp 0 2 :=
      Relation.ReflTransGen.single ⟨(0, 0), Or.inl ⟨rfl, rfl⟩⟩
    have h12 : bipartiteTwoTwoDigraph.SameComp 1 2 :=
      Relation.ReflTransGen.single ⟨(1, 0), Or.inl ⟨rfl, rfl⟩⟩
    fin_cases v
    · exact bipartiteTwoTwoDigraph.sameComp_refl 0
    · exact h02.trans h12.symm
    · exact h02
    · exact Relation.ReflTransGen.single ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
  have h := bipartiteTwoTwoDigraph.cycleRank_of_connected (by decide)
    fun u v ↦ (h0 u).symm.trans (h0 v)
  simp at h; omega

private theorem k22_netFlow_eval (f : Fin 2 × Fin 2 → ℤ) :
    bipartiteTwoTwoDigraph.intNetFlow f 0 = f (0, 0) + f (0, 1) ∧
    bipartiteTwoTwoDigraph.intNetFlow f 1 = f (1, 0) + f (1, 1) ∧
    bipartiteTwoTwoDigraph.intNetFlow f 2 = -(f (0, 0) + f (1, 0)) ∧
    bipartiteTwoTwoDigraph.intNetFlow f 3 = -(f (0, 1) + f (1, 1)) := by
  have h (i : Fin 4) : bipartiteTwoTwoDigraph.intNetFlow f i =
      ((if 0 = i.val then f (0, 0) else 0) + (if 0 = i.val then f (0, 1) else 0) +
       ((if 1 = i.val then f (1, 0) else 0) + (if 1 = i.val then f (1, 1) else 0))) -
      ((if 2 = i.val then f (0, 0) else 0) + (if 3 = i.val then f (0, 1) else 0) +
       ((if 2 = i.val then f (1, 0) else 0) + (if 3 = i.val then f (1, 1) else 0))) := by
    simp only [OrderedDigraph.intNetFlow_def, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
      bipartiteTwoTwoDigraph, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp

/-- On `K_{2,2}` with net flow `![x, y, -y, -x]` (`0 ≤ x, 0 ≤ y`), the nonnegative flow count
equals `min x y + 1`, exhibiting wall-crossing across `a_0 + a_2 = x - y = 0`. -/
theorem weightedFlowSum_bipartiteTwoTwo_one (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weightedFlowSum bipartiteTwoTwoDigraph 1 ![x, y, -y, -x] = (min x y : ℚ) + 1 := by
  let M := (min x y).toNat; have hM : (M : ℤ) = min x y := Int.toNat_of_nonneg (le_min hx hy)
  have hbal_eq (F : NonnegFlow bipartiteTwoTwoDigraph ![x, y, -y, -x]) :
      (F.edge (0, 0) : ℤ) + F.edge (0, 1) = x ∧ (F.edge (1, 0) : ℤ) + F.edge (1, 1) = y ∧
      (F.edge (0, 0) : ℤ) + F.edge (1, 0) = y := by
    obtain ⟨e0, e1, e2, _⟩ := k22_netFlow_eval (fun e ↦ (F.edge e : ℤ))
    have hb0 : bipartiteTwoTwoDigraph.intNetFlow _ 0 = x := F.balance 0
    have hb1 : bipartiteTwoTwoDigraph.intNetFlow _ 1 = y := F.balance 1
    have hb2 : bipartiteTwoTwoDigraph.intNetFlow _ 2 = -y := F.balance 2
    rw [e0] at hb0; rw [e1] at hb1; rw [e2] at hb2; omega
  let equivFin : NonnegFlow bipartiteTwoTwoDigraph ![x, y, -y, -x] ≃ Fin (M + 1) :=
    { toFun := fun F ↦ ⟨F.edge (0, 0), by obtain ⟨_, _, _⟩ := hbal_eq F; omega⟩
      invFun := fun k ↦ ⟨fun p ↦ match p with
          | (0, 0) => k.val | (0, 1) => (x - k.val).toNat
          | (1, 0) => (y - k.val).toNat | (1, 1) => k.val, fun i ↦ by
        have hk : (k.val : ℤ) ≤ min x y := by omega
        obtain ⟨e0, e1, e2, e3⟩ := k22_netFlow_eval _
        fin_cases i
        · change bipartiteTwoTwoDigraph.intNetFlow _ 0 = x; rw [e0]; dsimp; omega
        · change bipartiteTwoTwoDigraph.intNetFlow _ 1 = y; rw [e1]; dsimp; omega
        · change bipartiteTwoTwoDigraph.intNetFlow _ 2 = -y; rw [e2]; dsimp; omega
        · change bipartiteTwoTwoDigraph.intNetFlow _ 3 = -x; rw [e3]; dsimp; omega⟩
      left_inv := fun F ↦ by
        obtain ⟨_, _, _⟩ := hbal_eq F; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> dsimp <;> omega
      right_inv := fun _ ↦ by ext; rfl }
  rw [weightedFlowSum_def, Fintype.sum_equiv equivFin _ (fun _ ↦ (1 : ℚ)) (fun _ ↦ by simp)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  exact_mod_cast congrArg (· + 1) hM
end Witnesses
end FlowPolytope
