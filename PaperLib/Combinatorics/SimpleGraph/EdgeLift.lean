module

public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Lifts and Universal High-Girth Regular Graph Families

This module develops the canonical binary edge lift $L[G]$ of a simple graph $G$, proves regularity
preservation, exact cardinality formulas, and exact girth doubling
$\mathrm{g}(L[G]) = 2\,\mathrm{g}(G)$, and iterates the construction to produce finite regular
graphs of arbitrarily prescribed degree and girth (including Moore super-polynomial growth lower
bounds).

## Main declarations

* **Edge lift construction and local structure**: `SimpleGraph.edgeLift`,
  `SimpleGraph.edgeLift_def`, `SimpleGraph.edgeLift_adj`, `SimpleGraph.edgeLift_adj_ite`,
  `SimpleGraph.edgeLiftProj`, `SimpleGraph.edgeLiftProj_apply`, `SimpleGraph.edgeLiftNeighbor`,
  `SimpleGraph.edgeLiftNeighbor_fst`, `SimpleGraph.edgeLiftNeighbor_snd_eq`,
  `SimpleGraph.edgeLiftNeighbor_snd_ne`, `SimpleGraph.edgeLift_adj_edgeLiftNeighbor`,
  `SimpleGraph.edgeLift_adj_iff_eq_edgeLiftNeighbor`,
  `SimpleGraph.edgeLiftNeighbor_edgeLiftNeighbor_self`, `SimpleGraph.neighborSet_edgeLift`,
  `SimpleGraph.edgeLiftNeighborEquiv`, `SimpleGraph.edgeLiftNeighborEquiv_apply`,
  `SimpleGraph.instFintypeNeighborSetEdgeLift`.
* **Regularity, cardinality, and girth doubling**: `SimpleGraph.degree_edgeLift`,
  `SimpleGraph.IsRegularOfDegree.edgeLift`, `SimpleGraph.card_edgeLift`,
  `SimpleGraph.card_edgeSet_of_isRegularOfDegree`, `SimpleGraph.card_edgeLift_of_isRegularOfDegree`,
  `SimpleGraph.card_edgeLift_real`, `SimpleGraph.edgeLift_isAcyclic_iff`,
  `SimpleGraph.edgeLift_egirth`.
* **Iterated edge lifts and high-girth regular families**: `SimpleGraph.iterEdgeLift`,
  `SimpleGraph.iterEdgeLift_zero`, `SimpleGraph.iterEdgeLift_succ`,
  `SimpleGraph.finite_iterEdgeLift`, `SimpleGraph.nonempty_iterEdgeLift`,
  `SimpleGraph.instLocallyFiniteIterEdgeLift`, `SimpleGraph.isRegularOfDegree_iterEdgeLift`,
  `SimpleGraph.card_le_card_iterEdgeLift`, `SimpleGraph.two_pow_mul_card_le_card_iterEdgeLift`,
  `SimpleGraph.egirth_iterEdgeLift`, `SimpleGraph.exists_family_regular_egirth_ge`,
  `SimpleGraph.pow_sub_one_le_mooreBoundOdd`,
  `SimpleGraph.pow_sub_one_le_card_of_isRegularOfDegree_egirth`,
  `SimpleGraph.exists_family_regular_egirth_ge_with_moore`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Edge Lift Construction, Local Structure, Regularity, and Cardinality -/

section EdgeLiftBasic

variable {V : Type*}

/-- The **edge lift** `G.edgeLift` on `V × (G.edgeSet → Bool)`: two pairs `(u, f)` and `(v, g)`
are adjacent iff `G.Adj u v` and `g` flips `f` exclusively on the edge `s(u, v)`. -/
def edgeLift (G : SimpleGraph V) : SimpleGraph (V × (G.edgeSet → Bool)) where
  Adj p q := G.Adj p.1 q.1 ∧
    ∀ e : G.edgeSet,
      ((e : Sym2 V) = s(p.1, q.1) → q.2 e = !p.2 e) ∧
      ((e : Sym2 V) ≠ s(p.1, q.1) → q.2 e = p.2 e)
  symm := ⟨fun p q h ↦ by
    refine ⟨h.1.symm, fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
    · rw [Sym2.eq_swap] at he; rw [(h.2 e).1 he, Bool.not_not]
    · rw [Sym2.eq_swap] at he; exact ((h.2 e).2 he).symm⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- Definitional expansion of `SimpleGraph.edgeLift` adjacency. -/
lemma edgeLift_def (G : SimpleGraph V) :
    G.edgeLift.Adj = fun p q ↦ G.Adj p.1 q.1 ∧
      ∀ e : G.edgeSet,
        ((e : Sym2 V) = s(p.1, q.1) → q.2 e = !p.2 e) ∧
        ((e : Sym2 V) ≠ s(p.1, q.1) → q.2 e = p.2 e) := rfl

/-- Adjacency characterization for `SimpleGraph.edgeLift`. -/
@[simp, grind =]
lemma edgeLift_adj (G : SimpleGraph V) (p q : V × (G.edgeSet → Bool)) :
    G.edgeLift.Adj p q ↔ G.Adj p.1 q.1 ∧
      ∀ e : G.edgeSet,
        ((e : Sym2 V) = s(p.1, q.1) → q.2 e = !p.2 e) ∧
        ((e : Sym2 V) ≠ s(p.1, q.1) → q.2 e = p.2 e) := Iff.rfl

/-- Conditional `if`-expression adjacency characterization for `SimpleGraph.edgeLift`. -/
lemma edgeLift_adj_ite [DecidableEq V] (G : SimpleGraph V) (p q : V × (G.edgeSet → Bool)) :
    G.edgeLift.Adj p q ↔ G.Adj p.1 q.1 ∧
      ∀ e : G.edgeSet,
        if (e : Sym2 V) = s(p.1, q.1) then q.2 e = !p.2 e else q.2 e = p.2 e := by
  rw [edgeLift_adj]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  split_ifs with he
  · exact ⟨fun h ↦ h.1 he, fun h ↦ ⟨fun _ ↦ h, fun hne ↦ (hne he).elim⟩⟩
  · exact ⟨fun h ↦ h.2 he, fun h ↦ ⟨fun heq ↦ (he heq).elim, fun _ ↦ h⟩⟩

/-- Canonical graph projection `G.edgeLift →g G` forgetting the edge-sign vector. -/
def edgeLiftProj (G : SimpleGraph V) : G.edgeLift →g G where
  toFun p := p.1
  map_rel' h := h.1

/-- Evaluation of `SimpleGraph.edgeLiftProj`. -/
@[simp, grind =]
lemma edgeLiftProj_apply (G : SimpleGraph V) (p : V × (G.edgeSet → Bool)) :
    G.edgeLiftProj p = p.1 := rfl

/-- The unique lifted neighbor of `(u, f)` lying over a vertex `v : V`, obtained by flipping the
coordinate `s(u, v)`. -/
noncomputable def edgeLiftNeighbor (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) (v : V) :
    V × (G.edgeSet → Bool) :=
  let _ : DecidableEq V := Classical.decEq V
  (v, fun e ↦ if (e : Sym2 V) = s(u, v) then !f e else f e)

/-- First coordinate of `SimpleGraph.edgeLiftNeighbor`. -/
@[simp, grind =]
lemma edgeLiftNeighbor_fst (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) (v : V) :
    (G.edgeLiftNeighbor u f v).1 = v := rfl

/-- Second coordinate of `SimpleGraph.edgeLiftNeighbor` on the flipped edge `s(u, v)`. -/
lemma edgeLiftNeighbor_snd_eq (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) (v : V)
    {e : G.edgeSet} (he : (e : Sym2 V) = s(u, v)) :
    (G.edgeLiftNeighbor u f v).2 e = !f e := by
  dsimp [edgeLiftNeighbor]; exact ite_eq_left he

/-- Second coordinate of `SimpleGraph.edgeLiftNeighbor` off the flipped edge `s(u, v)`. -/
lemma edgeLiftNeighbor_snd_ne (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) (v : V)
    {e : G.edgeSet} (he : (e : Sym2 V) ≠ s(u, v)) :
    (G.edgeLiftNeighbor u f v).2 e = f e := by
  dsimp [edgeLiftNeighbor]; exact ite_eq_right he

/-- `(u, f)` is adjacent to `G.edgeLiftNeighbor u f v` in `G.edgeLift` iff `G.Adj u v`. -/
lemma edgeLift_adj_edgeLiftNeighbor (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) (v : V) :
    G.edgeLift.Adj (u, f) (G.edgeLiftNeighbor u f v) ↔ G.Adj u v := by
  rw [edgeLift_adj]
  exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun _ ↦
    ⟨fun he ↦ edgeLiftNeighbor_snd_eq G u f v he, fun he ↦ edgeLiftNeighbor_snd_ne G u f v he⟩⟩⟩

/-- Adjacency from `(u, f)` to `q` in `G.edgeLift` forces `q = G.edgeLiftNeighbor u f q.1`. -/
lemma edgeLift_adj_iff_eq_edgeLiftNeighbor (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool)
    (q : V × (G.edgeSet → Bool)) :
    G.edgeLift.Adj (u, f) q ↔ G.Adj u q.1 ∧ q = G.edgeLiftNeighbor u f q.1 := by
  constructor
  · intro h
    rw [edgeLift_adj] at h
    refine ⟨h.1, Prod.ext rfl (funext fun e ↦ ?_)⟩
    classical
    by_cases he : (e : Sym2 V) = s(u, q.1)
    · rw [(h.2 e).1 he, edgeLiftNeighbor_snd_eq G u f q.1 he]
    · rw [(h.2 e).2 he, edgeLiftNeighbor_snd_ne G u f q.1 he]
  · rintro ⟨hadj, hq⟩; rw [hq]; exact (edgeLift_adj_edgeLiftNeighbor G u f q.1).mpr hadj

/-- Stepping from `(u, f)` to `v` and back to `u` via `edgeLiftNeighbor` recovers `(u, f)`. -/
@[simp]
lemma edgeLiftNeighbor_edgeLiftNeighbor_self (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool)
    (v : V) :
    G.edgeLiftNeighbor v (G.edgeLiftNeighbor u f v).2 u = (u, f) := by
  refine Prod.ext rfl (funext fun e ↦ ?_)
  classical
  by_cases he : (e : Sym2 V) = s(v, u)
  · rw [edgeLiftNeighbor_snd_eq G v _ u he,
      edgeLiftNeighbor_snd_eq G u f v (by rwa [Sym2.eq_swap]), Bool.not_not]
  · rw [edgeLiftNeighbor_snd_ne G v _ u he,
      edgeLiftNeighbor_snd_ne G u f v (by rwa [Sym2.eq_swap])]

/-- Exact description of the neighbor set of `(u, f)` in `G.edgeLift`. -/
lemma neighborSet_edgeLift (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) :
    G.edgeLift.neighborSet (u, f) = G.edgeLiftNeighbor u f '' G.neighborSet u := by
  ext q
  simp only [mem_neighborSet, Set.mem_image]
  constructor
  · intro hq
    obtain ⟨hadj, heq⟩ := (edgeLift_adj_iff_eq_edgeLiftNeighbor G u f q).mp hq
    exact ⟨q.1, hadj, heq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact (edgeLift_adj_edgeLiftNeighbor G u f v).mpr hv

/-- Canonical bijection between the neighbor set of `(u, f)` in `G.edgeLift` and
`G.neighborSet u`. -/
noncomputable def edgeLiftNeighborEquiv (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool) :
    G.edgeLift.neighborSet (u, f) ≃ G.neighborSet u where
  toFun q := ⟨q.1.1, ((edgeLift_adj G _ _).mp q.2).1⟩
  invFun v := ⟨G.edgeLiftNeighbor u f v.1, (edgeLift_adj_edgeLiftNeighbor G u f v.1).mpr v.2⟩
  left_inv q := Subtype.ext ((edgeLift_adj_iff_eq_edgeLiftNeighbor G u f q.1).mp q.2).2.symm
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `SimpleGraph.edgeLiftNeighborEquiv` projects to the first coordinate. -/
@[simp, grind =]
lemma edgeLiftNeighborEquiv_apply (G : SimpleGraph V) (u : V) (f : G.edgeSet → Bool)
    (q : G.edgeLift.neighborSet (u, f)) :
    (G.edgeLiftNeighborEquiv u f q).1 = q.1.1 := rfl

/-- Local finiteness is inherited by `G.edgeLift`. -/
@[instance_reducible]
noncomputable def instFintypeNeighborSetEdgeLift (G : SimpleGraph V)
    (p : V × (G.edgeSet → Bool)) [Fintype (G.neighborSet p.1)] :
    Fintype (G.edgeLift.neighborSet p) :=
  Fintype.ofEquiv (G.neighborSet p.1) (G.edgeLiftNeighborEquiv p.1 p.2).symm

/-- Every vertex `(u, f)` in `G.edgeLift` has the same degree as `u` in `G`. -/
theorem degree_edgeLift (G : SimpleGraph V) (p : V × (G.edgeSet → Bool))
    [Fintype (G.neighborSet p.1)] [Fintype (G.edgeLift.neighborSet p)] :
    G.edgeLift.degree p = G.degree p.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (G.edgeLiftNeighborEquiv p.1 p.2)

/-- `k`-regularity is preserved by the edge lift `G.edgeLift`. -/
theorem IsRegularOfDegree.edgeLift {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (h : G.IsRegularOfDegree k) [G.edgeLift.LocallyFinite] :
    G.edgeLift.IsRegularOfDegree k := fun p ↦ by
  rw [G.degree_edgeLift p, h.degree_eq p.1]

/-- General vertex cardinality of the edge lift `G.edgeLift`. -/
theorem card_edgeLift (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    [Fintype (V × (G.edgeSet → Bool))] :
    Fintype.card (V × (G.edgeSet → Bool)) = Fintype.card V * 2 ^ Fintype.card G.edgeSet := by
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := G.edgeSet)]

private lemma mul_degree_eq_twice_card_edgeSet (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Fintype.card V * k = 2 * Fintype.card G.edgeSet := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ (v : V) (inst : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v inst = k := fun v inst ↦ by
    have h1 : @SimpleGraph.degree V G v inst =
        @SimpleGraph.degree V G v (‹G.LocallyFinite› v) := by convert rfl
    rw [h1, hreg.degree_eq v]
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, edgeFinset_card] at hsum
  convert hsum

/-- Number of edges in a finite `k`-regular graph: `|E(G)| = |V(G)| * k / 2`. -/
theorem card_edgeSet_of_isRegularOfDegree (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Fintype.card G.edgeSet = Fintype.card V * k / 2 := by
  have h := mul_degree_eq_twice_card_edgeSet G hreg
  omega

/-- Vertex cardinality of the edge lift of a finite `k`-regular graph:
`|V(L[G])| = |V(G)| * 2 ^ (|V(G)| * k / 2)`. -/
theorem card_edgeLift_of_isRegularOfDegree (G : SimpleGraph V) [Fintype V]
    [Fintype (V × (G.edgeSet → Bool))] [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Fintype.card (V × (G.edgeSet → Bool)) =
      Fintype.card V * 2 ^ (Fintype.card V * k / 2) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [card_edgeLift, card_edgeSet_of_isRegularOfDegree G hreg]

/-- Real-valued exponential growth identity for the edge lift of a finite `k`-regular graph:
`(|V(L[G])| : ℝ) = (|V(G)| : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ |V(G)|`. -/
theorem card_edgeLift_real (G : SimpleGraph V) [Fintype V]
    [Fintype (V × (G.edgeSet → Bool))] [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (Fintype.card (V × (G.edgeSet → Bool)) : ℝ) =
      (Fintype.card V : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ Fintype.card V := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hm := mul_degree_eq_twice_card_edgeSet G hreg
  rw [card_edgeLift_of_isRegularOfDegree G hreg]
  push_cast
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) (Fintype.card V * k / 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) (Fintype.card V),
    ← Real.rpow_mul (by positivity)]
  congr 1
  have hdiv : Fintype.card V * k / 2 = Fintype.card G.edgeSet := by omega
  have hm_real : (Fintype.card V : ℝ) * (k : ℝ) = 2 * (Fintype.card G.edgeSet : ℝ) := by
    exact_mod_cast hm
  rw [hdiv]
  linarith

end EdgeLiftBasic

/-! ### 2. Walk Lifting, Acyclicity, and Exact Girth Doubling -/

section EdgeLiftGirth

variable {V : Type*}

private lemma isChain_map_edgeLiftProj {G : SimpleGraph V} {x y : V × (G.edgeSet → Bool)}
    (w : G.edgeLift.Walk x y) (hchain : List.IsChain (· ≠ ·) w.edges) :
    List.IsChain (· ≠ ·) (w.map G.edgeLiftProj).edges := by
  induction w with
  | nil => simp
  | @cons a b c h₁ w' ih =>
    cases w' with
    | nil =>
      rw [Walk.map_cons, Walk.map_nil, Walk.edges_cons, Walk.edges_nil]
      exact List.isChain_singleton _
    | @cons _ d _ h₂ w'' =>
      rw [Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons] at hchain
      have ih' := ih (by rw [Walk.edges_cons]; exact hchain.2)
      rw [Walk.map_cons, Walk.edges_cons] at ih'
      rw [Walk.map_cons, Walk.map_cons, Walk.edges_cons, Walk.edges_cons,
        List.isChain_cons_cons]
      refine ⟨fun heq ↦ ?_, ih'⟩
      have hadj : G.Adj a.1 b.1 := h₁.1
      simp only [edgeLiftProj_apply] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨had, _⟩
      · exact hadj.ne hab
      · have ha : a = G.edgeLiftNeighbor b.1 b.2 a.1 :=
          ((edgeLift_adj_iff_eq_edgeLiftNeighbor G b.1 b.2 a).mp h₁.symm).2
        have hd : d = G.edgeLiftNeighbor b.1 b.2 d.1 :=
          ((edgeLift_adj_iff_eq_edgeLiftNeighbor G b.1 b.2 d).mp h₂).2
        have had' : a = d := by rw [ha, hd, had]
        exact hchain.1 (by rw [had', Sym2.eq_swap])

private lemma bool_xor_decide_cons {α : Type*} [DecidableEq α]
    (b : Bool) (x y : α) (l : List α) :
    Bool.xor (if y = x then !b else b) (decide (l.count y % 2 = 1)) =
      Bool.xor b (decide ((x :: l).count y % 2 = 1)) := by
  rw [List.count_cons]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, beq_self_eq_true]
    rcases Nat.mod_two_eq_zero_or_one (l.count y) with h | h <;>
      cases b <;> simp [h, Nat.add_mod]
  · simp [hyx, Ne.symm hyx]

private lemma exists_edgeLiftWalk {G : SimpleGraph V} {u v : V} [DecidableEq V]
    (w : G.Walk u v) (f : G.edgeSet → Bool) :
    ∃ (g : G.edgeSet → Bool) (p : G.edgeLift.Walk (u, f) (v, g)),
      p.length = w.length ∧
      p.map G.edgeLiftProj = w ∧
      (∀ e : G.edgeSet, g e = Bool.xor (f e) (decide (w.edges.count (e : Sym2 V) % 2 = 1))) ∧
      (∀ (i : ℕ) (e : G.edgeSet),
        (p.getVert i).2 e =
          Bool.xor (f e) (decide ((w.edges.take i).count (e : Sym2 V) % 2 = 1))) := by
  induction w generalizing f with
  | nil =>
    refine ⟨f, .nil, rfl, rfl, fun e ↦ ?_, fun i e ↦ ?_⟩
    · simp
    · cases i <;> simp
  | @cons a x b h q ih =>
    let f' := (G.edgeLiftNeighbor a f x).2
    obtain ⟨g, p, hlen, hmap, hend, hgv⟩ := ih f'
    have heq : G.edgeLiftNeighbor a f x = (x, f') :=
      Prod.ext (edgeLiftNeighbor_fst G a f x) rfl
    have hadj : G.edgeLift.Adj (a, f) (x, f') :=
      heq ▸ (edgeLift_adj_edgeLiftNeighbor G a f x).mpr h
    have hf' : ∀ e : G.edgeSet,
        f' e = if (e : Sym2 V) = s(a, x) then !f e else f e := fun e ↦ by
      dsimp [f']
      split_ifs with he
      · exact edgeLiftNeighbor_snd_eq G a f x he
      · exact edgeLiftNeighbor_snd_ne G a f x he
    refine ⟨g, .cons hadj p, ?_, ?_, fun e ↦ ?_, fun i e ↦ ?_⟩
    · rw [Walk.length_cons, Walk.length_cons, hlen]
    · rw [Walk.map_cons, hmap]; rfl
    · rw [hend e, hf' e, Walk.edges_cons, bool_xor_decide_cons]
    · cases i with
      | zero => simp
      | succ i =>
        rw [Walk.getVert_cons_succ, hgv i e, hf' e, Walk.edges_cons, List.take_succ_cons,
          bool_xor_decide_cons]

private lemma edgeLift_walk_end_apply {G : SimpleGraph V} {x y : V × (G.edgeSet → Bool)}
    [DecidableEq V] (w : G.edgeLift.Walk x y) (e : G.edgeSet) :
    y.2 e =
      Bool.xor (x.2 e) (decide ((w.map G.edgeLiftProj).edges.count (e : Sym2 V) % 2 = 1)) := by
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : b.2 e = if (e : Sym2 V) = s(a.1, b.1) then !a.2 e else a.2 e := by
      split_ifs with he
      · exact (((edgeLift_adj G a b).mp hab).2 e).1 he
      · exact (((edgeLift_adj G a b).mp hab).2 e).2 he
    have hedges : ((Walk.cons hab q).map G.edgeLiftProj).edges =
        s(a.1, b.1) :: (q.map G.edgeLiftProj).edges := rfl
    rw [ih, hstep, hedges, bool_xor_decide_cons]

private lemma sum_count_toFinset_eq_length {α : Type*} [DecidableEq α] (l : List α) :
    ∑ a ∈ l.toFinset, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.toFinset_cons, List.length_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      calc ∑ a ∈ xs.toFinset, (x :: xs).count a
          = ∑ a ∈ xs.toFinset, (xs.count a + if a = x then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [List.count_cons]
            by_cases hax : a = x
            · subst hax; simp
            · simp [hax, beq_false_of_ne (Ne.symm hax)]
        _ = (∑ a ∈ xs.toFinset, xs.count a) + ∑ a ∈ xs.toFinset, (if a = x then 1 else 0) :=
            Finset.sum_add_distrib
        _ = xs.length + 1 := by simp [ih, hx]
    · rw [Finset.sum_insert hx]
      have h0 : xs.count x = 0 := List.count_eq_zero.mpr (fun h ↦ hx (List.mem_toFinset.mpr h))
      have htail : ∑ a ∈ xs.toFinset, (x :: xs).count a = ∑ a ∈ xs.toFinset, xs.count a :=
        Finset.sum_congr rfl fun a ha ↦ by
          have hne : x ≠ a := fun h ↦ hx (h.symm ▸ ha)
          rw [List.count_cons]
          simp [beq_iff_eq, hne]
      rw [List.count_cons_self, h0, htail, ih, Nat.add_comm]

private lemma exists_cycle_double_length_of_isCycle {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ (p : V × (G.edgeSet → Bool)) (cyc : G.edgeLift.Walk p p),
      cyc.IsCycle ∧ cyc.length = 2 * c.length := by
  classical
  let f₀ : G.edgeSet → Bool := fun _ ↦ false
  obtain ⟨f₁, p₁, hp₁_len, hp₁_map, hf₁_end, hp₁_gv⟩ := exists_edgeLiftWalk c f₀
  obtain ⟨f₂, p₂, hp₂_len, hp₂_map, hf₂_end, hp₂_gv⟩ := exists_edgeLiftWalk c f₁
  have hend : f₂ = f₀ := by
    ext e
    rw [hf₂_end e, hf₁_end e]
    cases decide (c.edges.count (e : Sym2 V) % 2 = 1) <;> simp [f₀]
  let cyc : G.edgeLift.Walk (v, f₀) (v, f₀) := (p₁.append p₂).copy rfl (Prod.ext rfl hend)
  have hcyc_len : cyc.length = 2 * c.length := by
    simp [cyc, Walk.length_copy, Walk.length_append, hp₁_len, hp₂_len, two_mul]
  have hcyc3 : 3 ≤ cyc.length := by have := hc.three_le_length; omega
  have hdiff : ∀ i : ℕ, i ≤ c.length → (p₁.getVert i).2 ≠ (p₂.getVert i).2 := fun i hi heq ↦ by
    by_cases hil : i < c.length
    · have hdrop_ne : c.edges.drop i ≠ [] := by
        intro hemp
        have hl := congrArg List.length hemp
        rw [List.length_drop, Walk.length_edges, List.length_nil] at hl
        omega
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
      have he₀_c : e₀ ∈ c.edges := List.mem_of_mem_drop he₀
      have he₀_G : e₀ ∈ G.edgeSet := c.edges_subset_edgeSet he₀_c
      have hnot_take : e₀ ∉ c.edges.take i := by
        have hnd : (c.edges.take i ++ c.edges.drop i).Nodup := by
          rw [List.take_append_drop]; exact hc.isTrail.edges_nodup
        exact fun hmem ↦ (List.nodup_append.mp hnd).2.2 e₀ hmem e₀ he₀ rfl
      have hcnt_c : c.edges.count e₀ = 1 := hc.isTrail.count_edges_eq_one he₀_c
      have hcnt_t : (c.edges.take i).count e₀ = 0 := List.count_eq_zero.mpr hnot_take
      have hval := congrFun heq ⟨e₀, he₀_G⟩
      rw [hp₁_gv i ⟨e₀, he₀_G⟩, hp₂_gv i ⟨e₀, he₀_G⟩, hf₁_end ⟨e₀, he₀_G⟩] at hval
      simp only [hcnt_c, hcnt_t] at hval
      simp [f₀] at hval
    · have hil' : i = c.length := le_antisymm hi (le_of_not_gt hil)
      subst hil'
      have hc_ne : c.edges ≠ [] := by
        intro hemp
        have hl := congrArg List.length hemp
        rw [Walk.length_edges, List.length_nil] at hl
        have := hc.three_le_length
        omega
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hc_ne
      have he₀_G : e₀ ∈ G.edgeSet := c.edges_subset_edgeSet he₀
      have h1 : (p₁.getVert c.length).2 ⟨e₀, he₀_G⟩ = f₁ ⟨e₀, he₀_G⟩ := by
        rw [← hp₁_len, Walk.getVert_length]
      have h2 : (p₂.getVert c.length).2 ⟨e₀, he₀_G⟩ = f₂ ⟨e₀, he₀_G⟩ := by
        rw [← hp₂_len, Walk.getVert_length]
      have hcnt_c : c.edges.count e₀ = 1 := hc.isTrail.count_edges_eq_one he₀
      have hval := congrFun heq ⟨e₀, he₀_G⟩
      rw [h1, h2, hf₂_end ⟨e₀, he₀_G⟩, hf₁_end ⟨e₀, he₀_G⟩] at hval
      simp only [hcnt_c] at hval
      simp [f₀] at hval
  have hcyc_tail : cyc.tail.IsPath := by
    rw [Walk.isPath_def,
      Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega))]
    have hsupp_eq : cyc.support.tail = p₁.support.tail ++ p₂.support.tail := by
      simp only [cyc, Walk.support_copy, Walk.support_append]
      exact List.tail_append_of_ne_nil p₁.support_ne_nil
    rw [hsupp_eq, List.nodup_append]
    have hnd_fn : ∀ {g₀ g₁ : G.edgeSet → Bool} (p : G.edgeLift.Walk (v, g₀) (v, g₁)),
        p.map G.edgeLiftProj = c → p.support.tail.Nodup := fun p hpmap ↦ by
      refine List.Nodup.of_map Prod.fst ?_
      have hp_supp : (p.map G.edgeLiftProj).support = c.support := congrArg Walk.support hpmap
      rw [Walk.support_map] at hp_supp
      have hp_tail : (p.support.map G.edgeLiftProj).tail = c.support.tail :=
        congrArg List.tail hp_supp
      rw [← List.map_tail] at hp_tail
      have hmap_eq : p.support.tail.map Prod.fst = p.support.tail.map G.edgeLiftProj := rfl
      rw [hmap_eq, hp_tail]
      exact hc.support_nodup
    refine ⟨hnd_fn p₁ hp₁_map, hnd_fn p₂ hp₂_map, fun x hx1 y hx2 heq ↦ ?_⟩
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hx1
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hx2
    have hi1 : i + 1 ≤ c.length := by
      simp only [List.length_tail, Walk.length_support, hp₁_len] at hi_len; omega
    have hj1 : j + 1 ≤ c.length := by
      simp only [List.length_tail, Walk.length_support, hp₂_len] at hj_len; omega
    have hx1_gv : p₁.getVert (i + 1) = x := by
      rw [Walk.getVert_eq_support_getElem p₁ (hp₁_len.symm ▸ hi1), ← hi_eq, List.getElem_tail]
    have hx2_gv : p₂.getVert (j + 1) = y := by
      rw [Walk.getVert_eq_support_getElem p₂ (hp₂_len.symm ▸ hj1), ← hj_eq, List.getElem_tail]
    have hp₁_fst : (p₁.getVert (i + 1)).1 = c.getVert (i + 1) := by
      have h := congrArg (fun q ↦ q.getVert (i + 1)) hp₁_map
      rwa [Walk.getVert_map] at h
    have hp₂_fst : (p₂.getVert (j + 1)).1 = c.getVert (j + 1) := by
      have h := congrArg (fun q ↦ q.getVert (j + 1)) hp₂_map
      rwa [Walk.getVert_map] at h
    have hfst : c.getVert (i + 1) = c.getVert (j + 1) := by
      rw [← hp₁_fst, ← hp₂_fst, hx1_gv, hx2_gv, heq]
    have hi_c : i < c.support.tail.length := by
      rw [List.length_tail, c.length_support]; omega
    have hj_c : j < c.support.tail.length := by
      rw [List.length_tail, c.length_support]; omega
    have hget_c : c.support.tail[i]'hi_c = c.support.tail[j]'hj_c := by
      rw [List.getElem_tail, List.getElem_tail,
        Walk.support_getElem_eq_getVert c, Walk.support_getElem_eq_getVert c, hfst]
    have hij_fin : (⟨i, hi_c⟩ : Fin c.support.tail.length) = ⟨j, hj_c⟩ :=
      (List.nodup_iff_injective_getElem.mp hc.support_nodup) hget_c
    have hij : i = j := congrArg Fin.val hij_fin
    subst hij
    exact hdiff (i + 1) hi1 (congrArg Prod.snd (hx1_gv.trans (heq.trans hx2_gv.symm)))
  exact ⟨(v, f₀), cyc, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hcyc_tail, hcyc3⟩, hcyc_len⟩

/-- `G.edgeLift` is acyclic if and only if `G` is acyclic. -/
theorem edgeLift_isAcyclic_iff (G : SimpleGraph V) :
    G.edgeLift.IsAcyclic ↔ G.IsAcyclic := by
  constructor
  · intro hL v c hc
    obtain ⟨_, cyc, hcyc, _⟩ := exists_cycle_double_length_of_isCycle hc
    exact hL cyc hcyc
  · intro hG p c hc
    have hchain : List.IsChain (· ≠ ·) (c.map G.edgeLiftProj).edges :=
      isChain_map_edgeLiftProj c hc.isTrail.edges_nodup.isChain
    have hpath : (c.map G.edgeLiftProj).IsPath := (hG.isPath_iff_isChain _).mpr hchain
    have hlen0 : (c.map G.edgeLiftProj).length = 0 :=
      Walk.Nil.length_eq_zero (Walk.isPath_iff_nil.mp hpath)
    rw [Walk.length_map] at hlen0
    have hc3 := hc.three_le_length
    omega

/-- **Exact girth doubling under edge lift**: `G.edgeLift.egirth = 2 * G.egirth` in `ℕ∞` for every
simple graph `G`. -/
theorem edgeLift_egirth (G : SimpleGraph V) :
    G.edgeLift.egirth = 2 * G.egirth := by
  by_cases hacyc : G.IsAcyclic
  · have hL : G.edgeLift.IsAcyclic := (edgeLift_isAcyclic_iff G).mpr hacyc
    rw [hacyc.egirth_eq_top, hL.egirth_eq_top, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
  · obtain ⟨v, c₀, hc₀, hc₀_len⟩ := exists_egirth_eq_length.mpr hacyc
    refine le_antisymm ?_ ?_
    · obtain ⟨_, cyc, hcyc, hlen_cyc⟩ := exists_cycle_double_length_of_isCycle hc₀
      calc G.edgeLift.egirth ≤ (cyc.length : ℕ∞) := hcyc.egirth_le_length
        _ = 2 * (c₀.length : ℕ∞) := by rw [hlen_cyc]; push_cast; rfl
        _ = 2 * G.egirth := by rw [hc₀_len]
    · rw [le_egirth]
      intro p c hc
      classical
      let r := c.map G.edgeLiftProj
      have hpar : ∀ e : G.edgeSet, r.edges.count (e : Sym2 V) % 2 = 0 := fun e ↦ by
        have h := edgeLift_walk_end_apply c e
        rcases Nat.mod_two_eq_zero_or_one (r.edges.count (e : Sym2 V)) with h0 | h1
        · exact h0
        · exfalso
          cases hp2 : p.2 e <;> simp_all [r]
      have htwo_le : ∀ e ∈ r.edges.toFinset, 2 ≤ r.edges.count e := fun e he ↦ by
        have hmem : e ∈ r.edges := List.mem_toFinset.mp he
        have hpos : 0 < r.edges.count e := List.count_pos_iff.mpr hmem
        have heven : r.edges.count e % 2 = 0 := hpar ⟨e, r.edges_subset_edgeSet hmem⟩
        omega
      have hcard_le : 2 * r.edges.toFinset.card ≤ c.length := by
        calc 2 * r.edges.toFinset.card = ∑ _e ∈ r.edges.toFinset, 2 := by
              simp [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ e ∈ r.edges.toFinset, r.edges.count e := Finset.sum_le_sum htwo_le
          _ = r.edges.length := sum_count_toFinset_eq_length r.edges
          _ = c.length := by rw [Walk.length_edges, Walk.length_map]
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (r.edges.toFinset : Set (Sym2 V))
      have hH_le : H ≤ G := fun a b hab ↦ by
        rw [fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at hab
        exact G.mem_edgeSet.mp (r.edges_subset_edgeSet hab.1)
      have hH_edgeSet : H.edgeSet = (r.edges.toFinset : Set (Sym2 V)) := by
        rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
        intro e he hdiag
        rw [Finset.mem_coe, List.mem_toFinset] at he
        exact G.not_isDiag_of_mem_edgeSet (r.edges_subset_edgeSet he) hdiag
      have hH_not_acyc : ¬ H.IsAcyclic := by
        intro hHa
        have hrH : ∀ e ∈ r.edges, e ∈ H.edgeSet := fun e he ↦ by
          rw [hH_edgeSet, Finset.mem_coe, List.mem_toFinset]; exact he
        let rH := r.transfer H hrH
        have hchain_r : List.IsChain (· ≠ ·) r.edges :=
          isChain_map_edgeLiftProj c hc.isTrail.edges_nodup.isChain
        have hchain_rH : List.IsChain (· ≠ ·) rH.edges := by
          rw [Walk.edges_transfer]; exact hchain_r
        have hpath_rH : rH.IsPath := (hHa.isPath_iff_isChain rH).mpr hchain_rH
        have hlen0 : rH.length = 0 := Walk.Nil.length_eq_zero (Walk.isPath_iff_nil.mp hpath_rH)
        have hr_len : rH.length = c.length := by
          rw [Walk.length_transfer, Walk.length_map]
        have hc3 := hc.three_le_length
        omega
      obtain ⟨w₀, γ, hγ⟩ := not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
      let _ : Fintype H.edgeSet := Set.Finite.fintype (by
        rw [hH_edgeSet]; exact r.edges.toFinset.finite_toSet)
      have hH_card : H.edgeFinset.card = r.edges.toFinset.card := by
        have hset : H.edgeFinset = r.edges.toFinset := by
          ext e; simp [mem_edgeFinset, hH_edgeSet]
        rw [hset]
      have hγ_le_edges : γ.length ≤ r.edges.toFinset.card := by
        rw [← hH_card]; exact hγ.isTrail.length_le_card_edgeFinset
      have hg_le : G.egirth ≤ (γ.length : ℕ∞) := by simpa using (hγ.mapLe hH_le).egirth_le_length
      calc 2 * G.egirth ≤ 2 * (γ.length : ℕ∞) := mul_le_mul_right hg_le 2
        _ ≤ 2 * (r.edges.toFinset.card : ℕ∞) := by
            exact_mod_cast Nat.mul_le_mul_left 2 hγ_le_edges
        _ ≤ (c.length : ℕ∞) := by exact_mod_cast hcard_le

end EdgeLiftGirth

/-! ### 3. Iterated Edge Lifts and Universal High-Girth Regular Families -/

section IteratedEdgeLift

universe u

/-- Iterated binary edge lift of a simple graph `G : SimpleGraph V`, returning a sigma pair
`⟨W, H⟩` with `W : Type u` and `H : SimpleGraph W`. -/
def iterEdgeLift {V : Type u} (G : SimpleGraph V) : ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | n + 1 => ⟨(G.iterEdgeLift n).1 × ((G.iterEdgeLift n).2.edgeSet → Bool),
      (G.iterEdgeLift n).2.edgeLift⟩

/-- Base case of `SimpleGraph.iterEdgeLift`. -/
@[simp]
lemma iterEdgeLift_zero {V : Type u} (G : SimpleGraph V) :
    G.iterEdgeLift 0 = ⟨V, G⟩ := rfl

/-- Recursive step of `SimpleGraph.iterEdgeLift`. -/
@[simp]
lemma iterEdgeLift_succ {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    G.iterEdgeLift (n + 1) =
      ⟨(G.iterEdgeLift n).1 × ((G.iterEdgeLift n).2.edgeSet → Bool),
        (G.iterEdgeLift n).2.edgeLift⟩ := rfl

/-- Finiteness of the vertex type is preserved by `SimpleGraph.iterEdgeLift`. -/
theorem finite_iterEdgeLift {V : Type u} (G : SimpleGraph V) [Finite V] (n : ℕ) :
    Finite (G.iterEdgeLift n).1 := by
  induction n with
  | zero => exact ‹Finite V›
  | succ n ih =>
    rw [iterEdgeLift_succ]
    have _ : Finite (G.iterEdgeLift n).1 := ih
    have _ : Finite (G.iterEdgeLift n).2.edgeSet := Subtype.finite
    exact inferInstance

/-- Nonemptiness of the vertex type is preserved by `SimpleGraph.iterEdgeLift`. -/
theorem nonempty_iterEdgeLift {V : Type u} (G : SimpleGraph V) [Nonempty V] (n : ℕ) :
    Nonempty (G.iterEdgeLift n).1 := by
  induction n with
  | zero => exact ‹Nonempty V›
  | succ n ih => exact ⟨(Classical.arbitrary _, fun _ ↦ false)⟩

/-- Local finiteness is preserved by `SimpleGraph.iterEdgeLift`. -/
@[instance_reducible]
noncomputable def instLocallyFiniteIterEdgeLift {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] : ∀ n : ℕ, (G.iterEdgeLift n).2.LocallyFinite
  | 0 => ‹G.LocallyFinite›
  | n + 1 => fun p ↦
    let _ := instLocallyFiniteIterEdgeLift G n
    instFintypeNeighborSetEdgeLift (G.iterEdgeLift n).2 p

/-- `k`-regularity is preserved by `SimpleGraph.iterEdgeLift`. -/
theorem isRegularOfDegree_iterEdgeLift {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    ∀ (n : ℕ) [(G.iterEdgeLift n).2.LocallyFinite],
      (G.iterEdgeLift n).2.IsRegularOfDegree k
  | 0, hloc => fun (v : V) ↦ by
    have h1 : @SimpleGraph.degree _ (G.iterEdgeLift 0).2 v (hloc v) =
        ((G.iterEdgeLift 0).2.neighborSet v).ncard :=
      (@ncard_neighborSet _ (G.iterEdgeLift 0).2 v (hloc v)).symm
    have h2 : (G.neighborSet v).ncard = k := by
      rw [G.ncard_neighborSet]
      exact hreg.degree_eq v
    exact h1.trans h2
  | n + 1, hloc =>
    let _ := instLocallyFiniteIterEdgeLift G n
    @IsRegularOfDegree.edgeLift _ (G.iterEdgeLift n).2 (instLocallyFiniteIterEdgeLift G n) k
      (isRegularOfDegree_iterEdgeLift hreg n) hloc

/-- Vertex cardinality is nondecreasing along `SimpleGraph.iterEdgeLift`. -/
theorem card_le_card_iterEdgeLift {V : Type u} (G : SimpleGraph V) [Finite V] :
    ∀ (n : ℕ) [Fintype V] [Fintype (G.iterEdgeLift n).1],
      Fintype.card V ≤ Fintype.card (G.iterEdgeLift n).1
  | 0, _, _ => by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact le_rfl
  | n + 1, _, _ => by
    classical
    have _ : Finite (G.iterEdgeLift n).1 := finite_iterEdgeLift G n
    let _ : Fintype (G.iterEdgeLift n).1 := Fintype.ofFinite _
    have _ : Finite (G.iterEdgeLift n).2.edgeSet := Subtype.finite
    let _ : Fintype ((G.iterEdgeLift n).2.edgeSet → Bool) := Fintype.ofFinite _
    have ih := card_le_card_iterEdgeLift G n
    have hne : Nonempty ((G.iterEdgeLift n).2.edgeSet → Bool) := ⟨fun _ ↦ false⟩
    have hstep : Fintype.card (G.iterEdgeLift n).1 ≤ Fintype.card (G.iterEdgeLift (n + 1)).1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card (G.iterEdgeLift n).1 ≤
        Nat.card ((G.iterEdgeLift n).1 × ((G.iterEdgeLift n).2.edgeSet → Bool))
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Nat.le_mul_of_pos_right _ Fintype.card_pos
    exact ih.trans hstep

private lemma ne_bot_iterEdgeLift {V : Type u} {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ∀ n : ℕ, (G.iterEdgeLift n).2 ≠ ⊥
  | 0 => hne
  | n + 1 => fun hbot ↦ by
    obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp (ne_bot_iterEdgeLift hne n)
    have hadj' : (G.iterEdgeLift (n + 1)).2.Adj (u, fun _ ↦ false)
        ((G.iterEdgeLift n).2.edgeLiftNeighbor u (fun _ ↦ false) v) :=
      (edgeLift_adj_edgeLiftNeighbor _ _ _ _).mpr hadj
    rw [hbot] at hadj'
    exact hadj'

/-- When `G` has at least one edge (`G ≠ ⊥`), `n` iterated edge lifts scale vertex count by at
least `2 ^ n`. -/
theorem two_pow_mul_card_le_card_iterEdgeLift {V : Type u} {G : SimpleGraph V} [Finite V]
    (hne : G ≠ ⊥) :
    ∀ (n : ℕ) [Fintype V] [Fintype (G.iterEdgeLift n).1],
      2 ^ n * Fintype.card V ≤ Fintype.card (G.iterEdgeLift n).1
  | 0, _, _ => by
    rw [pow_zero, one_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact le_rfl
  | n + 1, _, _ => by
    classical
    have _ : Finite (G.iterEdgeLift n).1 := finite_iterEdgeLift G n
    let _ : Fintype (G.iterEdgeLift n).1 := Fintype.ofFinite _
    have _ : Finite (G.iterEdgeLift n).2.edgeSet := Subtype.finite
    let _ : Fintype (G.iterEdgeLift n).2.edgeSet := Fintype.ofFinite _
    let _ : Fintype ((G.iterEdgeLift n).2.edgeSet → Bool) := Fintype.ofFinite _
    have ih := two_pow_mul_card_le_card_iterEdgeLift hne n
    obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp (ne_bot_iterEdgeLift hne n)
    have he_pos : 1 ≤ Fintype.card (G.iterEdgeLift n).2.edgeSet :=
      Fintype.card_pos_iff.mpr ⟨⟨s(u, v), hadj⟩⟩
    have hpow2 : 2 ≤ Fintype.card ((G.iterEdgeLift n).2.edgeSet → Bool) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        Nat.card_eq_fintype_card (α := (G.iterEdgeLift n).2.edgeSet)]
      exact Nat.le_self_pow (by omega) 2
    have hstep : 2 * Fintype.card (G.iterEdgeLift n).1 ≤
        Fintype.card (G.iterEdgeLift (n + 1)).1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change 2 * Nat.card (G.iterEdgeLift n).1 ≤
        Nat.card ((G.iterEdgeLift n).1 × ((G.iterEdgeLift n).2.edgeSet → Bool))
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
      exact Nat.mul_le_mul_left _ hpow2
    calc 2 ^ (n + 1) * Fintype.card V = 2 * (2 ^ n * Fintype.card V) := by ring
      _ ≤ 2 * Fintype.card (G.iterEdgeLift n).1 := Nat.mul_le_mul_left 2 ih
      _ ≤ Fintype.card (G.iterEdgeLift (n + 1)).1 := hstep

/-- Iterated girth doubling: `n` edge lifts multiply extended girth by `2 ^ n` in `ℕ∞`. -/
theorem egirth_iterEdgeLift {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    (G.iterEdgeLift n).2.egirth = (2 : ℕ∞) ^ n * G.egirth := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterEdgeLift_succ, edgeLift_egirth, ih, pow_succ', mul_assoc]

private def matchingGraph (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma ncard_neighborSet_matchingGraph (n : ℕ) (v : Fin n × Bool) :
    ((matchingGraph n).neighborSet v).ncard = 1 := by
  have hset : (matchingGraph n).neighborSet v = {(v.1, !v.2)} := by
    ext w
    simp only [mem_neighborSet, Set.mem_singleton_iff, matchingGraph]
    refine ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1.symm ?_, fun hw ↦ ?_⟩
    · cases hv2 : v.2 <;> cases hw2 : w.2 <;> simp_all
    · rw [hw]; exact ⟨rfl, (Bool.not_ne_self v.2).symm⟩
  rw [hset, Set.ncard_singleton]

private lemma isAcyclic_matchingGraph (n : ℕ) : (matchingGraph n).IsAcyclic := by
  intro v c hc
  have hfirst : ∀ {x y : Fin n × Bool} (q : (matchingGraph n).Walk x y),
      ∀ z ∈ q.support, z.1 = x.1 := fun q z hz ↦ by
    induction q with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
    | @cons a b d hab q' ih =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · exact (ih hz').trans hab.1.symm
  classical
  have hsub : c.support.tail.toFinset ⊆ {(v.1, false), (v.1, true)} := fun z hz ↦ by
    have hz1 := hfirst c z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
    cases hz2 : z.2 <;> simp [Prod.ext_iff, hz1, hz2]
  have hlen : c.support.tail.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hc.support_nodup]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h3 := hc.three_le_length
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]; omega
  omega

private lemma exists_regular_egirth_ge_zero (k g : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      k + 1 ≤ Fintype.card W ∧ H.IsRegularOfDegree 0 ∧ (3 * g : ℕ∞) ≤ H.egirth := by
  classical
  let H : SimpleGraph (Fin (k + 1)) := ⊥
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  refine ⟨Fin (k + 1), inferInstance, ⟨0⟩, H, inferInstance, by simp, fun v ↦ by simp [H], ?_⟩
  rw [egirth_bot]
  exact le_top

private lemma exists_regular_egirth_ge_one (k g : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      k + 1 ≤ Fintype.card W ∧ H.IsRegularOfDegree 1 ∧ (3 * g : ℕ∞) ≤ H.egirth := by
  classical
  let H := matchingGraph (k + 1)
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  refine ⟨Fin (k + 1) × Bool, inferInstance, ⟨(0, false)⟩, H, inferInstance, ?_, fun v ↦ ?_, ?_⟩
  · simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · rw [← H.ncard_neighborSet]
    exact ncard_neighborSet_matchingGraph (k + 1) v
  · rw [(isAcyclic_matchingGraph (k + 1)).egirth_eq_top]
    exact le_top

private lemma exists_regular_egirth_ge_two_le (k d g : ℕ) (hd : 2 ≤ d) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      k + 1 ≤ Fintype.card W ∧ H.IsRegularOfDegree d ∧ (3 * g : ℕ∞) ≤ H.egirth := by
  classical
  set n := max k (Nat.clog 2 g)
  let G₀ : SimpleGraph (Fin (d + 1)) := ⊤
  have hG₀_ne : G₀ ≠ ⊥ := ne_bot_iff_exists_adj.mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [G₀, Fin.ext_iff]⟩
  have _ : Finite (G₀.iterEdgeLift n).1 := finite_iterEdgeLift G₀ n
  let instFin : Fintype (G₀.iterEdgeLift n).1 := Fintype.ofFinite _
  let instNe : Nonempty (G₀.iterEdgeLift n).1 := nonempty_iterEdgeLift G₀ n
  let instDec : DecidableRel (G₀.iterEdgeLift n).2.Adj := Classical.decRel _
  have h2 := two_pow_mul_card_le_card_iterEdgeLift hG₀_ne n
  have hcard_le : k + 1 ≤ Fintype.card (G₀.iterEdgeLift n).1 := by
    calc k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      _ ≤ 2 ^ n * Fintype.card (Fin (d + 1)) := Nat.le_mul_of_pos_right _ (by simp)
      _ ≤ Fintype.card (G₀.iterEdgeLift n).1 := h2
  have hreg_G₀ : G₀.IsRegularOfDegree d := fun v ↦ by simp [G₀, complete_graph_degree]
  have hreg_n : (G₀.iterEdgeLift n).2.IsRegularOfDegree d :=
    isRegularOfDegree_iterEdgeLift hreg_G₀ n
  have heg_n : (G₀.iterEdgeLift n).2.egirth = (2 : ℕ∞) ^ n * 3 := by
    rw [egirth_iterEdgeLift, egirth_top]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : 3 ≤ d + 1)
  have hg_le : (3 * g : ℕ∞) ≤ (G₀.iterEdgeLift n).2.egirth := by
    rw [heg_n]
    have hgk_le : g ≤ 2 ^ n :=
      (Nat.le_pow_clog (by decide) g).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    exact_mod_cast (by calc 3 * g ≤ 3 * 2 ^ n := Nat.mul_le_mul_left 3 hgk_le
      _ = 2 ^ n * 3 := Nat.mul_comm _ _)
  exact ⟨(G₀.iterEdgeLift n).1, instFin, instNe, (G₀.iterEdgeLift n).2, instDec,
    hcard_le, hreg_n, hg_le⟩

private lemma exists_regular_egirth_ge_at (k d g : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      k + 1 ≤ Fintype.card W ∧ H.IsRegularOfDegree d ∧ (3 * g : ℕ∞) ≤ H.egirth :=
  match d with
  | 0 => exists_regular_egirth_ge_zero k g
  | 1 => exists_regular_egirth_ge_one k g
  | d' + 2 => exists_regular_egirth_ge_two_le k (d' + 2) g (by omega)

/-- **Universal high-girth regular graph family**: for arbitrary degree and girth target functions
`d g : ℕ → ℕ`, there exists a sequence of nonempty finite simple graphs `H k` on `V k` with at
least `k + 1` vertices, exact `d k`-regularity, and extended girth at least `3 * g k`. -/
theorem exists_family_regular_egirth_ge (d g : ℕ → ℕ) :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj),
      ∀ k, k + 1 ≤ Fintype.card (V k) ∧
        (H k).IsRegularOfDegree (d k) ∧
        (3 * g k : ℕ∞) ≤ (H k).egirth := by
  classical
  choose V instFin instNe H instDec hprop using fun k ↦ exists_regular_egirth_ge_at k (d k) (g k)
  exact ⟨V, instFin, instNe, H, instDec, hprop⟩

/-- Elementary bound `(d - 1) ^ t ≤ mooreBoundOdd d t` for all `d t : ℕ`. -/
theorem pow_sub_one_le_mooreBoundOdd (d t : ℕ) : (d - 1) ^ t ≤ mooreBoundOdd d t := by
  cases t with
  | zero => simp [mooreBoundOdd_zero_right]
  | succ m =>
    rw [mooreBoundOdd_def, Finset.sum_range_succ, pow_succ']
    have h1 : d - 1 ≤ d := Nat.sub_le d 1
    have h2 : (d - 1) ^ m ≤ ∑ k ∈ Finset.range m, (d - 1) ^ k + (d - 1) ^ m := Nat.le_add_left _ _
    calc (d - 1) * (d - 1) ^ m ≤ d * (d - 1) ^ m := Nat.mul_le_mul_right _ h1
      _ ≤ d * (∑ k ∈ Finset.range m, (d - 1) ^ k + (d - 1) ^ m) := Nat.mul_le_mul_left d h2
      _ ≤ 1 + d * (∑ k ∈ Finset.range m, (d - 1) ^ k + (d - 1) ^ m) := Nat.le_add_left _ _

/-- **Moore super-polynomial growth bound**: any nonempty finite `d`-regular graph of extended
girth at least `2 * t + 1` satisfies `(d - 1) ^ t ≤ Fintype.card V`. -/
theorem pow_sub_one_le_card_of_isRegularOfDegree_egirth {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d t : ℕ}
    (hreg : G.IsRegularOfDegree d) (hg : (2 * t + 1 : ℕ∞) ≤ G.egirth) :
    (d - 1) ^ t ≤ Fintype.card V :=
  (pow_sub_one_le_mooreBoundOdd d t).trans
    (mooreBoundOdd_le_card (fun v ↦ (hreg.degree_eq v).ge) hg)

/-- **Universal high-girth regular family with Moore growth**: produces a sequence `H k` of
nonempty finite `d k`-regular graphs of girth at least `3 * g k` satisfying both the general Moore
lower bound `(2 * t + 1 : ℕ∞) ≤ (H k).egirth → (d k - 1) ^ t ≤ Fintype.card (V k)` and the
direct super-polynomial growth lower bound `(d k - 1) ^ (g k) ≤ Fintype.card (V k)`. -/
theorem exists_family_regular_egirth_ge_with_moore (d g : ℕ → ℕ) :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj),
      ∀ k, k + 1 ≤ Fintype.card (V k) ∧
        (H k).IsRegularOfDegree (d k) ∧
        (3 * g k : ℕ∞) ≤ (H k).egirth ∧
        (∀ t : ℕ, (2 * t + 1 : ℕ∞) ≤ (H k).egirth → (d k - 1) ^ t ≤ Fintype.card (V k)) ∧
        (d k - 1) ^ g k ≤ Fintype.card (V k) := by
  obtain ⟨V, instFin, instNe, H, instDec, hprop⟩ := exists_family_regular_egirth_ge d g
  refine ⟨V, instFin, instNe, H, instDec, fun k ↦ ?_⟩
  obtain ⟨hk, hreg, hg⟩ := hprop k
  refine ⟨hk, hreg, hg, fun t ht ↦ pow_sub_one_le_card_of_isRegularOfDegree_egirth hreg ht, ?_⟩
  refine pow_sub_one_le_card_of_isRegularOfDegree_egirth hreg ?_
  by_cases hgk : g k = 0
  · rw [hgk]; simpa using le_trans (by decide : (1 : ℕ∞) ≤ 3) three_le_egirth
  · exact le_trans (by exact_mod_cast (by omega : 2 * g k + 1 ≤ 3 * g k)) hg

end IteratedEdgeLift

end SimpleGraph
