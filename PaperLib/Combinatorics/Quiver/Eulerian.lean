module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import PaperLib.Combinatorics.Quiver.Subpath
public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import TauCeti.Combinatorics.Quiver.Reachable

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Balanced Quivers and Directed Multigraph Eulerian Circuits

This module develops finite-degree sum formulas, active vertices, and directed Eulerian circuits
for finite quivers (directed multigraphs permitting self-loops and parallel arrows), building on
`Quiver.Path`, `Quiver.Path.toTotalList`, `Quiver.inDegree`, `Quiver.outDegree`,
`Quiver.IsBalanced`, and `TauCeti.Quiver.underlyingGraph`:

1. **Active vertices, finite degree sums, and Eulerian trails**: `Quiver.IsActive`,
   `Quiver.outDegree_eq_sum_card`, `Quiver.inDegree_eq_sum_card`, `Quiver.arrowCount`,
   `Quiver.IsEulerianTrail`, and `Quiver.HasEulerianCircuit`.
2. **Cut balance and reachability symmetry**: `Quiver.IsBalanced.sum_out_eq_sum_in`,
   `Quiver.IsBalanced.reachable_symm`, and `Quiver.IsBalanced.reachable_iff_underlyingGraph`.
3. **Euler's directed multigraph circuit theorem**: `Quiver.exists_closed_isEulerianTrail_iff`,
   `Quiver.hasEulerianCircuit_iff_of_isWeaklyConnected`, and nontrivial parallel-arrow and
   disconnected witnesses.

## Main declarations

* `Quiver.IsActive`, `Quiver.outDegree_eq_sum_card`, `Quiver.inDegree_eq_sum_card`,
  `Quiver.arrowCount`, `Quiver.IsEulerianTrail`, `Quiver.HasEulerianCircuit`
* `Quiver.IsBalanced.reachable_symm`, `Quiver.IsBalanced.reachable_iff_underlyingGraph`
* `Quiver.exists_closed_isEulerianTrail_iff`, `Quiver.hasEulerianCircuit_iff_of_isWeaklyConnected`
* `Quiver.ParallelTwoVertex`, `Quiver.exists_parallel_eulerian_witness`,
  `Quiver.DisconnectedBalancedVertex`, `Quiver.exists_disconnected_balanced_witness`
-/

@[expose] public section

open Finset

namespace Quiver

section Definitions

variable {V : Type*} [Quiver V]

/-- A vertex `u` of a quiver is active (non-isolated) if at least one arrow enters or leaves
`u` (including self-loops). -/
def IsActive (u : V) : Prop := ∃ v : V, Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u)

/-- Unfolding characterization of `Quiver.IsActive`. -/
lemma isActive_def (u : V) :
    IsActive u = ∃ v : V, Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u) := rfl

/-- A vertex `u` is active iff some vertex `v` is joined to `u` by an arrow in either
direction. -/
@[simp, grind =] theorem isActive_iff {u : V} :
    IsActive u ↔ ∃ v : V, Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u) := .rfl

/-- An outgoing arrow from `u` makes `u` active. -/
theorem IsActive.of_hom_left {u v : V} (e : u ⟶ v) : IsActive u := ⟨v, .inl ⟨e⟩⟩

/-- An incoming arrow into `u` makes `u` active. -/
theorem IsActive.of_hom_right {u v : V} (e : v ⟶ u) : IsActive u := ⟨v, .inr ⟨e⟩⟩

variable (V) in
/-- Every vertex of a quiver is active if and only if the quiver has no isolated vertices. -/
theorem hasNoIsolatedVertex_iff_forall_isActive :
    HasNoIsolatedVertex V ↔ ∀ u : V, IsActive u := by
  rw [hasNoIsolatedVertex_iff]
  refine forall_congr' fun u ↦ ?_
  constructor
  · rintro (⟨⟨v, e⟩⟩ | ⟨⟨v, e⟩⟩)
    · exact ⟨v, .inl ⟨e⟩⟩
    · exact ⟨v, .inr ⟨e⟩⟩
  · rintro ⟨v, h | h⟩
    · exact h.elim fun e ↦ .inl ⟨⟨v, e⟩⟩
    · exact h.elim fun e ↦ .inr ⟨⟨v, e⟩⟩

/-- Any arrow `e : u ⟶ v` (including a self-loop) witnesses weak reachability in
`TauCeti.Quiver.underlyingGraph V`. -/
theorem underlyingGraph_reachable_of_hom {u v : V} (e : u ⟶ v) :
    (TauCeti.Quiver.underlyingGraph V).Reachable u v := by
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (TauCeti.Quiver.underlyingGraph_adj_of_hom e huv)

/-- A directed walk `p : Path s t` in a quiver is an Eulerian trail if its traversed bundled
arrow list `p.toTotalList` is duplicate-free and contains every bundled arrow of the quiver. -/
def IsEulerianTrail {s t : V} (p : Path s t) : Prop :=
  p.toTotalList.Nodup ∧ ∀ a : Total V, a ∈ p.toTotalList

/-- Unfolding characterization of `Quiver.IsEulerianTrail`. -/
lemma isEulerianTrail_def {s t : V} (p : Path s t) :
    IsEulerianTrail p = (p.toTotalList.Nodup ∧ ∀ a : Total V, a ∈ p.toTotalList) := rfl

/-- Characterization of `Quiver.IsEulerianTrail` by duplicate-freeness and surjectivity of
`p.toTotalList`. -/
@[simp, grind =] theorem isEulerianTrail_iff {s t : V} {p : Path s t} :
    IsEulerianTrail p ↔ p.toTotalList.Nodup ∧ ∀ a : Total V, a ∈ p.toTotalList := .rfl

/-- An Eulerian trail traverses no arrow twice. -/
theorem IsEulerianTrail.nodup_toTotalList {s t : V} {p : Path s t} (h : IsEulerianTrail p) :
    p.toTotalList.Nodup := h.1

/-- An Eulerian trail traverses every arrow of the quiver. -/
theorem IsEulerianTrail.mem_toTotalList {s t : V} {p : Path s t} (h : IsEulerianTrail p)
    (a : Total V) : a ∈ p.toTotalList := h.2 a

end Definitions

/-- A quiver admits an Eulerian circuit if there exists a vertex `v` and a closed Eulerian trail
`p : Path v v`. -/
def HasEulerianCircuit (V : Type*) [Quiver V] : Prop :=
  ∃ (v : V) (p : Path v v), IsEulerianTrail p

/-- Unfolding characterization of `Quiver.HasEulerianCircuit`. -/
lemma hasEulerianCircuit_def (V : Type*) [Quiver V] :
    HasEulerianCircuit V = ∃ (v : V) (p : Path v v), IsEulerianTrail p := rfl

section TrailReachability

variable {V : Type*} [Quiver V]

/-- Every active vertex `u` is reachable by a directed path from the start vertex `s` of any
Eulerian trail `p : Path s t`. -/
theorem IsEulerianTrail.reachable_of_isActive {s t u : V} {p : Path s t}
    (hp : IsEulerianTrail p) (hu : IsActive u) : Reachable s u := by
  have hmem : ∀ {b x y : V} (e : x ⟶ y) {q : Path s b},
      (⟨x, y, e⟩ : Total V) ∈ q.toTotalList → Reachable s x := by
    intro b x y e q hq
    induction q with
    | nil => simp at hq
    | @cons a c q' f ih =>
      rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq' | hfe
      · exact ih hq'
      · cases hfe
        exact ⟨q'⟩
  rcases hu with ⟨v, hv⟩
  rcases hv with h | h
  · exact h.elim fun e ↦ hmem e (hp.mem_toTotalList ⟨u, v, e⟩)
  · exact h.elim fun e ↦ (hmem e (hp.mem_toTotalList ⟨v, u, e⟩)).trans e.reachable

/-- Every active vertex `u` lies in the same weakly connected component as the start vertex `s`
of any Eulerian trail `p : Path s t`. -/
theorem IsEulerianTrail.underlyingGraph_reachable_of_isActive {s t u : V} {p : Path s t}
    (hp : IsEulerianTrail p) (hu : IsActive u) :
    (TauCeti.Quiver.underlyingGraph V).Reachable s u := by
  suffices h : ∀ {w : V}, Reachable s w → (TauCeti.Quiver.underlyingGraph V).Reachable s w from
    h (hp.reachable_of_isActive hu)
  rintro w ⟨q⟩
  induction q with
  | nil => exact .refl s
  | @cons x y _ e ih =>
    by_cases hxy : x = y
    · exact hxy ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (TauCeti.Quiver.underlyingGraph_adj_of_hom e hxy))

end TrailReachability

section FiniteDegrees

universe u v

/-- Characterization of `Quiver.HasEulerianCircuit`. -/
@[simp, grind =] theorem hasEulerianCircuit_iff (V : Type*) [Quiver V] :
    HasEulerianCircuit V ↔ ∃ (v : V) (p : Path v v), IsEulerianTrail p := .rfl

/-- Scoped `Fintype` instance on bundled arrows `Quiver.Total V` of a locally finite quiver
over a finite vertex type. -/
scoped instance instFintypeTotal (V : Type u) [Quiver.{v} V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : Fintype (Total V) :=
  Fintype.ofEquiv (Σ u : V, Σ v : V, (u ⟶ v))
    { toFun := fun ⟨u, v, f⟩ ↦ ⟨u, v, f⟩
      invFun := fun ⟨u, v, f⟩ ↦ ⟨u, v, f⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

variable (V : Type u) [Quiver.{v} V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]

/-- In a finite quiver, `Quiver.outDegree V u` equals `∑ v : V, Fintype.card (u ⟶ v)`. -/
theorem outDegree_eq_sum_card (u : V) :
    outDegree V u = ∑ v : V, Fintype.card (u ⟶ v) := by
  rw [outDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- In a finite quiver, `Quiver.inDegree V u` equals `∑ v : V, Fintype.card (v ⟶ u)`. -/
theorem inDegree_eq_sum_card (u : V) :
    inDegree V u = ∑ v : V, Fintype.card (v ⟶ u) := by
  rw [inDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Total number of arrows in a finite quiver. -/
def arrowCount : ℕ := Fintype.card (Total V)

/-- Unfolding equation for `Quiver.arrowCount`. -/
lemma arrowCount_def : arrowCount V = Fintype.card (Total V) := rfl

/-- Total arrow count equals the sum of out-degrees across all vertices. -/
theorem sum_outDegree_eq_arrowCount : ∑ u : V, outDegree V u = arrowCount V := by
  have e : Total V ≃ Σ u : V, Σ v : V, (u ⟶ v) :=
    { toFun := fun ⟨u, v, f⟩ ↦ ⟨u, v, f⟩
      invFun := fun ⟨u, v, f⟩ ↦ ⟨u, v, f⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [arrowCount, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [outDegree_eq_sum_card, Fintype.card_sigma]

end FiniteDegrees

section WalkAndCutHelpers

private lemma target_mem_vertices_of_mem_toTotalList {V : Type*} [Quiver V]
    {s t x y : V} {e : x ⟶ y} {p : Path s t} (h : (⟨x, y, e⟩ : Total V) ∈ p.toTotalList) :
    y ∈ p.vertices := by
  induction p with
  | nil => simp at h
  | @cons a b p' f ih =>
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at h
    rw [Path.mem_vertices_cons]
    rcases h with h | h
    · exact .inl (ih h)
    · cases h
      exact .inr rfl

private lemma mem_vertices_left_of_mem_toTotalList {V : Type*} [Quiver V]
    {s t x y : V} {e : x ⟶ y} {p : Path s t} (h : (⟨x, y, e⟩ : Total V) ∈ p.toTotalList) :
    x ∈ p.vertices := by
  induction p with
  | nil => simp at h
  | @cons a b p' f ih =>
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at h
    rw [Path.mem_vertices_cons]
    rcases h with h | h
    · exact .inl (ih h)
    · cases h
      exact .inl p'.end_mem_vertices

private lemma not_mem_toTotalList_self_left_of_nodup_vertices {V : Type*} [Quiver V]
    {a b y : V} {r : Path a b} (hr : r.vertices.Nodup) (g : b ⟶ y) :
    (⟨b, y, g⟩ : Total V) ∉ r.toTotalList := by
  intro hmem
  cases r with
  | nil => simp at hmem
  | @cons u _ r' f =>
    rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hr
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hfe
    · exact hr.2.2 b (mem_vertices_left_of_mem_toTotalList hmem) b
        (List.mem_singleton_self b) rfl
    · cases hfe
      exact hr.2.2 b r'.end_mem_vertices b (List.mem_singleton_self b) rfl

private lemma nodup_toTotalList_of_nodup_vertices {V : Type*} [Quiver V]
    {s t : V} {p : Path s t} (hp : p.vertices.Nodup) : p.toTotalList.Nodup := by
  induction p with
  | nil => simp
  | @cons a b p' e ih =>
    rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hp
    rw [Path.toTotalList_cons, List.nodup_append]
    refine ⟨ih hp.1, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    rintro rfl
    have hb : b ∈ p'.vertices := target_mem_vertices_of_mem_toTotalList hx
    exact hp.2.2 b hb b (List.mem_singleton_self b) rfl

private lemma exists_simple_path_of_path {V : Type*} [Quiver V] {s t : V} (p : Path s t) :
    ∃ q : Path s t, q.vertices.Nodup := by
  classical
  induction p with
  | nil => exact ⟨Path.nil, by simp⟩
  | @cons a b p' e ih =>
    obtain ⟨q', hq'⟩ := ih
    by_cases hb : b ∈ q'.vertices
    · obtain ⟨q₁, q₂, hcomp⟩ := q'.exists_eq_comp_of_mem_vertices hb
      refine ⟨q₁, ?_⟩
      have hsub : List.Sublist q₁.vertices q'.vertices := by
        rw [hcomp, Path.vertices_comp]
        conv_lhs => rw [← q₁.dropLast_append_end_eq]
        exact List.Sublist.append (List.Sublist.refl _)
          (List.singleton_sublist.mpr q₂.start_mem_vertices)
      exact hq'.sublist hsub
    · refine ⟨q'.cons e, ?_⟩
      rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append]
      exact ⟨hq', List.nodup_singleton _, fun x hx y hy ↦ by
        rintro rfl
        rw [List.mem_singleton] at hy
        subst hy
        exact hb hx⟩

private lemma count_fst_toTotalList_add_ite_eq {V : Type*} [Quiver V] [DecidableEq V]
    {s t : V} (p : Path s t) (u : V) :
    (p.toTotalList.map Total.left).count u + (if u = t then 1 else 0) =
      (p.toTotalList.map Total.right).count u + (if u = s then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons y z p' e ih =>
    simp only [Path.toTotalList_cons, List.map_append, List.map_singleton,
      List.count_append, List.count_singleton, beq_iff_eq, eq_comm (b := u)]
    omega

private lemma mem_toTotalList_of_eulerian_degree {V : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] {v : V} (p : Path v v) (hp : IsEulerianTrail p) (u : V) :
    inDegree V u = outDegree V u := by
  classical
  cases nonempty_fintype V
  have _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have hcount : (p.toTotalList.map Total.left).count u =
      (p.toTotalList.map Total.right).count u := by
    have h := count_fst_toTotalList_add_ite_eq p u
    omega
  have huniv : p.toTotalList.toFinset = (univ : Finset (Total V)) := by
    ext a
    simp only [List.mem_toFinset, mem_univ, iff_true]
    exact hp.mem_toTotalList a
  have hfilter : ∀ (f : Total V → V),
      (p.toTotalList.map f).count u = #(univ.filter fun a : Total V ↦ f a = u) := by
    intro f
    rw [← huniv]
    have hfeq : p.toTotalList.toFinset.filter (fun a ↦ f a = u) =
        (p.toTotalList.filter fun a ↦ f a == u).toFinset := by
      ext a
      simp [beq_iff_eq]
    have hlen : ∀ l : List (Total V), (l.filter fun a ↦ f a == u).length = (l.map f).count u := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]
        split_ifs <;> simp [List.length_cons, ih]
    rw [hfeq, List.toFinset_card_of_nodup (hp.nodup_toTotalList.filter _), hlen]
  have hout : outDegree V u = #(univ.filter fun a : Total V ↦ a.left = u) := by
    rw [outDegree_eq_sum_card]
    have e : (Σ v' : V, (u ⟶ v')) ≃ { a : Total V // a.left = u } :=
      { toFun := fun ⟨v', f⟩ ↦ ⟨⟨u, v', f⟩, rfl⟩
        invFun := fun ⟨⟨x, v', f⟩, hx⟩ ↦ ⟨v', hx ▸ f⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨x, v', f⟩, hx⟩ ↦ by subst hx; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  have hin : inDegree V u = #(univ.filter fun a : Total V ↦ a.right = u) := by
    rw [inDegree_eq_sum_card]
    have e : (Σ v' : V, (v' ⟶ u)) ≃ { a : Total V // a.right = u } :=
      { toFun := fun ⟨v', f⟩ ↦ ⟨⟨v', u, f⟩, rfl⟩
        invFun := fun ⟨⟨v', y, f⟩, hy⟩ ↦ ⟨v', hy ▸ f⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨v', y, f⟩, hy⟩ ↦ by subst hy; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  rw [hin, hout, ← hfilter Total.right, ← hfilter Total.left, hcount]

private structure DeleteArrows (V : Type*) [Quiver V] (_F : Finset (Total V)) where
  val : V
  deriving DecidableEq

private instance instQuiverDeleteArrows {V : Type*} [Quiver V] (F : Finset (Total V)) :
    Quiver (DeleteArrows V F) where
  Hom u v := { e : u.val ⟶ v.val // (⟨u.val, v.val, e⟩ : Total V) ∉ F }

private instance instFintypeDeleteArrows {V : Type*} [Quiver V] [Fintype V]
    (F : Finset (Total V)) : Fintype (DeleteArrows V F) :=
  Fintype.ofEquiv V
    { toFun := DeleteArrows.mk
      invFun := DeleteArrows.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private instance instFiniteDeleteArrows {V : Type*} [Quiver V] [Finite V]
    (F : Finset (Total V)) : Finite (DeleteArrows V F) :=
  Finite.of_equiv V
    { toFun := DeleteArrows.mk
      invFun := DeleteArrows.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private noncomputable instance instFintypeHomDeleteArrows {V : Type*} [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] (F : Finset (Total V)) (u v : DeleteArrows V F) :
    Fintype (u ⟶ v) := by
  classical
  exact inferInstanceAs (Fintype { e : u.val ⟶ v.val // (⟨u.val, v.val, e⟩ : Total V) ∉ F })

private instance instFiniteHomDeleteArrows {V : Type*} [Quiver V]
    [∀ u v : V, Finite (u ⟶ v)] (F : Finset (Total V)) (u v : DeleteArrows V F) :
    Finite (u ⟶ v) :=
  inferInstanceAs (Finite { e : u.val ⟶ v.val // (⟨u.val, v.val, e⟩ : Total V) ∉ F })

private def liftDeletePath {V : Type*} [Quiver V] (F : Finset (Total V)) :
    ∀ {a b : DeleteArrows V F}, Path a b → Path a.val b.val
  | _, _, .nil => .nil
  | _, _, .cons p e => (liftDeletePath F p).cons e.1

private lemma length_liftDeletePath {V : Type*} [Quiver V] (F : Finset (Total V))
    {a b : DeleteArrows V F} (p : Path a b) :
    (liftDeletePath F p).length = p.length := by
  induction p with
  | nil => simp [liftDeletePath]
  | cons p e ih => simp [liftDeletePath, ih]

private lemma toTotalList_liftDeletePath {V : Type*} [Quiver V] (F : Finset (Total V))
    {a b : DeleteArrows V F} (p : Path a b) :
    (liftDeletePath F p).toTotalList =
      p.toTotalList.map fun ⟨x, y, e⟩ ↦ (⟨x.val, y.val, e.1⟩ : Total V) := by
  induction p with
  | nil => simp [liftDeletePath]
  | cons p e ih => simp [liftDeletePath, ih]

private lemma notMem_of_mem_toTotalList_liftDeletePath {V : Type*} [Quiver V]
    (F : Finset (Total V)) {a b : DeleteArrows V F} (p : Path a b)
    {x : Total V} (hx : x ∈ (liftDeletePath F p).toTotalList) : x ∉ F := by
  rw [toTotalList_liftDeletePath, List.mem_map] at hx
  obtain ⟨⟨u, v, e⟩, _, rfl⟩ := hx
  exact e.2

private lemma isBalanced_deleteArrows_closed {V : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] (hbal : IsBalanced V) {v : V} (p : Path v v)
    (hp : p.toTotalList.Nodup) (F : Finset (Total V))
    (hF : ∀ a, a ∈ F ↔ a ∈ p.toTotalList) :
    IsBalanced (DeleteArrows V F) := by
  classical
  cases nonempty_fintype V
  have _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  rw [isBalanced_iff]
  rintro ⟨u⟩
  have hcut : ∀ (P : Total V → Prop) [DecidablePred P],
      #{ a : Total V | a ∉ F ∧ P a } + #{ a : Total V | a ∈ F ∧ P a } =
        #{ a : Total V | P a } := by
    intro P _
    have hdisj : Disjoint (univ.filter fun a : Total V ↦ a ∉ F ∧ P a)
        (univ.filter fun a : Total V ↦ a ∈ F ∧ P a) :=
      Finset.disjoint_left.mpr fun a ha hb ↦ by
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact ha.1 hb.1
    have hunion : (univ.filter fun a : Total V ↦ a ∉ F ∧ P a) ∪
        (univ.filter fun a : Total V ↦ a ∈ F ∧ P a) = univ.filter P := by
      ext a
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hout_del : outDegree (DeleteArrows V F) ⟨u⟩ =
      #{ a : Total V | a ∉ F ∧ a.left = u } := by
    rw [outDegree_eq_sum_card]
    have e : (Σ w : DeleteArrows V F, (⟨u⟩ : DeleteArrows V F) ⟶ w) ≃
        { a : Total V // a ∉ F ∧ a.left = u } :=
      { toFun := fun ⟨w, f⟩ ↦ ⟨⟨u, w.val, f.1⟩, f.2, rfl⟩
        invFun := fun ⟨⟨x, w, f⟩, hf, hx⟩ ↦ ⟨⟨w⟩, ⟨hx ▸ f, by subst hx; exact hf⟩⟩
        left_inv := fun ⟨⟨_⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨x, w, f⟩, hf, hx⟩ ↦ by subst hx; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  have hin_del : inDegree (DeleteArrows V F) ⟨u⟩ =
      #{ a : Total V | a ∉ F ∧ a.right = u } := by
    rw [inDegree_eq_sum_card]
    have e : (Σ w : DeleteArrows V F, w ⟶ (⟨u⟩ : DeleteArrows V F)) ≃
        { a : Total V // a ∉ F ∧ a.right = u } :=
      { toFun := fun ⟨w, f⟩ ↦ ⟨⟨w.val, u, f.1⟩, f.2, rfl⟩
        invFun := fun ⟨⟨w, y, f⟩, hf, hy⟩ ↦ ⟨⟨w⟩, ⟨hy ▸ f, by subst hy; exact hf⟩⟩
        left_inv := fun ⟨⟨_⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨w, y, f⟩, hf, hy⟩ ↦ by subst hy; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  have hout_orig : outDegree V u = #{ a : Total V | a.left = u } := by
    rw [outDegree_eq_sum_card]
    have e : (Σ w : V, (u ⟶ w)) ≃ { a : Total V // a.left = u } :=
      { toFun := fun ⟨w, f⟩ ↦ ⟨⟨u, w, f⟩, rfl⟩
        invFun := fun ⟨⟨x, w, f⟩, hx⟩ ↦ ⟨w, hx ▸ f⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨x, w, f⟩, hx⟩ ↦ by subst hx; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  have hin_orig : inDegree V u = #{ a : Total V | a.right = u } := by
    rw [inDegree_eq_sum_card]
    have e : (Σ w : V, (w ⟶ u)) ≃ { a : Total V // a.right = u } :=
      { toFun := fun ⟨w, f⟩ ↦ ⟨⟨w, u, f⟩, rfl⟩
        invFun := fun ⟨⟨w, y, f⟩, hy⟩ ↦ ⟨w, hy ▸ f⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨w, y, f⟩, hy⟩ ↦ by subst hy; rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_subtype]
  have hF_count : ∀ (f : Total V → V),
      #{ a : Total V | a ∈ F ∧ f a = u } = (p.toTotalList.map f).count u := by
    intro f
    have hfeq : univ.filter (fun a : Total V ↦ a ∈ F ∧ f a = u) =
        (p.toTotalList.filter fun a ↦ f a == u).toFinset := by
      ext a
      simp [hF a, beq_iff_eq, and_comm]
    have hlen : ∀ l : List (Total V), (l.filter fun a ↦ f a == u).length = (l.map f).count u := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]
        split_ifs <;> simp [List.length_cons, ih]
    rw [hfeq, List.toFinset_card_of_nodup (hp.filter _), hlen]
  have h1 := hcut (fun a : Total V ↦ a.left = u)
  have h2 := hcut (fun a : Total V ↦ a.right = u)
  have hFl := hF_count Total.left
  have hFr := hF_count Total.right
  have hcount := count_fst_toTotalList_add_ite_eq p u
  have hbalu := (isBalanced_iff V).mp hbal u
  rw [hout_orig] at hbalu
  rw [hin_orig] at hbalu
  rw [hout_del, hin_del]
  omega

end WalkAndCutHelpers

section BalanceReachability

/-- In a balanced finite quiver, the sum of out-degrees over any vertex subset equals the sum
of in-degrees, so outgoing cut arrows equal incoming cut arrows. -/
theorem IsBalanced.sum_out_eq_sum_in {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (hbal : IsBalanced V) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, Fintype.card (u ⟶ v) =
      ∑ u ∈ Sᶜ, ∑ v ∈ S, Fintype.card (u ⟶ v) := by
  have hS : ∑ u ∈ S, inDegree V u = ∑ u ∈ S, outDegree V u :=
    Finset.sum_congr rfl fun u _ ↦ (isBalanced_iff V).mp hbal u
  have hout : ∑ u ∈ S, outDegree V u =
      (∑ u ∈ S, ∑ v ∈ S, Fintype.card (u ⟶ v)) +
      (∑ u ∈ S, ∑ v ∈ Sᶜ, Fintype.card (u ⟶ v)) := by
    simp_rw [outDegree_eq_sum_card, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (Finset.sum_add_sum_compl S (fun v ↦ Fintype.card (u ⟶ v))).symm
  have hin : ∑ u ∈ S, inDegree V u =
      (∑ u ∈ S, ∑ v ∈ S, Fintype.card (v ⟶ u)) +
      (∑ u ∈ S, ∑ v ∈ Sᶜ, Fintype.card (v ⟶ u)) := by
    simp_rw [inDegree_eq_sum_card, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (Finset.sum_add_sum_compl S (fun v ↦ Fintype.card (v ⟶ u))).symm
  rw [hout, hin, Finset.sum_comm (s := S) (t := S) (f := fun u v ↦ Fintype.card (v ⟶ u)),
    Finset.sum_comm (s := S) (t := Sᶜ) (f := fun u v ↦ Fintype.card (v ⟶ u))] at hS
  omega

variable {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]

/-- In a balanced finite quiver, directed reachability is symmetric: `Reachable x y` implies
`Reachable y x`. -/
theorem IsBalanced.reachable_symm (hbal : IsBalanced V) {x y : V}
    (hxy : Reachable x y) : Reachable y x := by
  classical
  cases nonempty_fintype V
  have _ : ∀ u v : V, Fintype (u ⟶ v) := fun u v ↦ Fintype.ofFinite (u ⟶ v)
  let S : Finset V := univ.filter fun w : V ↦ Reachable y w
  have hyS : y ∈ S := by simp [S]
  have hzero : ∑ u ∈ S, ∑ v ∈ Sᶜ, Fintype.card (u ⟶ v) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun e ↦ ?_⟩
    have hu' : Reachable y u := (mem_filter.mp hu).2
    have hv' : ¬ Reachable y v := by simpa [S] using hv
    exact hv' (hu'.trans e.reachable)
  have hin_zero : ∑ u ∈ Sᶜ, ∑ v ∈ S, Fintype.card (u ⟶ v) = 0 := by
    rw [← hbal.sum_out_eq_sum_in S, hzero]
  have hclosed : ∀ u v : V, Nonempty (u ⟶ v) → v ∈ S → u ∈ S := by
    intro u v ⟨e⟩ hvS
    by_contra huS
    have hpos : 0 < Fintype.card (u ⟶ v) := Fintype.card_pos_iff.mpr ⟨e⟩
    have hle1 : Fintype.card (u ⟶ v) ≤ ∑ w ∈ S, Fintype.card (u ⟶ w) :=
      Finset.single_le_sum (f := fun w ↦ Fintype.card (u ⟶ w))
        (fun _ _ ↦ Nat.zero_le _) hvS
    have hle2 : ∑ w ∈ S, Fintype.card (u ⟶ w) ≤
        ∑ a ∈ Sᶜ, ∑ w ∈ S, Fintype.card (a ⟶ w) :=
      Finset.single_le_sum (f := fun a ↦ ∑ w ∈ S, Fintype.card (a ⟶ w))
        (fun _ _ ↦ Nat.zero_le _) (mem_compl.mpr huS)
    omega
  obtain ⟨p⟩ := hxy
  suffices h : ∀ {a b : V} (q : Path a b), b ∈ S → a ∈ S by
    have hxS : x ∈ S := h p hyS
    simpa [S] using hxS
  intro a b q hb
  induction q with
  | nil => exact hb
  | @cons c d q' e ih => exact ih (hclosed c d ⟨e⟩ hb)

/-- In a balanced finite quiver, directed reachability coincides with reachability in the
underlying simple graph. -/
theorem IsBalanced.reachable_iff_underlyingGraph (hbal : IsBalanced V) {x y : V} :
    Reachable x y ↔ (TauCeti.Quiver.underlyingGraph V).Reachable x y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl x
    | @cons a b _ e ih =>
      by_cases hab : a = b
      · exact hab ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable (TauCeti.Quiver.underlyingGraph_adj_of_hom e hab))
  · intro h
    rw [← TauCeti.Quiver.nonempty_path_symmetrify_iff_reachable] at h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact .refl x
    | @cons a b _ e ih =>
      rcases e with e | e
      · exact ih.trans e.reachable
      · exact ih.trans (hbal.reachable_symm e.reachable)

end BalanceReachability

section EulerianTheorem

private lemma exists_closed_nodup_longer_of_not_eulerian {V : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] (hbal : IsBalanced V) {v : V}
    (hreach : ∀ u : V, IsActive u → (TauCeti.Quiver.underlyingGraph V).Reachable v u)
    (p : Path v v) (hp : p.toTotalList.Nodup) (hnot : ¬ ∀ a : Total V, a ∈ p.toTotalList) :
    ∃ p' : Path v v, p'.toTotalList.Nodup ∧ p.length < p'.length := by
  classical
  cases nonempty_fintype V
  have _ : ∀ u w : V, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
  push Not at hnot
  obtain ⟨⟨x, y, e⟩, hxy_notMem⟩ := hnot
  set F := p.toTotalList.toFinset
  have hxy_notF : (⟨x, y, e⟩ : Total V) ∉ F := by simpa [F] using hxy_notMem
  obtain ⟨r⟩ := (hbal.reachable_iff_underlyingGraph).mpr (hreach x (.of_hom_left e))
  have hex : ∃ (w z : V) (ewz : w ⟶ z),
      w ∈ p.vertices ∧ (⟨w, z, ewz⟩ : Total V) ∉ F := by
    have hfind : ∀ {a b : V} (q : Path a b), a ∈ p.vertices → b ∉ p.vertices →
        ∃ (w z : V) (ewz : w ⟶ z), w ∈ p.vertices ∧ (⟨w, z, ewz⟩ : Total V) ∉ F := by
      intro a b q ha hb
      induction q with
      | nil => exact False.elim (hb ha)
      | @cons u d q' f ih =>
        by_cases hu : u ∈ p.vertices
        · exact ⟨u, d, f, hu, fun hf ↦
            hb (target_mem_vertices_of_mem_toTotalList (List.mem_toFinset.mp hf))⟩
        · exact ih hu
    by_cases hx : x ∈ p.vertices
    · exact ⟨x, y, e, hx, hxy_notF⟩
    · exact hfind r p.start_mem_vertices hx
  obtain ⟨w, z, ewz, hw_mem, hewz_notF⟩ := hex
  have hdel_bal := isBalanced_deleteArrows_closed hbal p hp F (fun _ ↦ List.mem_toFinset)
  have hewz_del : (⟨w⟩ : DeleteArrows V F) ⟶ ⟨z⟩ := ⟨ewz, hewz_notF⟩
  obtain ⟨q₀_raw⟩ := hdel_bal.reachable_symm hewz_del.reachable
  obtain ⟨q₀, hq₀_vert⟩ := exists_simple_path_of_path q₀_raw
  have hq₀_nodup : q₀.toTotalList.Nodup := nodup_toTotalList_of_nodup_vertices hq₀_vert
  let q_del : Path (⟨w⟩ : DeleteArrows V F) ⟨w⟩ := hewz_del.toPath.comp q₀
  have hq_del_nodup : q_del.toTotalList.Nodup := by
    rw [Path.toTotalList_comp, Path.toTotalList_toPath, List.singleton_append]
    exact List.nodup_cons.mpr
      ⟨not_mem_toTotalList_self_left_of_nodup_vertices hq₀_vert hewz_del, hq₀_nodup⟩
  let q : Path w w := liftDeletePath F q_del
  have hq_len : 0 < q.length := by
    rw [length_liftDeletePath]
    simp [q_del]
  have hq_nodup : q.toTotalList.Nodup := by
    rw [toTotalList_liftDeletePath]
    refine hq_del_nodup.map ?_
    rintro ⟨⟨a₁⟩, ⟨b₁⟩, ⟨e₁, h₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩, ⟨e₂, h₂⟩⟩ h
    cases h
    rfl
  have hpq_disj : p.toTotalList.Disjoint q.toTotalList := by
    intro a hap haq
    exact notMem_of_mem_toTotalList_liftDeletePath F q_del haq (List.mem_toFinset.mpr hap)
  obtain ⟨p₁, p₂, hp_eq⟩ := p.exists_eq_comp_of_mem_vertices hw_mem
  refine ⟨(p₁.comp q).comp p₂, ?_, ?_⟩
  · have hp_nodup : (p₁.toTotalList ++ p₂.toTotalList).Nodup := by
      simpa only [hp_eq, Path.toTotalList_comp] using hp
    obtain ⟨hd₁, hd₂⟩ := List.disjoint_append_left.mp
      (by simpa only [hp_eq, Path.toTotalList_comp] using hpq_disj)
    have hp₁₂ : p₁.toTotalList.Disjoint p₂.toTotalList :=
      fun a ha₁ ha₂ ↦ (List.nodup_append.mp hp_nodup).2.2 a ha₁ a ha₂ rfl
    simpa only [Path.toTotalList_comp] using
      (hp_nodup.of_append_left.append hq_nodup hd₁).append hp_nodup.of_append_right
        (List.disjoint_append_left.mpr ⟨hp₁₂, hd₂.symm⟩)
  · rw [hp_eq, Path.length_comp, Path.length_comp, Path.length_comp]
    omega

private lemma exists_closed_isEulerianTrail_of_nodup {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (hbal : IsBalanced V) {v : V}
    (hreach : ∀ u : V, IsActive u → (TauCeti.Quiver.underlyingGraph V).Reachable v u) :
    ∀ (rem : ℕ) (p : Path v v), p.toTotalList.Nodup → arrowCount V - p.length = rem →
      ∃ q : Path v v, IsEulerianTrail q := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro p hp hrem
    by_cases hall : ∀ a : Total V, a ∈ p.toTotalList
    · exact ⟨p, hp, hall⟩
    · obtain ⟨p', hp', hlt⟩ :=
        exists_closed_nodup_longer_of_not_eulerian hbal hreach p hp hall
      have hle : p'.length ≤ arrowCount V := by
        classical
        rw [arrowCount, ← Path.length_toTotalList p']
        exact hp'.length_le_card
      exact ih (arrowCount V - p'.length) (by omega) p' hp' rfl

/-- **Euler's directed multigraph circuit theorem**: a finite quiver `V` (permitting self-loops
and parallel arrows) admits a closed Eulerian trail based at `v` if and only if `V` is balanced
and every active vertex of `V` is reachable from `v` in `TauCeti.Quiver.underlyingGraph V`. -/
theorem exists_closed_isEulerianTrail_iff (V : Type*) [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] (v : V) :
    (∃ p : Path v v, IsEulerianTrail p) ↔
      IsBalanced V ∧
        ∀ u : V, IsActive u → (TauCeti.Quiver.underlyingGraph V).Reachable v u := by
  classical
  cases nonempty_fintype V
  have _ : ∀ u w : V, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(isBalanced_iff V).mpr fun u ↦ mem_toTotalList_of_eulerian_degree p hp u,
      fun u hu ↦ hp.underlyingGraph_reachable_of_isActive hu⟩
  · rintro ⟨hbal, hreach⟩
    exact exists_closed_isEulerianTrail_of_nodup hbal hreach
      (arrowCount V - (Path.nil : Path v v).length) Path.nil (by simp) rfl

/-- A finite quiver with a connected underlying simple graph admits an Eulerian circuit if and
only if it is balanced. -/
theorem hasEulerianCircuit_iff_of_isWeaklyConnected (V : Type*) [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)]
    (hconn : (TauCeti.Quiver.underlyingGraph V).Connected) :
    HasEulerianCircuit V ↔ IsBalanced V := by
  obtain ⟨v⟩ := hconn.nonempty
  constructor
  · rintro ⟨w, p, hp⟩
    exact ((exists_closed_isEulerianTrail_iff V w).mp ⟨p, hp⟩).1
  · intro hbal
    exact ⟨v, (exists_closed_isEulerianTrail_iff V v).mpr ⟨hbal, fun u _ ↦ hconn.preconnected v u⟩⟩

end EulerianTheorem

section NonVacuityWitnesses

/-- Vertex type for a two-vertex quiver with two parallel arrows in each direction (`0 ⇉ 1`
and `1 ⇉ 0`). -/
inductive ParallelTwoVertex : Type
  | zero
  | one
  deriving DecidableEq

/-- Inhabitation of `ParallelTwoVertex`. -/
instance instNonemptyParallelTwoVertex : Nonempty ParallelTwoVertex := ⟨.zero⟩

/-- Finite enumeration of `ParallelTwoVertex`. -/
instance instFintypeParallelTwoVertex : Fintype ParallelTwoVertex :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .one else .zero
      invFun := fun | .zero => false | .one => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Hom type family for `ParallelTwoVertex`. -/
@[reducible] def ParallelTwoVertex.Hom : ParallelTwoVertex → ParallelTwoVertex → Type
  | .zero, .one => Fin 2
  | .one, .zero => Fin 2
  | _, _ => PEmpty

/-- Quiver structure on `ParallelTwoVertex` with two parallel arrows in each direction. -/
instance instQuiverParallelTwoVertex : Quiver ParallelTwoVertex where
  Hom := ParallelTwoVertex.Hom

/-- Finite arrow sets for `ParallelTwoVertex`. -/
instance instFintypeHomParallelTwoVertex (u v : ParallelTwoVertex) : Fintype (u ⟶ v) :=
  match u, v with
  | .zero, .one => inferInstanceAs (Fintype (Fin 2))
  | .one, .zero => inferInstanceAs (Fintype (Fin 2))
  | .zero, .zero => inferInstanceAs (Fintype PEmpty)
  | .one, .one => inferInstanceAs (Fintype PEmpty)

/-- `ParallelTwoVertex` is balanced and admits a closed Eulerian trail of length `4`. -/
theorem exists_parallel_eulerian_witness :
    IsBalanced ParallelTwoVertex ∧
      ∃ p : Path ParallelTwoVertex.zero ParallelTwoVertex.zero,
        IsEulerianTrail p ∧ p.length = 4 := by
  have hbal : IsBalanced ParallelTwoVertex := by
    rw [isBalanced_iff]
    intro u
    rw [inDegree_eq_sum_card, outDegree_eq_sum_card]
    cases u <;> decide
  have hconn : (TauCeti.Quiver.underlyingGraph ParallelTwoVertex).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    cases u <;> cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        (TauCeti.Quiver.underlyingGraph_adj_of_hom
          (⟨0, by decide⟩ : ParallelTwoVertex.zero ⟶ .one) (by decide))
    · exact SimpleGraph.Adj.reachable
        (TauCeti.Quiver.underlyingGraph_adj_of_hom
          (⟨0, by decide⟩ : ParallelTwoVertex.one ⟶ .zero) (by decide))
    · exact SimpleGraph.Reachable.refl _
  obtain ⟨p, hp⟩ := (exists_closed_isEulerianTrail_iff ParallelTwoVertex .zero).mpr
    ⟨hbal, fun u _ ↦ hconn.preconnected .zero u⟩
  have harc : arrowCount ParallelTwoVertex = 4 := by decide
  have hle : p.length ≤ 4 := by
    rw [← Path.length_toTotalList, ← harc, arrowCount]
    exact hp.1.length_le_card
  have hge : 4 ≤ p.length := by
    classical
    rw [← Path.length_toTotalList, ← harc, arrowCount, ← Finset.card_univ]
    have hsub : (univ : Finset (Total ParallelTwoVertex)) ⊆ p.toTotalList.toFinset := by
      intro a _
      exact List.mem_toFinset.mpr (hp.2 a)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le p.toTotalList)
  exact ⟨hbal, p, hp, le_antisymm hle hge⟩

/-- Vertex type for a four-vertex balanced quiver consisting of two disjoint directed
`2`-cycles (`v0 ↔ v1` and `v2 ↔ v3`). -/
inductive DisconnectedBalancedVertex : Type
  | v0
  | v1
  | v2
  | v3
  deriving DecidableEq

/-- Finite enumeration of `DisconnectedBalancedVertex`. -/
instance instFintypeDisconnectedBalancedVertex : Fintype DisconnectedBalancedVertex :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .v0
        | ⟨1, _⟩ => .v1
        | ⟨2, _⟩ => .v2
        | ⟨3, _⟩ => .v3
      invFun := fun
        | .v0 => 0
        | .v1 => 1
        | .v2 => 2
        | .v3 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Hom type family for `DisconnectedBalancedVertex`. -/
@[reducible] def DisconnectedBalancedVertex.Hom :
    DisconnectedBalancedVertex → DisconnectedBalancedVertex → Type
  | .v0, .v1 => Unit
  | .v1, .v0 => Unit
  | .v2, .v3 => Unit
  | .v3, .v2 => Unit
  | _, _ => PEmpty

/-- Quiver structure on `DisconnectedBalancedVertex` forming two disjoint directed `2`-cycles. -/
instance instQuiverDisconnectedBalancedVertex : Quiver DisconnectedBalancedVertex where
  Hom := DisconnectedBalancedVertex.Hom

/-- Finite arrow sets for `DisconnectedBalancedVertex`. -/
instance instFintypeHomDisconnectedBalancedVertex (u v : DisconnectedBalancedVertex) :
    Fintype (u ⟶ v) :=
  match u, v with
  | .v0, .v1 => inferInstanceAs (Fintype Unit)
  | .v1, .v0 => inferInstanceAs (Fintype Unit)
  | .v2, .v3 => inferInstanceAs (Fintype Unit)
  | .v3, .v2 => inferInstanceAs (Fintype Unit)
  | .v0, .v0 | .v0, .v2 | .v0, .v3
  | .v1, .v1 | .v1, .v2 | .v1, .v3
  | .v2, .v0 | .v2, .v1 | .v2, .v2
  | .v3, .v0 | .v3, .v1 | .v3, .v3 => inferInstanceAs (Fintype PEmpty)

private def disconnectedLeftSide : DisconnectedBalancedVertex → Bool
  | .v0 => true
  | .v1 => true
  | .v2 => false
  | .v3 => false

/-- `DisconnectedBalancedVertex` is balanced yet admits no Eulerian circuit because its two
components are disconnected. -/
theorem exists_disconnected_balanced_witness :
    IsBalanced DisconnectedBalancedVertex ∧
      ¬ HasEulerianCircuit DisconnectedBalancedVertex := by
  have hbal : IsBalanced DisconnectedBalancedVertex := by
    rw [isBalanced_iff]
    intro u
    rw [inDegree_eq_sum_card, outDegree_eq_sum_card]
    cases u <;> decide
  refine ⟨hbal, ?_⟩
  rintro ⟨v, p, hp⟩
  have hreach := ((exists_closed_isEulerianTrail_iff DisconnectedBalancedVertex v).mp ⟨p, hp⟩).2
  have h0 : IsActive DisconnectedBalancedVertex.v0 := ⟨.v1, .inl ⟨()⟩⟩
  have h2 : IsActive DisconnectedBalancedVertex.v2 := ⟨.v3, .inl ⟨()⟩⟩
  have h02 : (TauCeti.Quiver.underlyingGraph DisconnectedBalancedVertex).Reachable .v0 .v2 :=
    (hreach .v0 h0).symm.trans (hreach .v2 h2)
  obtain ⟨w⟩ := h02
  have hcomp : ∀ x y : DisconnectedBalancedVertex,
      (TauCeti.Quiver.underlyingGraph DisconnectedBalancedVertex).Adj x y →
      disconnectedLeftSide x = disconnectedLeftSide y := by
    intro x y hadj
    rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
    rcases hadj.2 with h | h <;> cases x <;> cases y <;>
      first | exact rfl | exact h.elim PEmpty.elim
  have hwalk : ∀ {x y : DisconnectedBalancedVertex}
      (q : (TauCeti.Quiver.underlyingGraph DisconnectedBalancedVertex).Walk x y),
      disconnectedLeftSide x = disconnectedLeftSide y := by
    intro x y q
    induction q with
    | nil => rfl
    | cons hadj _ ih => exact (hcomp _ _ hadj).trans ih
  exact absurd (hwalk w) (by decide)

end NonVacuityWitnesses

end Quiver

