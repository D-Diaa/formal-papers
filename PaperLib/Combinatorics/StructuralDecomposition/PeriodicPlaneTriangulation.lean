/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.Basic
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Periodic Plane Triangulations and Torus Rotation Maps

Combinatorial framework (under standard Lean axioms) for translation-labelled rotation maps on
a finite $N$-vertex torus quotient and their lifted $\mathbb{Z}^2$-periodic plane graphs:

1. **Labelled torus rotation maps**: `SimpleGraph.PeriodicDartLabel`,
   `SimpleGraph.PeriodicTorusMap`, `PeriodicTorusMap.TorusDart`, cyclic vertex rotation `rot`,
   fixed-point-free dart reversal `rev`, facial permutation `facePerm = rot * rev`, and
   edge/face orbit counts.
2. **Lifted periodic plane graph and holonomy**: `liftGraph` on `Fin N × ℤ × ℤ`, translation
   automorphisms `liftTranslateEquiv`, exact vertex degrees (`liftGraph_degree`), quotient
   connectivity (`QuotientConnected`), closed-walk holonomy (`closedWalkShifts`), and the exact
   connectivity criterion `liftGraph_connected_iff`.
3. **Torus triangulations**: `IsTriangulation`, proving exact dart (`6 * N`), edge (`3 * N`),
   and face (`2 * N`) counts, Euler's torus relation `N - E + F = 0`, the curvature sum
   `∑ u, (6 - deg(u)) = 0`, lift connectivity (`liftGraph_connected`), and closing of lifted
   triangles (`lift_face_closes`).
4. **Degree densities and window density**: `degreeDensity`, `windowDensity`, `torusMaxDegree`,
   `torusMinDegree`, `maxWindowDensity`, separated-degree evaluation
   (`maxWindowDensity_eq_iSup_of_separated`), and the scaling bridge
   (`degreeSpreadNum_div_card_eq_maxWindowDensity`) to `SimpleGraph.degreeSpreadNum`.
5. **Triangular lattice benchmark**: `SimpleGraph.triangularLatticeMap` ($N = 1$), verified to
   be a $6$-regular torus triangulation with connected lift and `maxWindowDensity k = 1`.
-/

public section

namespace SimpleGraph

/-! ### 1. Labelled Torus Rotation Maps and Darts -/

/-- A directed outgoing edge label in an $N$-vertex quotient torus: a target vertex class
`target : Fin N` paired with an integer translation vector `shift : ℤ × ℤ`. -/
@[ext]
structure PeriodicDartLabel (N : ℕ) where
  /-- Target vertex class in the quotient torus. -/
  target : Fin N
  /-- Translation vector `(p, q) ∈ ℤ × ℤ` carried by the directed edge. -/
  shift : ℤ × ℤ

/-- Exposed decidable equality on `PeriodicDartLabel N` for downstream finite verification. -/
instance instDecidableEqPeriodicDartLabel {N : ℕ} : DecidableEq (PeriodicDartLabel N) :=
  fun a b ↦
    if h : a.target = b.target ∧ a.shift = b.shift then
      isTrue (PeriodicDartLabel.ext h.1 h.2)
    else
      isFalse fun hab ↦ h (by cases hab; exact ⟨rfl, rfl⟩)

/-- A translation-labelled combinatorial rotation map on an $N$-vertex quotient torus. -/
structure PeriodicTorusMap (N : ℕ) where
  /-- The quotient torus has at least one vertex class. -/
  hn : 0 < N
  /-- Cyclic list of outgoing labelled neighbours around each quotient vertex. -/
  neighbors : Fin N → List (PeriodicDartLabel N)
  /-- No outgoing labelled dart is repeated around any vertex. -/
  nodup_neighbors : ∀ u : Fin N, (neighbors u).Nodup
  /-- No vertex has a zero-shift self-loop. -/
  no_self_zero_shift : ∀ u : Fin N, ⟨u, (0, 0)⟩ ∉ neighbors u
  /-- Every outgoing labelled dart has an opposite dart with negated shift. -/
  symm_opposite : ∀ u : Fin N, ∀ lbl ∈ neighbors u, ⟨u, -lbl.shift⟩ ∈ neighbors lbl.target

namespace PeriodicTorusMap

variable {N : ℕ} (S : PeriodicTorusMap N)

/-- A directed dart of `S`: a source vertex `src : Fin N` paired with `lbl ∈ S.neighbors src`. -/
@[ext]
structure TorusDart where
  /-- Source vertex class in the quotient torus. -/
  src : Fin N
  /-- Outgoing labelled neighbour (target vertex and translation shift). -/
  lbl : PeriodicDartLabel N
  /-- Membership of `lbl` in the cyclic neighbour list of `src`. -/
  mem : lbl ∈ S.neighbors src

/-- Exposed decidable equality on `S.TorusDart` for downstream finite verification. -/
instance instDecidableEqTorusDart : DecidableEq S.TorusDart :=
  fun a b ↦
    if h : a.src = b.src ∧ a.lbl = b.lbl then
      isTrue (TorusDart.ext h.1 h.2)
    else
      isFalse fun hab ↦ h (by cases hab; exact ⟨rfl, rfl⟩)

/-- The finite type of darts of a periodic torus map. -/
instance instFintypeTorusDart : Fintype S.TorusDart :=
  Fintype.ofEquiv (Σ u : Fin N, { lbl : PeriodicDartLabel N // lbl ∈ S.neighbors u })
    ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2⟩, fun d ↦ ⟨d.src, ⟨d.lbl, d.mem⟩⟩,
      fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- The total number of darts equals the sum of neighbour-list lengths across quotient vertices. -/
theorem card_torusDart :
    Fintype.card S.TorusDart = ∑ u : Fin N, (S.neighbors u).length := by
  let eSigma : S.TorusDart ≃ Σ u : Fin N, { lbl : PeriodicDartLabel N // lbl ∈ S.neighbors u } :=
    ⟨fun d ↦ ⟨d.src, ⟨d.lbl, d.mem⟩⟩, fun x ↦ ⟨x.1, x.2.1, x.2.2⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr eSigma, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let e : { lbl : PeriodicDartLabel N // lbl ∈ S.neighbors u } ≃ Fin (S.neighbors u).length :=
    ⟨fun x ↦ ⟨(S.neighbors u).idxOf x.1, List.idxOf_lt_length_iff.mpr x.2⟩,
      fun i ↦ ⟨(S.neighbors u)[i.1], List.getElem_mem i.2⟩,
      fun _ ↦ Subtype.ext (List.getElem_idxOf _),
      fun i ↦ Fin.ext ((S.nodup_neighbors u).idxOf_getElem i.1 i.2)⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Cyclic vertex rotation permutation on `S.TorusDart`, advancing each dart to the next outgoing
dart in its source vertex's neighbour list. -/
@[expose]
def rot : Equiv.Perm S.TorusDart where
  toFun d :=
    let l := S.neighbors d.src
    let i := l.idxOf d.lbl
    have hlen : 0 < l.length := List.length_pos_of_mem d.mem
    let j := if i + 1 < l.length then i + 1 else 0
    have hj : j < l.length := by dsimp only [j]; split_ifs <;> omega
    ⟨d.src, l[j], List.getElem_mem hj⟩
  invFun d :=
    let l := S.neighbors d.src
    let i := l.idxOf d.lbl
    have hi : i < l.length := List.idxOf_lt_length_iff.mpr d.mem
    let j := if i = 0 then l.length - 1 else i - 1
    have hj : j < l.length := by dsimp only [j]; split_ifs <;> omega
    ⟨d.src, l[j], List.getElem_mem hj⟩
  left_inv d := by
    refine TorusDart.ext rfl ?_
    dsimp only
    have hl := S.nodup_neighbors d.src
    have hi : (S.neighbors d.src).idxOf d.lbl < (S.neighbors d.src).length :=
      List.idxOf_lt_length_iff.mpr d.mem
    by_cases h1 : (S.neighbors d.src).idxOf d.lbl + 1 < (S.neighbors d.src).length
    · have hne : (S.neighbors d.src).idxOf d.lbl + 1 ≠ 0 := by omega
      simp only [h1, ↓reduceIte, hl.idxOf_getElem _ h1, hne, Nat.add_sub_cancel]
      exact List.getElem_idxOf hi
    · have hlast : (S.neighbors d.src).length - 1 = (S.neighbors d.src).idxOf d.lbl := by omega
      simp only [h1, ↓reduceIte, hl.idxOf_getElem 0 (by omega), hlast]
      exact List.getElem_idxOf hi
  right_inv d := by
    refine TorusDart.ext rfl ?_
    dsimp only
    have hl := S.nodup_neighbors d.src
    have hi : (S.neighbors d.src).idxOf d.lbl < (S.neighbors d.src).length :=
      List.idxOf_lt_length_iff.mpr d.mem
    by_cases h1 : (S.neighbors d.src).idxOf d.lbl = 0
    · have hnot : ¬ ((S.neighbors d.src).length - 1 + 1 < (S.neighbors d.src).length) := by omega
      simp only [h1, ↓reduceIte, hl.idxOf_getElem ((S.neighbors d.src).length - 1) (by omega), hnot]
      have hget := List.getElem_idxOf hi
      simp only [h1] at hget
      exact hget
    · have hback : (S.neighbors d.src).idxOf d.lbl - 1 + 1 =
          (S.neighbors d.src).idxOf d.lbl := by omega
      simp only [h1, ↓reduceIte,
        hl.idxOf_getElem ((S.neighbors d.src).idxOf d.lbl - 1) (by omega), hback, hi]
      exact List.getElem_idxOf hi

/-- Vertex rotation preserves the source vertex of every dart. -/
@[simp]
theorem rot_src (d : S.TorusDart) : (S.rot d).src = d.src := by rfl

/-- Explicit label formula for the cyclic vertex rotation `S.rot` on any dart `d`. -/
theorem rot_lbl (d : S.TorusDart) :
    (S.rot d).lbl =
      (S.neighbors d.src)[((S.neighbors d.src).idxOf d.lbl + 1) % (S.neighbors d.src).length]'(
        Nat.mod_lt _ (List.length_pos_of_mem d.mem)) := by
  have hi : (S.neighbors d.src).idxOf d.lbl < (S.neighbors d.src).length :=
    List.idxOf_lt_length_iff.mpr d.mem
  change (S.neighbors d.src)[
      if (S.neighbors d.src).idxOf d.lbl + 1 < (S.neighbors d.src).length
      then (S.neighbors d.src).idxOf d.lbl + 1 else 0]'(by split_ifs <;> omega) = _
  by_cases h : (S.neighbors d.src).idxOf d.lbl + 1 < (S.neighbors d.src).length
  · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]
  · have hEq : (S.neighbors d.src).idxOf d.lbl + 1 = (S.neighbors d.src).length := by omega
    simp only [h, ↓reduceIte]
    simp only [hEq, Nat.mod_self]

/-- Explicit index formula for the cyclic vertex rotation `S.rot`. -/
theorem rot_getElem (u : Fin N) (i : ℕ) (hi : i < (S.neighbors u).length) :
    S.rot ⟨u, (S.neighbors u)[i], List.getElem_mem hi⟩ =
      ⟨u, (S.neighbors u)[(i + 1) % (S.neighbors u).length]'(Nat.mod_lt _ (by omega)),
        List.getElem_mem _⟩ := by
  refine TorusDart.ext rfl ?_
  rw [rot_lbl]
  simp only [(S.nodup_neighbors u).idxOf_getElem i hi]

/-- The dart reversal involution on `S.TorusDart`, mapping `(u, ⟨v, s⟩)` to `(v, ⟨u, -s⟩)`. -/
@[expose]
def rev : Equiv.Perm S.TorusDart where
  toFun d := ⟨d.lbl.target, ⟨d.src, -d.lbl.shift⟩, S.symm_opposite d.src d.lbl d.mem⟩
  invFun d := ⟨d.lbl.target, ⟨d.src, -d.lbl.shift⟩, S.symm_opposite d.src d.lbl d.mem⟩
  left_inv _ := TorusDart.ext rfl (PeriodicDartLabel.ext rfl (neg_neg _))
  right_inv _ := TorusDart.ext rfl (PeriodicDartLabel.ext rfl (neg_neg _))

/-- Reversing a dart moves its source to its target. -/
@[simp]
theorem rev_src (d : S.TorusDart) : (S.rev d).src = d.lbl.target := by rfl

/-- Reversing a dart swaps endpoints and negates the translation shift. -/
@[simp]
theorem rev_lbl (d : S.TorusDart) : (S.rev d).lbl = ⟨d.src, -d.lbl.shift⟩ := by rfl

/-- Dart reversal is an involution. -/
@[simp]
theorem rev_rev (d : S.TorusDart) : S.rev (S.rev d) = d :=
  TorusDart.ext rfl (PeriodicDartLabel.ext rfl (neg_neg _))

/-- Dart reversal has no fixed points, because zero-shift self-loops are forbidden. -/
theorem rev_ne_self (d : S.TorusDart) : S.rev d ≠ d := by
  rcases d with ⟨u, ⟨t, p, q⟩, hmem⟩
  intro h
  have hsrc : t = u := congrArg TorusDart.src h
  have hshift : (-p, -q) = (p, q) := congrArg (fun x : S.TorusDart ↦ x.lbl.shift) h
  simp only [Prod.mk.injEq] at hshift
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst hsrc hp hq
  exact S.no_self_zero_shift _ hmem

/-- The forward face permutation `S.facePerm = S.rot * S.rev`, stepping from a dart `u → v`
to the outgoing dart at `v` immediately following `v → u` in the vertex rotation at `v`. -/
@[expose]
def facePerm : Equiv.Perm S.TorusDart := S.rot * S.rev

/-- Definitional unfolding of `PeriodicTorusMap.facePerm`. -/
theorem facePerm_def : S.facePerm = S.rot * S.rev := by rfl

/-- Application formula for `PeriodicTorusMap.facePerm`. -/
@[simp]
theorem facePerm_apply (d : S.TorusDart) : S.facePerm d = S.rot (S.rev d) := by rfl

/-- The source of `S.facePerm d` is the target of `d`. -/
theorem facePerm_src (d : S.TorusDart) : (S.facePerm d).src = d.lbl.target := by simp

/-- An undirected quotient edge of `S`, represented as an orbit of darts under `S.rev`. -/
@[ext]
structure EdgeOrbit where
  /-- Underlying orbit class in `S.TorusDart / ⟨S.rev⟩`. -/
  toQuot : Quotient (MulAction.orbitRel (Subgroup.zpowers S.rev) S.TorusDart)

/-- A quotient face of `S`, represented as an orbit of darts under `S.facePerm`. -/
@[ext]
structure FaceOrbit where
  /-- Underlying orbit class in `S.TorusDart / ⟨S.facePerm⟩`. -/
  toQuot : Quotient (MulAction.orbitRel (Subgroup.zpowers S.facePerm) S.TorusDart)

/-- Finiteness of the type of undirected quotient edges. -/
noncomputable instance instFintypeEdgeOrbit : Fintype S.EdgeOrbit := by
  classical
  exact Fintype.ofEquiv _ ⟨EdgeOrbit.mk, EdgeOrbit.toQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of the type of quotient faces. -/
noncomputable instance instFintypeFaceOrbit : Fintype S.FaceOrbit := by
  classical
  exact Fintype.ofEquiv _ ⟨FaceOrbit.mk, FaceOrbit.toQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem zpow_rev_eq (k : ℤ) : S.rev ^ k = if k % 2 = 0 then 1 else S.rev := by
  have hsq : S.rev ^ (2 : ℤ) = 1 := Equiv.ext fun d ↦ S.rev_rev d
  have hdiv : k = 2 * (k / 2) + k % 2 := by omega
  calc
    S.rev ^ k = (S.rev ^ (2 : ℤ)) ^ (k / 2) * S.rev ^ (k % 2) := by
      rw [← zpow_mul, ← zpow_add, ← hdiv]
    _ = S.rev ^ (k % 2) := by rw [hsq, one_zpow, one_mul]
    _ = if k % 2 = 0 then 1 else S.rev := by
      by_cases hk : k % 2 = 0
      · simp [hk]
      · have h1 : k % 2 = 1 := by omega
        simp [h1]

/-- Every undirected quotient edge corresponds to exactly two darts, so `2 * |E| = |Darts|`. -/
theorem card_edgeOrbit_mul_two :
    2 * Fintype.card S.EdgeOrbit = Fintype.card S.TorusDart := by
  classical
  let qmap : S.TorusDart → S.EdgeOrbit := fun d ↦
    ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers S.rev) S.TorusDart) d⟩
  have hfib : ∀ q : S.EdgeOrbit, (Finset.univ.filter fun x ↦ qmap x = q).card = 2 := by
    rintro ⟨q⟩
    refine Quotient.inductionOn q fun d ↦ ?_
    have hset : (Finset.univ.filter fun x ↦ qmap x = qmap d) = {d, S.rev d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨⟨_, k, rfl⟩, hgx⟩ := Quotient.exact (congrArg EdgeOrbit.toQuot hx)
        have hgx' : (S.rev ^ k) d = x := hgx
        rw [S.zpow_rev_eq k] at hgx'
        split_ifs at hgx'
        · exact Or.inl hgx'.symm
        · exact Or.inr hgx'.symm
      · rintro (rfl | rfl)
        · rfl
        · exact EdgeOrbit.ext (Quotient.sound ⟨⟨S.rev, 1, by simp⟩, rfl⟩)
    rw [hset, Finset.card_pair (S.rev_ne_self d).symm]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := qmap) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hsum : Fintype.card S.TorusDart = ∑ _q : S.EdgeOrbit, 2 := by simpa [hfib] using hpart
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ### 2. Lifted Periodic Plane Graph, Degrees, and Holonomy -/

/-- The lifted $\mathbb{Z}^2$-periodic simple graph on `Fin N × ℤ × ℤ` associated with `S`:
`(u, x)` is adjacent to `(v, y)` iff `⟨v, y - x⟩ ∈ S.neighbors u`. -/
def liftGraph : SimpleGraph (Fin N × ℤ × ℤ) where
  Adj x y := ⟨y.1, y.2 - x.2⟩ ∈ S.neighbors x.1
  symm := ⟨fun x y h ↦ by simpa [neg_sub] using S.symm_opposite x.1 ⟨y.1, y.2 - x.2⟩ h⟩
  loopless := ⟨fun x h ↦ by
    have h0 : x.2 - x.2 = (0, 0) := sub_self x.2
    rw [h0] at h
    exact S.no_self_zero_shift x.1 h⟩

/-- Adjacency characterization of `PeriodicTorusMap.liftGraph`. -/
@[simp]
theorem liftGraph_adj (x y : Fin N × ℤ × ℤ) :
    S.liftGraph.Adj x y ↔ ⟨y.1, y.2 - x.2⟩ ∈ S.neighbors x.1 := by rfl

/-- Translation by `t : ℤ × ℤ` is a graph automorphism of `S.liftGraph`. -/
def liftTranslateEquiv (t : ℤ × ℤ) : S.liftGraph ≃g S.liftGraph where
  toFun x := (x.1, x.2 + t)
  invFun x := (x.1, x.2 - t)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_rel_iff' := by rintro ⟨u, p⟩ ⟨v, q⟩; simp [add_sub_add_right_eq_sub]

/-- Action of `liftTranslateEquiv` on a vertex. -/
@[simp]
theorem liftTranslateEquiv_apply (t : ℤ × ℤ) (x : Fin N × ℤ × ℤ) :
    S.liftTranslateEquiv t x = (x.1, x.2 + t) := by rfl

/-- Action of the inverse of `liftTranslateEquiv` on a vertex. -/
@[simp]
theorem liftTranslateEquiv_symm_apply (t : ℤ × ℤ) (x : Fin N × ℤ × ℤ) :
    (S.liftTranslateEquiv t).symm x = (x.1, x.2 - t) := by rfl

/-- Explicit finite set of neighbours of `x` in `S.liftGraph`. -/
def liftNeighborFinset (x : Fin N × ℤ × ℤ) : Finset (Fin N × ℤ × ℤ) :=
  ((S.neighbors x.1).map fun lbl ↦ (lbl.target, x.2 + lbl.shift)).toFinset

/-- Definitional unfolding of `PeriodicTorusMap.liftNeighborFinset`. -/
theorem liftNeighborFinset_def (x : Fin N × ℤ × ℤ) :
    S.liftNeighborFinset x =
      ((S.neighbors x.1).map fun lbl ↦ (lbl.target, x.2 + lbl.shift)).toFinset := by rfl

/-- Membership in `S.liftNeighborFinset x` is equivalent to adjacency to `x` in `S.liftGraph`. -/
@[simp]
theorem mem_liftNeighborFinset (x y : Fin N × ℤ × ℤ) :
    y ∈ S.liftNeighborFinset x ↔ S.liftGraph.Adj x y := by
  rw [liftNeighborFinset_def, List.mem_toFinset, List.mem_map, liftGraph_adj]
  refine ⟨?_, fun h ↦ ⟨⟨y.1, y.2 - x.2⟩, h, by ext <;> simp⟩⟩
  rintro ⟨lbl, hlbl, rfl⟩
  simpa [add_sub_cancel_left] using hlbl

/-- The cardinality of `S.liftNeighborFinset x` equals `(S.neighbors x.1).length`. -/
theorem card_liftNeighborFinset (x : Fin N × ℤ × ℤ) :
    (S.liftNeighborFinset x).card = (S.neighbors x.1).length := by
  rw [liftNeighborFinset_def]
  have hinj : Function.Injective (fun lbl : PeriodicDartLabel N ↦ (lbl.target, x.2 + lbl.shift)) :=
    fun a b hab ↦
      PeriodicDartLabel.ext (congrArg Prod.fst hab) (add_left_cancel (congrArg Prod.snd hab))
  rw [List.toFinset_card_of_nodup ((S.nodup_neighbors x.1).map hinj), List.length_map]

/-- Every vertex `(u, p)` of `S.liftGraph` has a finite neighbour set. -/
theorem finite_liftGraph_neighborSet (x : Fin N × ℤ × ℤ) :
    (S.liftGraph.neighborSet x).Finite :=
  (S.liftNeighborFinset x).finite_toSet.subset fun _ hy ↦ by
    simpa [SimpleGraph.mem_neighborSet] using hy

/-- Every vertex `(u, p)` of `S.liftGraph` has degree equal to `(S.neighbors u).length`. -/
theorem liftGraph_degree (x : Fin N × ℤ × ℤ) [Fintype (S.liftGraph.neighborSet x)] :
    S.liftGraph.degree x = (S.neighbors x.1).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : S.liftGraph.neighborFinset x = S.liftNeighborFinset x := by
    ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [hEq, S.card_liftNeighborFinset]

/-- Connectivity of the underlying quotient graph on `Fin N`. -/
def QuotientConnected : Prop :=
  ∀ u v : Fin N,
    Relation.ReflTransGen (fun x y : Fin N ↦ ∃ lbl ∈ S.neighbors x, lbl.target = y) u v

/-- Definitional unfolding of `PeriodicTorusMap.QuotientConnected`. -/
theorem quotientConnected_def :
    S.QuotientConnected ↔
      ∀ u v : Fin N,
        Relation.ReflTransGen (fun x y : Fin N ↦ ∃ lbl ∈ S.neighbors x, lbl.target = y) u v := by
  rfl

/-- The set of all translation shifts occurring on outgoing darts of `S`. -/
def edgeShifts : Set (ℤ × ℤ) :=
  { s : ℤ × ℤ | ∃ u : Fin N, ∃ lbl ∈ S.neighbors u, lbl.shift = s }

/-- Definitional unfolding of `PeriodicTorusMap.edgeShifts`. -/
theorem edgeShifts_def :
    S.edgeShifts = { s : ℤ × ℤ | ∃ u : Fin N, ∃ lbl ∈ S.neighbors u, lbl.shift = s } := by rfl

private theorem liftGraph_reachable_translate (t : ℤ × ℤ) {x y : Fin N × ℤ × ℤ}
    (h : S.liftGraph.Reachable x y) :
    S.liftGraph.Reachable (x.1, x.2 + t) (y.1, y.2 + t) := by
  obtain ⟨w⟩ := h; exact ⟨w.map (S.liftTranslateEquiv t).toHom⟩

/-- The holonomy (closed-walk shift) subgroup at `u₀ : Fin N`, consisting of all `s : ℤ × ℤ`
such that `(u₀, 0)` and `(u₀, s)` lie in the same connected component of `S.liftGraph`. -/
def closedWalkShifts (u₀ : Fin N) : AddSubgroup (ℤ × ℤ) where
  carrier := { s : ℤ × ℤ | S.liftGraph.Reachable (u₀, 0) (u₀, s) }
  zero_mem' := SimpleGraph.Reachable.refl _
  add_mem' := fun {a b} ha hb ↦ by
    have hb' := S.liftGraph_reachable_translate a hb
    rw [zero_add, add_comm b a] at hb'
    exact ha.trans hb'
  neg_mem' := fun {a} ha ↦ by
    have ha' := S.liftGraph_reachable_translate (-a) ha.symm
    rwa [add_neg_cancel, zero_add] at ha'

/-- Membership characterization of `PeriodicTorusMap.closedWalkShifts`. -/
@[simp]
theorem mem_closedWalkShifts (u₀ : Fin N) (s : ℤ × ℤ) :
    s ∈ S.closedWalkShifts u₀ ↔ S.liftGraph.Reachable (u₀, 0) (u₀, s) := by rfl

private theorem walk_shift_mem_closure {x y : Fin N × ℤ × ℤ} (w : S.liftGraph.Walk x y) :
    y.2 - x.2 ∈ AddSubgroup.closure S.edgeShifts := by
  induction w with
  | nil => rw [sub_self]; exact AddSubgroup.zero_mem _
  | @cons a b c hab _ ih =>
    have hstep : b.2 - a.2 ∈ AddSubgroup.closure S.edgeShifts :=
      AddSubgroup.subset_closure ⟨a.1, ⟨b.1, b.2 - a.2⟩, hab, rfl⟩
    rw [show c.2 - a.2 = (c.2 - b.2) + (b.2 - a.2) by abel]
    exact AddSubgroup.add_mem _ ih hstep

/-- Every closed-walk shift belongs to the subgroup generated by all edge shifts. -/
theorem closedWalkShifts_le_closure_edgeShifts (u₀ : Fin N) :
    S.closedWalkShifts u₀ ≤ AddSubgroup.closure S.edgeShifts := by
  intro s ⟨w⟩
  have h := S.walk_shift_mem_closure w
  rwa [sub_zero] at h

/-- If `(1, 0)` and `(0, 1)` belong to `S.closedWalkShifts u₀`, then the holonomy subgroup is
all of `ℤ × ℤ`. -/
theorem closedWalkShifts_eq_top_of_mem_basis (u₀ : Fin N)
    (h1 : (1, 0) ∈ S.closedWalkShifts u₀) (h2 : (0, 1) ∈ S.closedWalkShifts u₀) :
    S.closedWalkShifts u₀ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨p, q⟩ _
  simpa [Prod.smul_mk] using add_mem (zsmul_mem h1 p) (zsmul_mem h2 q)

private theorem reachable_of_quotient_path {u v : Fin N}
    (h : Relation.ReflTransGen (fun x y : Fin N ↦ ∃ lbl ∈ S.neighbors x, lbl.target = y) u v) :
    ∀ p : ℤ × ℤ, ∃ q : ℤ × ℤ, S.liftGraph.Reachable (u, p) (v, q) := by
  induction h with
  | refl => intro p; exact ⟨p, SimpleGraph.Reachable.refl _⟩
  | @tail b _ _ hbc ih =>
    intro p
    obtain ⟨q, hq⟩ := ih p
    obtain ⟨lbl, hlbl, rfl⟩ := hbc
    have hadj : S.liftGraph.Adj (b, q) (lbl.target, q + lbl.shift) := by
      rw [liftGraph_adj]; simpa [add_sub_cancel_left] using hlbl
    exact ⟨q + lbl.shift, hq.trans hadj.reachable⟩

private theorem quotient_path_of_walk {x y : Fin N × ℤ × ℤ} (w : S.liftGraph.Walk x y) :
    Relation.ReflTransGen (fun a b : Fin N ↦ ∃ lbl ∈ S.neighbors a, lbl.target = b) x.1 y.1 := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b _ hab _ ih => exact Relation.ReflTransGen.head ⟨⟨b.1, b.2 - a.2⟩, hab, rfl⟩ ih

/-- Exact connectivity criterion for the lifted periodic plane graph: `S.liftGraph` is connected
if and only if the quotient graph is connected and the holonomy subgroup at `⟨0, S.hn⟩` is `⊤`. -/
theorem liftGraph_connected_iff :
    S.liftGraph.Connected ↔ S.QuotientConnected ∧ S.closedWalkShifts ⟨0, S.hn⟩ = ⊤ := by
  let u₀ : Fin N := ⟨0, S.hn⟩
  constructor
  · intro hconn
    refine ⟨fun u v ↦ ?_, eq_top_iff.mpr fun s _ ↦ hconn.preconnected (u₀, 0) (u₀, s)⟩
    obtain ⟨w⟩ := hconn.preconnected (u, 0) (v, 0)
    exact S.quotient_path_of_walk w
  · rintro ⟨hq, hhol⟩
    have hreach : ∀ x : Fin N × ℤ × ℤ, S.liftGraph.Reachable (u₀, 0) x := by
      rintro ⟨v, p⟩
      obtain ⟨q, hq_reach⟩ := S.reachable_of_quotient_path (hq u₀ v) 0
      have hloop : S.liftGraph.Reachable (u₀, 0) (u₀, p - q) := by
        rw [← mem_closedWalkShifts, hhol]; trivial
      have htr := S.liftGraph_reachable_translate (p - q) hq_reach
      rw [zero_add, add_sub_cancel] at htr
      exact hloop.trans htr
    have : Nonempty (Fin N × ℤ × ℤ) := ⟨(u₀, 0)⟩
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- If the zero-shift quotient subgraph is connected and all edge shifts generate `ℤ × ℤ`,
then the quotient is connected and the closed-walk holonomy subgroup at any base vertex is `⊤`. -/
theorem closedWalkShifts_eq_top_of_zeroShift_connected
    (hzero : ∀ u v : Fin N,
      Relation.ReflTransGen (fun x y : Fin N ↦ ⟨y, (0, 0)⟩ ∈ S.neighbors x) u v)
    (hgen : AddSubgroup.closure S.edgeShifts = ⊤) (u₀ : Fin N) :
    S.QuotientConnected ∧ S.closedWalkShifts u₀ = ⊤ := by
  have hzero_reach : ∀ u v : Fin N, ∀ p : ℤ × ℤ, S.liftGraph.Reachable (u, p) (v, p) := by
    intro u v p
    induction hzero u v with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      have hadj : S.liftGraph.Adj (b, p) (c, p) := by rw [liftGraph_adj, sub_self]; exact hbc
      exact ih.trans hadj.reachable
  refine ⟨fun u v ↦ ?_, ?_⟩
  · induction hzero u v with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ c _ hbc ih => exact ih.tail ⟨⟨c, (0, 0)⟩, hbc, rfl⟩
  · rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
    rintro s ⟨u, lbl, hlbl, rfl⟩
    have h2 : S.liftGraph.Adj (u, 0) (lbl.target, lbl.shift) := by
      rw [liftGraph_adj, sub_zero]; exact hlbl
    exact ((hzero_reach u₀ u 0).trans h2.reachable).trans (hzero_reach lbl.target u₀ lbl.shift)

/-! ### 3. Torus Triangulations and Euler's Relation -/

/-- A periodic torus map `S` is a **torus triangulation** if its total dart count is `6 * N`,
every face orbit under `S.facePerm` is a $3$-cycle with zero shift sum, the quotient graph is
connected, and the closed-walk holonomy subgroup equals `ℤ × ℤ`. -/
structure IsTriangulation : Prop where
  /-- Total dart count is `6 * N` (equivalently `3 * N` edges and `2 * N` triangular faces). -/
  dart_sum : ∑ u : Fin N, (S.neighbors u).length = 6 * N
  /-- Every face permutation cycle divides `3`. -/
  face_cube : ∀ d : S.TorusDart, (S.facePerm ^ 3) d = d
  /-- No dart is fixed by `S.facePerm` (forcing exact face length `3`). -/
  face_ne_self : ∀ d : S.TorusDart, S.facePerm d ≠ d
  /-- Around every facial triangle, the three translation shifts sum to `(0, 0)`. -/
  face_shift_sum : ∀ d : S.TorusDart,
    d.lbl.shift + (S.facePerm d).lbl.shift + ((S.facePerm ^ 2) d).lbl.shift = (0, 0)
  /-- The underlying quotient graph on `Fin N` is connected. -/
  quotient_connected : S.QuotientConnected
  /-- The closed-walk holonomy subgroup at `⟨0, S.hn⟩` is all of `ℤ × ℤ`. -/
  holonomy_eq_top : S.closedWalkShifts ⟨0, S.hn⟩ = ⊤

namespace IsTriangulation

variable {S}

/-- The total number of darts of a torus triangulation is `6 * N`. -/
theorem card_torusDart_eq (hS : S.IsTriangulation) :
    Fintype.card S.TorusDart = 6 * N := by
  rw [S.card_torusDart, hS.dart_sum]

/-- Discrete Gauss-Bonnet / torus curvature identity: `∑ u, (6 - deg(u)) = 0`. -/
theorem sum_six_sub_degree (hS : S.IsTriangulation) :
    ∑ u : Fin N, ((6 : ℤ) - ((S.neighbors u).length : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ u : Fin N, ((S.neighbors u).length : ℤ)) = (6 * N : ℤ) := by
    exact_mod_cast hS.dart_sum
  rw [hsum]; ring

/-- The square of `S.facePerm` has no fixed points. -/
theorem facePerm_sq_ne_self (hS : S.IsTriangulation) (d : S.TorusDart) :
    (S.facePerm ^ 2) d ≠ d := by
  intro h
  have h3 := hS.face_cube d
  have hstep : (S.facePerm ^ 3) d = S.facePerm ((S.facePerm ^ 2) d) := by rw [pow_succ']; rfl
  rw [hstep, h] at h3
  exact hS.face_ne_self d h3

private theorem zpow_facePerm_eq (hS : S.IsTriangulation) (k : ℤ) :
    S.facePerm ^ k =
      if k % 3 = 0 then 1 else if k % 3 = 1 then S.facePerm else S.facePerm ^ 2 := by
  have hcube : S.facePerm ^ (3 : ℤ) = 1 := Equiv.ext fun d ↦ hS.face_cube d
  have hdiv : k = 3 * (k / 3) + k % 3 := by omega
  calc
    S.facePerm ^ k = (S.facePerm ^ (3 : ℤ)) ^ (k / 3) * S.facePerm ^ (k % 3) := by
      rw [← zpow_mul, ← zpow_add, ← hdiv]
    _ = S.facePerm ^ (k % 3) := by rw [hcube, one_zpow, one_mul]
    _ = if k % 3 = 0 then 1 else if k % 3 = 1 then S.facePerm else S.facePerm ^ 2 := by
      by_cases hk0 : k % 3 = 0
      · simp [hk0]
      · by_cases hk1 : k % 3 = 1
        · simp [hk1]
        · have hk2 : k % 3 = 2 := by omega
          simp [hk2]

/-- A torus triangulation on `N` quotient vertices has exactly `3 * N` undirected edges. -/
theorem card_edgeOrbit (hS : S.IsTriangulation) :
    Fintype.card S.EdgeOrbit = 3 * N := by
  have h := S.card_edgeOrbit_mul_two; rw [hS.card_torusDart_eq] at h; omega

/-- A torus triangulation on `N` quotient vertices has exactly `2 * N` triangular faces. -/
theorem card_faceOrbit (hS : S.IsTriangulation) :
    Fintype.card S.FaceOrbit = 2 * N := by
  classical
  let qmap : S.TorusDart → S.FaceOrbit := fun d ↦
    ⟨Quotient.mk (MulAction.orbitRel (Subgroup.zpowers S.facePerm) S.TorusDart) d⟩
  have hfib : ∀ q : S.FaceOrbit, (Finset.univ.filter fun x ↦ qmap x = q).card = 3 := by
    rintro ⟨q⟩
    refine Quotient.inductionOn q fun d ↦ ?_
    have hset : (Finset.univ.filter fun x ↦ qmap x = qmap d) =
        {d, S.facePerm d, (S.facePerm ^ 2) d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨⟨_, k, rfl⟩, hgx⟩ := Quotient.exact (congrArg FaceOrbit.toQuot hx)
        have hgx' : (S.facePerm ^ k) d = x := hgx
        rw [hS.zpow_facePerm_eq k] at hgx'
        split_ifs at hgx'
        · exact Or.inl hgx'.symm
        · exact Or.inr (Or.inl hgx'.symm)
        · exact Or.inr (Or.inr hgx'.symm)
      · rintro (rfl | rfl | rfl)
        · rfl
        · exact FaceOrbit.ext (Quotient.sound ⟨⟨S.facePerm, 1, by simp⟩, rfl⟩)
        · exact FaceOrbit.ext (Quotient.sound ⟨⟨S.facePerm ^ 2, 2, by simp⟩, rfl⟩)
    have h23 : S.facePerm d ≠ (S.facePerm ^ 2) d := fun heq ↦
      hS.face_ne_self (S.facePerm d) (by simpa [sq] using heq.symm)
    have hnotmem : d ∉ ({S.facePerm d, (S.facePerm ^ 2) d} : Finset S.TorusDart) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hS.face_ne_self d).symm, (hS.facePerm_sq_ne_self d).symm⟩
    rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_pair h23]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := qmap) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hsum : Fintype.card S.TorusDart = ∑ _q : S.FaceOrbit, 3 := by simpa [hfib] using hpart
  rw [hS.card_torusDart_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- Euler's characteristic relation on the torus: `V - E + F = 0`. -/
theorem euler_torus (hS : S.IsTriangulation) :
    (N : ℤ) - (Fintype.card S.EdgeOrbit : ℤ) + (Fintype.card S.FaceOrbit : ℤ) = 0 := by
  rw [hS.card_edgeOrbit, hS.card_faceOrbit]; push_cast; ring

/-- The lifted periodic plane graph of a torus triangulation is connected. -/
theorem liftGraph_connected (hS : S.IsTriangulation) :
    S.liftGraph.Connected :=
  S.liftGraph_connected_iff.mpr ⟨hS.quotient_connected, hS.holonomy_eq_top⟩

/-- The edge translation labels of a torus triangulation generate `ℤ × ℤ`. -/
theorem labels_generate_top (hS : S.IsTriangulation) :
    AddSubgroup.closure S.edgeShifts = ⊤ := by
  rw [eq_top_iff, ← hS.holonomy_eq_top]
  exact S.closedWalkShifts_le_closure_edgeShifts ⟨0, S.hn⟩

/-- Every facial triangle of `S` lifts to a closed $3$-cycle in `S.liftGraph` at any base
translation `p : ℤ × ℤ`. -/
theorem lift_face_closes (hS : S.IsTriangulation) (d : S.TorusDart) (p : ℤ × ℤ) :
    let v0 : Fin N × ℤ × ℤ := (d.src, p)
    let v1 : Fin N × ℤ × ℤ := ((S.facePerm d).src, p + d.lbl.shift)
    let v2 : Fin N × ℤ × ℤ :=
      (((S.facePerm ^ 2) d).src, p + d.lbl.shift + (S.facePerm d).lbl.shift)
    S.liftGraph.Adj v0 v1 ∧ S.liftGraph.Adj v1 v2 ∧ S.liftGraph.Adj v2 v0 := by
  dsimp only
  have hsrc2 : ((S.facePerm ^ 2) d).src = (S.facePerm d).lbl.target := by
    have hsq : (S.facePerm ^ 2) d = S.facePerm (S.facePerm d) := by rw [sq]; rfl
    rw [hsq, S.facePerm_src]
  have htarget2 : ((S.facePerm ^ 2) d).lbl.target = d.src := by
    have hstep : (S.facePerm ^ 3) d = S.facePerm ((S.facePerm ^ 2) d) := by rw [pow_succ']; rfl
    rw [← S.facePerm_src ((S.facePerm ^ 2) d), ← hstep, hS.face_cube d]
  refine ⟨?_, ?_, ?_⟩
  · rw [liftGraph_adj]; simpa [add_sub_cancel_left] using d.mem
  · rw [liftGraph_adj]; simpa [hsrc2, add_sub_cancel_left] using (S.facePerm d).mem
  · rw [liftGraph_adj]
    have hdiff : p - (p + d.lbl.shift + (S.facePerm d).lbl.shift) =
        ((S.facePerm ^ 2) d).lbl.shift := by
      have hsum := hS.face_shift_sum d
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hsum ⊢
      omega
    rw [hdiff, ← htarget2]
    exact ((S.facePerm ^ 2) d).mem

end IsTriangulation

/-! ### 4. Degree Densities, Window Density, and Finite-Graph Spread Bridge -/

/-- The maximum degree occurring among the quotient vertices of `S`. -/
def torusMaxDegree : ℕ := Finset.univ.sup fun u : Fin N ↦ (S.neighbors u).length

/-- Definitional unfolding of `PeriodicTorusMap.torusMaxDegree`. -/
theorem torusMaxDegree_def :
    S.torusMaxDegree = Finset.univ.sup fun u : Fin N ↦ (S.neighbors u).length := by rfl

/-- Every quotient vertex has degree at most `S.torusMaxDegree`. -/
theorem length_le_torusMaxDegree (u : Fin N) : (S.neighbors u).length ≤ S.torusMaxDegree :=
  Finset.le_sup (f := fun v : Fin N ↦ (S.neighbors v).length) (Finset.mem_univ u)

/-- The minimum degree occurring among the quotient vertices of `S`. -/
def torusMinDegree : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hn⟩⟩) fun u : Fin N ↦ (S.neighbors u).length

/-- Definitional unfolding of `PeriodicTorusMap.torusMinDegree`. -/
theorem torusMinDegree_def :
    S.torusMinDegree = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, S.hn⟩⟩)
      fun u : Fin N ↦ (S.neighbors u).length := by rfl

/-- Every quotient vertex has degree at least `S.torusMinDegree`. -/
theorem torusMinDegree_le_length (u : Fin N) : S.torusMinDegree ≤ (S.neighbors u).length :=
  Finset.inf'_le _ (Finset.mem_univ u)

/-- The fraction of quotient vertices of `S` having degree `j`. -/
noncomputable def degreeDensity (j : ℕ) : ℝ :=
  ((Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `PeriodicTorusMap.degreeDensity`. -/
theorem degreeDensity_def (j : ℕ) :
    S.degreeDensity j =
      ((Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card : ℝ) / (N : ℝ) := by
  rfl

/-- Every degree density is nonnegative. -/
theorem degreeDensity_nonneg (j : ℕ) : 0 ≤ S.degreeDensity j := by
  rw [degreeDensity_def]; positivity

/-- The degree density vanishes strictly above `S.torusMaxDegree`. -/
theorem degreeDensity_eq_zero_of_torusMaxDegree_lt {j : ℕ} (hj : S.torusMaxDegree < j) :
    S.degreeDensity j = 0 := by
  rw [degreeDensity_def]
  have hempty : (Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u _ ↦ by have := S.length_le_torusMaxDegree u; omega
  simp [hempty]

/-- The degree densities over `0, 1, …, B` sum to `1` whenever `S.torusMaxDegree ≤ B`. -/
theorem sum_degreeDensity_eq_one {B : ℕ} (hB : S.torusMaxDegree ≤ B) :
    ∑ j ∈ Finset.range (B + 1), S.degreeDensity j = 1 := by
  simp_rw [degreeDensity_def]; rw [← Finset.sum_div]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin N)),
      (S.neighbors u).length ∈ Finset.range (B + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((S.length_le_torusMaxDegree u).trans hB))
  have hcard : ∑ j ∈ Finset.range (B + 1),
      (Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card = N := by
    simpa using (Finset.card_eq_sum_card_fiberwise hmaps).symm
  rw [show (∑ j ∈ Finset.range (B + 1),
      ((Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card : ℝ)) = (N : ℝ)
      by exact_mod_cast hcard, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt S.hn))]

/-- The degree-window density `∑ j ∈ [p, p + k], S.degreeDensity j`. -/
noncomputable def windowDensity (p k : ℕ) : ℝ := ∑ j ∈ Finset.Icc p (p + k), S.degreeDensity j

/-- Definitional unfolding of `PeriodicTorusMap.windowDensity`. -/
theorem windowDensity_def (p k : ℕ) :
    S.windowDensity p k = ∑ j ∈ Finset.Icc p (p + k), S.degreeDensity j := by rfl

/-- The window density equals the fraction of quotient vertices with degree in `[p, p + k]`. -/
theorem windowDensity_eq_card_div (p k : ℕ) :
    S.windowDensity p k =
      ((Finset.univ.filter fun u : Fin N ↦
        p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k).card : ℝ) / (N : ℝ) := by
  rw [windowDensity_def]; simp_rw [degreeDensity_def]; rw [← Finset.sum_div]; congr 1
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin N ↦
      p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k),
      (S.neighbors u).length ∈ Finset.Icc p (p + k) := fun u hu ↦
    Finset.mem_Icc.mpr (Finset.mem_filter.mp hu).2
  have hnat :
      (Finset.univ.filter fun u : Fin N ↦
        p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k).card =
      ∑ j ∈ Finset.Icc p (p + k),
        (Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj, h⟩⟩
  exact_mod_cast hnat.symm

/-- Every window density is nonnegative. -/
theorem windowDensity_nonneg (p k : ℕ) : 0 ≤ S.windowDensity p k := by
  rw [windowDensity_def]; exact Finset.sum_nonneg fun j _ ↦ S.degreeDensity_nonneg j

/-- Every window density is at most `1`. -/
theorem windowDensity_le_one (p k : ℕ) : S.windowDensity p k ≤ 1 := by
  rw [windowDensity_eq_card_div, div_le_one (Nat.cast_pos.mpr S.hn)]
  have hcard : (Finset.univ.filter fun u : Fin N ↦
      p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k).card ≤ N :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hcard

/-- The maximum degree-window density `w_k(S)` over all degree windows `[p, p + k]`. -/
noncomputable def maxWindowDensity (k : ℕ) : ℝ :=
  (Finset.range (S.torusMaxDegree + 1)).sup' (by simp) fun p ↦ S.windowDensity p k

/-- Definitional unfolding of `PeriodicTorusMap.maxWindowDensity`. -/
theorem maxWindowDensity_def (k : ℕ) :
    S.maxWindowDensity k =
      (Finset.range (S.torusMaxDegree + 1)).sup' (by simp) fun p ↦ S.windowDensity p k := by rfl

/-- The maximum window density is nonnegative. -/
theorem maxWindowDensity_nonneg (k : ℕ) : 0 ≤ S.maxWindowDensity k := by
  rw [maxWindowDensity_def]
  exact le_trans (S.windowDensity_nonneg 0 k)
    (Finset.le_sup' (f := fun p ↦ S.windowDensity p k) (by simp))

/-- Every degree-window sum `∑ j ∈ [p, p + k], S.degreeDensity j` is at most
`S.maxWindowDensity k`. -/
theorem degreeWindow_sum_le_maxWindowDensity (p k : ℕ) :
    ∑ j ∈ Finset.Icc p (p + k), S.degreeDensity j ≤ S.maxWindowDensity k := by
  change S.windowDensity p k ≤ S.maxWindowDensity k
  by_cases hp : p ≤ S.torusMaxDegree
  · rw [maxWindowDensity_def]
    exact Finset.le_sup' (f := fun r ↦ S.windowDensity r k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
  · have hzero : S.windowDensity p k = 0 := by
      rw [windowDensity_def]
      exact Finset.sum_eq_zero fun j hj ↦
        S.degreeDensity_eq_zero_of_torusMaxDegree_lt (by rw [Finset.mem_Icc] at hj; omega)
    rw [hzero]; exact S.maxWindowDensity_nonneg k

/-- The maximum window density is attained at some window start `p : ℕ`. -/
theorem exists_windowDensity_eq_maxWindowDensity (k : ℕ) :
    ∃ p : ℕ, S.windowDensity p k = S.maxWindowDensity k := by
  rw [maxWindowDensity_def]
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (S.torusMaxDegree + 1))
    (by simp) (fun r ↦ S.windowDensity r k)
  exact ⟨p, hp.symm⟩

/-- Upper-bound characterization of `S.maxWindowDensity k`. -/
theorem maxWindowDensity_le_iff {k : ℕ} {c : ℝ} :
    S.maxWindowDensity k ≤ c ↔ ∀ p : ℕ, S.windowDensity p k ≤ c := by
  refine ⟨fun h p ↦ le_trans (S.degreeWindow_sum_le_maxWindowDensity p k) h, fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := S.exists_windowDensity_eq_maxWindowDensity k
  rw [← hp]; exact h p

/-- The maximum window density is at most `1`. -/
theorem maxWindowDensity_le_one (k : ℕ) : S.maxWindowDensity k ≤ 1 :=
  S.maxWindowDensity_le_iff.mpr fun p ↦ S.windowDensity_le_one p k

/-- `maxWindowDensity` is monotone in the window width `k`. -/
theorem maxWindowDensity_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    S.maxWindowDensity k₁ ≤ S.maxWindowDensity k₂ := by
  refine S.maxWindowDensity_le_iff.mpr fun p ↦
    le_trans ?_ (S.degreeWindow_sum_le_maxWindowDensity p k₂)
  rw [windowDensity_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
    fun j _ _ ↦ S.degreeDensity_nonneg j

/-- When all distinct occurring quotient degrees are separated by strictly more than `k`,
the maximum window density equals the supremum of single-degree densities. -/
theorem maxWindowDensity_eq_iSup_of_separated {k : ℕ}
    (hsep : ∀ u v : Fin N, (S.neighbors u).length ≠ (S.neighbors v).length →
      (S.neighbors u).length + k < (S.neighbors v).length ∨
        (S.neighbors v).length + k < (S.neighbors u).length) :
    S.maxWindowDensity k = ⨆ u : Fin N, S.degreeDensity (S.neighbors u).length := by
  have : Nonempty (Fin N) := ⟨⟨0, S.hn⟩⟩
  have hbdd : BddAbove (Set.range fun u : Fin N ↦ S.degreeDensity (S.neighbors u).length) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine S.maxWindowDensity_le_iff.mpr fun p ↦ ?_
    rw [windowDensity_eq_card_div]
    by_cases hne : (Finset.univ.filter fun u : Fin N ↦
        p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hfilt : (Finset.univ.filter fun u : Fin N ↦
            p ≤ (S.neighbors u).length ∧ (S.neighbors u).length ≤ p + k) =
          (Finset.univ.filter fun u : Fin N ↦
            (S.neighbors u).length = (S.neighbors u₀).length) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀ ⊢
        refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hu₀⟩
        by_contra hne_deg; rcases hsep v u₀ hne_deg with hlt | hlt <;> omega
      rw [hfilt, ← degreeDensity_def]; exact le_ciSup hbdd u₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div]
      exact le_trans (S.degreeDensity_nonneg _) (le_ciSup hbdd ⟨0, S.hn⟩)
  · refine ciSup_le fun u ↦
      le_trans ?_ (S.degreeWindow_sum_le_maxWindowDensity (S.neighbors u).length k)
    exact Finset.single_le_sum (fun j _ ↦ S.degreeDensity_nonneg j) (by simp)

/-- Scaling bridge to `SimpleGraph.degreeSpreadNum`: if a finite simple graph `G` has vertex
count `m * N` (`m > 0`) and each degree multiplicity equals `m` times the quotient degree count
of `S`, then `G.degreeSpreadNum k / |V| = S.maxWindowDensity k`. -/
theorem degreeSpreadNum_div_card_eq_maxWindowDensity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card V = m * N)
    (hmult : ∀ j : ℕ, G.degreeCount j =
      m * (Finset.univ.filter fun u : Fin N ↦ (S.neighbors u).length = j).card)
    (k : ℕ) :
    (G.degreeSpreadNum k : ℝ) / (Fintype.card V : ℝ) = S.maxWindowDensity k := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by
    rw [hcard, Nat.cast_mul]; exact mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr S.hn)
  have hwin : ∀ p : ℕ, (G.degreeWindowCount p k : ℝ) / (Fintype.card V : ℝ) =
      S.windowDensity p k := fun p ↦ by
    rw [G.degreeWindowCount_def, windowDensity_def]; simp_rw [hmult, degreeDensity_def]
    rw [← Finset.mul_sum, Nat.cast_mul, hcard, Nat.cast_mul, ← Finset.sum_div,
      mul_div_mul_left _ _ hmR]; simp only [Nat.cast_sum]
  apply le_antisymm
  · obtain ⟨p, hp⟩ := G.exists_degreeWindowCount_eq_degreeSpreadNum k
    rw [← hp, hwin p]; exact S.degreeWindow_sum_le_maxWindowDensity p k
  · refine S.maxWindowDensity_le_iff.mpr fun p ↦ ?_
    rw [← hwin p]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (G.degreeWindowCount_le_degreeSpreadNum p k)) hVR.le

end PeriodicTorusMap

/-! ### 5. Concrete Benchmark: The Triangular Lattice ($N = 1$) -/

/-- The canonical $1$-vertex torus rotation map whose lift is the $6$-regular triangular
lattice in $\mathbb{Z}^2$, with cyclic outgoing shifts
`(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)`. -/
@[expose]
def triangularLatticeMap : PeriodicTorusMap 1 where
  hn := Nat.one_pos
  neighbors _ :=
    [⟨0, (1, 0)⟩, ⟨0, (0, 1)⟩, ⟨0, (-1, 1)⟩, ⟨0, (-1, 0)⟩, ⟨0, (0, -1)⟩, ⟨0, (1, -1)⟩]
  nodup_neighbors u := by fin_cases u; decide
  no_self_zero_shift u := by fin_cases u; decide
  symm_opposite u lbl hlbl := by
    fin_cases u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlbl
    rcases hlbl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of the neighbour list of `SimpleGraph.triangularLatticeMap`. -/
@[simp]
theorem triangularLatticeMap_neighbors (u : Fin 1) :
    triangularLatticeMap.neighbors u =
      [⟨0, (1, 0)⟩, ⟨0, (0, 1)⟩, ⟨0, (-1, 1)⟩, ⟨0, (-1, 0)⟩, ⟨0, (0, -1)⟩, ⟨0, (1, -1)⟩] := by
  rfl

private def triDart (i : Fin 6) : triangularLatticeMap.TorusDart :=
  ⟨0, (triangularLatticeMap.neighbors 0)[i.1]'(by simp [triangularLatticeMap_neighbors]),
    List.getElem_mem _⟩

private theorem triDart_surj (d : triangularLatticeMap.TorusDart) :
    ∃ i : Fin 6, triDart i = d := by
  rcases d with ⟨u, lbl, hmem⟩
  fin_cases u
  have hlen : (triangularLatticeMap.neighbors 0).length = 6 := by
    simp [triangularLatticeMap_neighbors]
  let idx := (triangularLatticeMap.neighbors 0).idxOf lbl
  have hidx : idx < 6 := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hmem
  exact ⟨⟨idx, hidx⟩, PeriodicTorusMap.TorusDart.ext rfl (List.getElem_idxOf (by omega))⟩

/-- The triangular lattice map is a valid torus triangulation. -/
theorem triangularLatticeMap_isTriangulation :
    triangularLatticeMap.IsTriangulation where
  dart_sum := by simp [triangularLatticeMap_neighbors]
  face_cube d := by obtain ⟨i, rfl⟩ := triDart_surj d; revert i; decide
  face_ne_self d := by obtain ⟨i, rfl⟩ := triDart_surj d; revert i; decide
  face_shift_sum d := by obtain ⟨i, rfl⟩ := triDart_surj d; revert i; decide
  quotient_connected u v := by fin_cases u; fin_cases v; exact Relation.ReflTransGen.refl
  holonomy_eq_top := by
    refine triangularLatticeMap.closedWalkShifts_eq_top_of_mem_basis 0 ?_ ?_
    · exact SimpleGraph.Adj.reachable (by
        rw [PeriodicTorusMap.liftGraph_adj, triangularLatticeMap_neighbors]; decide)
    · exact SimpleGraph.Adj.reachable (by
        rw [PeriodicTorusMap.liftGraph_adj, triangularLatticeMap_neighbors]; decide)

/-- Every vertex of the lifted triangular lattice has degree `6`. -/
theorem triangularLattice_degree (x : Fin 1 × ℤ × ℤ)
    [Fintype (triangularLatticeMap.liftGraph.neighborSet x)] :
    triangularLatticeMap.liftGraph.degree x = 6 := by
  rw [triangularLatticeMap.liftGraph_degree, triangularLatticeMap_neighbors]; rfl

/-- The lifted triangular lattice is connected. -/
theorem triangularLatticeMap_connected :
    triangularLatticeMap.liftGraph.Connected :=
  triangularLatticeMap_isTriangulation.liftGraph_connected

/-- The maximum degree-window density of the triangular lattice equals `1` for every `k`. -/
theorem triangularLatticeMap_maxWindowDensity (k : ℕ) :
    triangularLatticeMap.maxWindowDensity k = 1 := by
  apply le_antisymm (triangularLatticeMap.maxWindowDensity_le_one k)
  have hdeg : triangularLatticeMap.degreeDensity 6 = 1 := by
    rw [PeriodicTorusMap.degreeDensity_def]
    have hfilt : (Finset.univ.filter fun u : Fin 1 ↦
        (triangularLatticeMap.neighbors u).length = 6) = Finset.univ := by
      ext u; simp [triangularLatticeMap_neighbors]
    rw [hfilt]; simp
  have hle : triangularLatticeMap.degreeDensity 6 ≤
      ∑ j ∈ Finset.Icc 6 (6 + k), triangularLatticeMap.degreeDensity j :=
    Finset.single_le_sum (fun j _ ↦ triangularLatticeMap.degreeDensity_nonneg j) (by simp)
  rw [hdeg] at hle
  exact le_trans hle (triangularLatticeMap.degreeWindow_sum_le_maxWindowDensity 6 k)

end SimpleGraph
