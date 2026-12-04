/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Rotation Systems from Cyclic Neighbor Lists

Develops a general toolkit for constructing genus-zero combinatorial rotation systems
(`SimpleGraph.PlanarRotation`) on finite simple graphs from explicit vertex-wise cyclic neighbor
transitions or cyclic neighbor lists under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.cyclicSucc`: cyclic successor of an element in a list.
* `PaperLib.SimpleGraph.rotPermOfNext`: dart permutation induced by mutually inverse vertex-wise
  neighbor transitions `(next, prev)`.
* `PaperLib.SimpleGraph.planarRotationOfTriangulation`: constructs a `SimpleGraph.PlanarRotation`
  from cyclic triangulation neighbor transitions `(next, prev)` satisfying `|Dart(G)| + 12 = 6|V|`.
* `PaperLib.SimpleGraph.planarRotationOfCyclicLists`: specializes
  `PaperLib.SimpleGraph.planarRotationOfTriangulation` to vertex-wise cyclic neighbor lists.

## Main results

* `PaperLib.Equiv.Perm.orbitCount_of_order_three`: `3 * TauCeti.orbitCount φ = Fintype.card X`
  for any fixed-point-free permutation `φ` of order dividing `3` on a finite type `X`.
* `PaperLib.SimpleGraph.rotPermOfNext_pow`: iterates of `rotPermOfNext` act by iterating
  `next u` on the head vertex.
* `PaperLib.SimpleGraph.rotPermOfNext_sameCycle_iff`: two darts lie in the same cycle of
  `rotPermOfNext` if and only if they share the same tail vertex, given transitive base neighbors.
* `PaperLib.SimpleGraph.planarRotationOfTriangulation_rot` and
  `PaperLib.SimpleGraph.planarRotationOfCyclicLists_rot`: the rotation permutation of both
  constructors is `rotPermOfNext`.

## References

* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib

namespace Equiv.Perm

/-- Any fixed-point-free permutation `φ` on a finite type `X` satisfying `φ (φ (φ x)) = x` for
all `x` has `3 * TauCeti.orbitCount φ = Fintype.card X`. -/
theorem orbitCount_of_order_three {X : Type*} [Fintype X] (φ : Equiv.Perm X)
    (h3 : ∀ x : X, φ (φ (φ x)) = x) (hne : ∀ x : X, φ x ≠ x) :
    3 * TauCeti.orbitCount φ = Fintype.card X := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid φ)) := Fintype.ofFinite _
  have hinv : ∀ y : X, φ⁻¹ y = φ (φ y) := fun y ↦
    φ.injective (by
      have h1 : (φ * φ⁻¹) y = y := by rw [mul_inv_cancel, Equiv.Perm.one_apply]
      rw [Equiv.Perm.mul_apply] at h1
      rw [h1, h3 y])
  have hzpow : ∀ (k : ℤ) (d : X),
      (φ ^ k) d = d ∨ (φ ^ k) d = φ d ∨ (φ ^ k) d = φ (φ d) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact fun _ ↦ Or.inl rfl
    | succ k ih =>
      intro d
      rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih d with h | h | h
      · rw [h]; exact Or.inr (Or.inl rfl)
      · rw [h]; exact Or.inr (Or.inr rfl)
      · rw [h, h3 d]; exact Or.inl rfl
    | pred k ih =>
      intro d
      rw [sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv]
      rcases ih d with h | h | h
      · rw [h]; exact Or.inr (Or.inr rfl)
      · rw [h, h3 d]; exact Or.inl rfl
      · rw [h, h3 d]; exact Or.inr (Or.inl rfl)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (Equiv.Perm.SameCycle.setoid φ))
    (s := (Finset.univ : Finset X)) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
      (Finset.univ.filter fun x : X ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x = q).card = 3 := by
    intro q
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    have hset : (Finset.univ.filter fun x : X ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x = ⟦d⟧) =
        ({d, φ d, φ (φ d)} : Finset X) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hsc
        obtain ⟨k, hk⟩ := hsc.symm
        rw [← hk]
        exact hzpow k d
      · rintro (rfl | rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl φ x
        · exact Equiv.Perm.SameCycle.symm ⟨1, rfl⟩
        · refine Equiv.Perm.SameCycle.symm ⟨2, ?_⟩
          change (φ * φ) d = φ (φ d)
          rfl
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun h ↦ hne d (φ.injective h).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨(hne d).symm, fun h ↦ hne d ?_⟩
      have h' := congrArg φ h
      rw [h3 d] at h'
      exact h'
  have htot : (Finset.univ : Finset X).card =
      ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid φ), 3 := by
    rw [hsum]
    exact Finset.sum_congr rfl fun q _ ↦ hfib q
  rw [Finset.card_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card, mul_comm]
  exact htot.symm

end Equiv.Perm

namespace SimpleGraph

section CyclicSucc

/-- Cyclic successor of `x` in `l`: returns the entry immediately following the first occurrence
of `x` in `l`, wrapping around to the head of `l` if `x` is at the end or absent (and returning `x`
when `l` is empty). -/
@[expose]
def cyclicSucc {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  match l with
  | [] => x
  | first :: _ => aux first l
where
  /-- Auxiliary tail-recursive scan returning the successor of `x` or wrapping to `first`. -/
  aux (first : α) : List α → α
    | [] => first
    | [_] => first
    | a :: b :: rest => if a = x then b else aux first (b :: rest)

@[simp]
theorem cyclicSucc_nil {α : Type*} [DecidableEq α] (x : α) :
    cyclicSucc ([] : List α) x = x := rfl

@[simp]
theorem cyclicSucc_singleton {α : Type*} [DecidableEq α] (a x : α) :
    cyclicSucc [a] x = a := rfl

end CyclicSucc

section RotPermOfNext

/-- The dart permutation sending `(u, v)` to `(u, next u v)` induced by mutually inverse
vertex-wise neighbor transitions `next` and `prev`. -/
@[expose]
def rotPermOfNext {V : Type*} (G : SimpleGraph V) (next prev : V → V → V)
    (hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v))
    (hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v))
    (hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v)
    (hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v) :
    Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, next d.fst d.snd), hnext d.adj⟩
  invFun d := ⟨(d.fst, prev d.fst d.snd), hprev d.adj⟩
  left_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext rfl (hleft d.adj)
  right_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext rfl (hright d.adj)

@[simp]
theorem rotPermOfNext_fst {V : Type*} {G : SimpleGraph V} {next prev : V → V → V}
    {hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v)}
    {hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v)}
    {hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v}
    {hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v}
    (d : G.Dart) :
    (rotPermOfNext G next prev hnext hprev hleft hright d).fst = d.fst :=
  rfl

@[simp]
theorem rotPermOfNext_snd {V : Type*} {G : SimpleGraph V} {next prev : V → V → V}
    {hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v)}
    {hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v)}
    {hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v}
    {hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v}
    (d : G.Dart) :
    (rotPermOfNext G next prev hnext hprev hleft hright d).snd = next d.fst d.snd :=
  rfl

/-- Iterating `rotPermOfNext` fixes the tail vertex `d.fst` and iterates `next d.fst` on `d.snd`. -/
theorem rotPermOfNext_pow {V : Type*} {G : SimpleGraph V} {next prev : V → V → V}
    {hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v)}
    {hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v)}
    {hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v}
    {hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v}
    (k : ℕ) (d : G.Dart) :
    ((rotPermOfNext G next prev hnext hprev hleft hright ^ k) d).fst = d.fst ∧
      ((rotPermOfNext G next prev hnext hprev hleft hright ^ k) d).snd =
        (next d.fst)^[k] d.snd := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, rotPermOfNext_fst, rotPermOfNext_snd, ih.left, ih.right,
      Function.iterate_succ_apply']
    exact ⟨rfl, rfl⟩

private lemma rotPermOfNext_zpow_fst {V : Type*} {G : SimpleGraph V} {next prev : V → V → V}
    {hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v)}
    {hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v)}
    {hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v}
    {hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v}
    (k : ℤ) (d : G.Dart) :
    ((rotPermOfNext G next prev hnext hprev hleft hright ^ k) d).fst = d.fst := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, rotPermOfNext_fst, ih]
  | pred k ih =>
    have hinv : ∀ x : G.Dart,
        ((rotPermOfNext G next prev hnext hprev hleft hright)⁻¹ x).fst = x.fst :=
      fun _ ↦ rfl
    rw [sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

/-- Two darts lie in the same cycle of `rotPermOfNext` if and only if they have the same tail
vertex, provided every neighbor of `u` is reachable from `base u` by iterating `next u`. -/
theorem rotPermOfNext_sameCycle_iff {V : Type*} {G : SimpleGraph V} {next prev : V → V → V}
    {hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v)}
    {hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v)}
    {hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v}
    {hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v}
    (base : V → V) (hbase : ∀ u : V, G.Adj u (base u))
    (horb : ∀ u v : V, G.Adj u v → ∃ k : ℕ, (next u)^[k] (base u) = v)
    (d₁ d₂ : G.Dart) :
    (rotPermOfNext G next prev hnext hprev hleft hright).SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
  let ρ := rotPermOfNext G next prev hnext hprev hleft hright
  constructor
  · rintro ⟨k, rfl⟩
    exact (rotPermOfNext_zpow_fst k d₁).symm
  · intro hfst
    let u := d₁.fst
    let d₀ : G.Dart := ⟨(u, base u), hbase u⟩
    have hadj₁ : G.Adj u d₁.snd := d₁.adj
    have hadj₂ : G.Adj u d₂.snd := by
      dsimp only [u]
      rw [hfst]
      exact d₂.adj
    obtain ⟨k₁, hk₁⟩ := horb u d₁.snd hadj₁
    obtain ⟨k₂, hk₂⟩ := horb u d₂.snd hadj₂
    have hc₁ : ρ.SameCycle d₀ d₁ := by
      refine ⟨(k₁ : ℤ), ?_⟩
      rw [zpow_natCast]
      apply SimpleGraph.Dart.ext
      exact Prod.ext (rotPermOfNext_pow k₁ d₀).left
        ((rotPermOfNext_pow k₁ d₀).right.trans hk₁)
    have hc₂ : ρ.SameCycle d₀ d₂ := by
      refine ⟨(k₂ : ℤ), ?_⟩
      rw [zpow_natCast]
      apply SimpleGraph.Dart.ext
      exact Prod.ext ((rotPermOfNext_pow k₂ d₀).left.trans hfst)
        ((rotPermOfNext_pow k₂ d₀).right.trans hk₂)
    exact hc₁.symm.trans hc₂

end RotPermOfNext

section PlanarRotationConstructors

/-- Constructs a genus-zero `SimpleGraph.PlanarRotation G` on a finite simple graph `G` from
vertex-wise triangulation neighbor transitions `(next, prev)` and base neighbors `base` satisfying
`|Dart(G)| + 12 = 6|V|`. -/
def planarRotationOfTriangulation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (next prev : V → V → V) (base : V → V)
    (hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v))
    (hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v))
    (hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v)
    (hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v)
    (hbase : ∀ u : V, G.Adj u (base u))
    (horb : ∀ u v : V, G.Adj u v → ∃ k : ℕ, (next u)^[k] (base u) = v)
    (hface3 : ∀ ⦃u v : V⦄, G.Adj u v →
      let f : V × V → V × V := fun p ↦ (next p.fst p.snd, p.fst)
      f (f (f (u, v))) = (u, v))
    (hcard : Nat.card G.Dart + 12 = 6 * Fintype.card V) :
    _root_.SimpleGraph.PlanarRotation G where
  rot := rotPermOfNext G next prev hnext hprev hleft hright
  fst_rot _ := rfl
  sameCycle_of_fst_eq d₁ d₂ h :=
    (rotPermOfNext_sameCycle_iff base hbase horb d₁ d₂).mpr h
  euler_eq_two := by
    classical
    let ρ := rotPermOfNext G next prev hnext hprev hleft hright
    have hV : TauCeti.orbitCount ρ = Fintype.card V := by
      let eqv : Quotient (Equiv.Perm.SameCycle.setoid ρ) ≃ V :=
        { toFun := Quotient.lift (fun d : G.Dart ↦ d.fst)
            fun _ _ h ↦ (rotPermOfNext_sameCycle_iff base hbase horb _ _).mp h
          invFun := fun u ↦ ⟦⟨(u, base u), hbase u⟩⟧
          left_inv := fun q ↦ Quotient.inductionOn q fun d ↦
            Quotient.sound ((rotPermOfNext_sameCycle_iff base hbase horb _ _).mpr rfl)
          right_inv := fun _ ↦ rfl }
      rw [TauCeti.orbitCount_def, Nat.card_congr eqv, Nat.card_eq_fintype_card]
    have hE := (_root_.SimpleGraph.dartRev_isPerfectMatching G).two_mul_orbitCount
    let φ : Equiv.Perm G.Dart := _root_.SimpleGraph.dartRev G * ρ
    have hφ_step : ∀ d : G.Dart, (φ d).toProd = (next d.fst d.snd, d.fst) := fun _ ↦ rfl
    have hφ3 : ∀ d : G.Dart, φ (φ (φ d)) = d := by
      intro d
      apply SimpleGraph.Dart.ext
      have h3 := hface3 d.adj
      dsimp only at h3
      rw [hφ_step, hφ_step, hφ_step]
      exact h3
    have hφne : ∀ d : G.Dart, φ d ≠ d := by
      intro d heq
      have hsnd : (φ d).snd = d.snd := congrArg (fun x : G.Dart ↦ x.snd) heq
      change d.fst = d.snd at hsnd
      exact d.adj.ne hsnd
    have hF := PaperLib.Equiv.Perm.orbitCount_of_order_three φ hφ3 hφne
    rw [← Nat.card_eq_fintype_card] at hF
    rw [hV]
    change (Fintype.card V : ℤ) + TauCeti.orbitCount (_root_.SimpleGraph.dartRev G) +
        TauCeti.orbitCount φ = (Nat.card G.Dart : ℤ) + 2
    omega

/-- The rotation permutation of `planarRotationOfTriangulation` is `rotPermOfNext`. -/
@[simp]
theorem planarRotationOfTriangulation_rot {V : Type*} [Fintype V] (G : SimpleGraph V)
    (next prev : V → V → V) (base : V → V)
    (hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (next u v))
    (hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (prev u v))
    (hleft : ∀ ⦃u v : V⦄, G.Adj u v → prev u (next u v) = v)
    (hright : ∀ ⦃u v : V⦄, G.Adj u v → next u (prev u v) = v)
    (hbase : ∀ u : V, G.Adj u (base u))
    (horb : ∀ u v : V, G.Adj u v → ∃ k : ℕ, (next u)^[k] (base u) = v)
    (hface3 : ∀ ⦃u v : V⦄, G.Adj u v →
      let f : V × V → V × V := fun p ↦ (next p.fst p.snd, p.fst)
      f (f (f (u, v))) = (u, v))
    (hcard : Nat.card G.Dart + 12 = 6 * Fintype.card V) :
    (planarRotationOfTriangulation G next prev base hnext hprev hleft hright hbase horb
      hface3 hcard).rot = rotPermOfNext G next prev hnext hprev hleft hright := by
  rfl

/-- Constructs a genus-zero `SimpleGraph.PlanarRotation G` on a finite simple graph `G` from
vertex-wise cyclic neighbor lists `rotList` whose cyclic successors and reversed cyclic successors
form a triangulation satisfying `|Dart(G)| + 12 = 6|V|`. -/
def planarRotationOfCyclicLists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rotList : V → List V) (defaultV : V)
    (hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (cyclicSucc (rotList u) v))
    (hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (cyclicSucc (rotList u).reverse v))
    (hleft : ∀ ⦃u v : V⦄, G.Adj u v →
      cyclicSucc (rotList u).reverse (cyclicSucc (rotList u) v) = v)
    (hright : ∀ ⦃u v : V⦄, G.Adj u v →
      cyclicSucc (rotList u) (cyclicSucc (rotList u).reverse v) = v)
    (hbase : ∀ u : V, G.Adj u ((rotList u).headD defaultV))
    (horb : ∀ u v : V, G.Adj u v →
      ∃ k : ℕ, (cyclicSucc (rotList u))^[k] ((rotList u).headD defaultV) = v)
    (hface3 : ∀ ⦃u v : V⦄, G.Adj u v →
      let f : V × V → V × V := fun p ↦ (cyclicSucc (rotList p.fst) p.snd, p.fst)
      f (f (f (u, v))) = (u, v))
    (hcard : Nat.card G.Dart + 12 = 6 * Fintype.card V) :
    _root_.SimpleGraph.PlanarRotation G :=
  planarRotationOfTriangulation G
    (fun u v ↦ cyclicSucc (rotList u) v)
    (fun u v ↦ cyclicSucc (rotList u).reverse v)
    (fun u ↦ (rotList u).headD defaultV)
    hnext hprev hleft hright hbase horb hface3 hcard

/-- The rotation permutation of `planarRotationOfCyclicLists` is `rotPermOfNext` for
`cyclicSucc`. -/
@[simp]
theorem planarRotationOfCyclicLists_rot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (rotList : V → List V) (defaultV : V)
    (hnext : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (cyclicSucc (rotList u) v))
    (hprev : ∀ ⦃u v : V⦄, G.Adj u v → G.Adj u (cyclicSucc (rotList u).reverse v))
    (hleft : ∀ ⦃u v : V⦄, G.Adj u v →
      cyclicSucc (rotList u).reverse (cyclicSucc (rotList u) v) = v)
    (hright : ∀ ⦃u v : V⦄, G.Adj u v →
      cyclicSucc (rotList u) (cyclicSucc (rotList u).reverse v) = v)
    (hbase : ∀ u : V, G.Adj u ((rotList u).headD defaultV))
    (horb : ∀ u v : V, G.Adj u v →
      ∃ k : ℕ, (cyclicSucc (rotList u))^[k] ((rotList u).headD defaultV) = v)
    (hface3 : ∀ ⦃u v : V⦄, G.Adj u v →
      let f : V × V → V × V := fun p ↦ (cyclicSucc (rotList p.fst) p.snd, p.fst)
      f (f (f (u, v))) = (u, v))
    (hcard : Nat.card G.Dart + 12 = 6 * Fintype.card V) :
    (planarRotationOfCyclicLists G rotList defaultV hnext hprev hleft hright hbase horb
      hface3 hcard).rot =
      rotPermOfNext G (fun u v ↦ cyclicSucc (rotList u) v)
        (fun u v ↦ cyclicSucc (rotList u).reverse v) hnext hprev hleft hright := by
  rfl

private def k4RotList : Fin 4 → List (Fin 4)
  | 0 => [1, 2, 3]
  | 1 => [2, 0, 3]
  | 2 => [3, 0, 1]
  | 3 => [1, 0, 2]

example : _root_.SimpleGraph.PlanarRotation (⊤ : SimpleGraph (Fin 4)) :=
  planarRotationOfCyclicLists (⊤ : SimpleGraph (Fin 4)) k4RotList 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u v h ↦ by
      have hfin : ∀ a b : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj a b →
          ∃ k : Fin 4, (cyclicSucc (k4RotList a))^[k.val] ((k4RotList a).headD 0) = b := by
        decide
      obtain ⟨k, hk⟩ := hfin u v h
      exact ⟨k.val, hk⟩)
    (by decide)
    (by
      rw [Nat.card_eq_fintype_card]
      decide)

end PlanarRotationConstructors

end SimpleGraph

end PaperLib
