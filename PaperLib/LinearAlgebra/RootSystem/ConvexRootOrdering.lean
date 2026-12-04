/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import TauCeti.GroupTheory.Coxeter.Matsumoto

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Normal Orderings, Circular Normal Orderings, and Bipartite Inversion Shifts

Given a root pairing `P : RootPairing ι R M N` with base `b : P.Base`, this module develops the
combinatorial and Weyl-group theory of convex (normal) orderings of positive roots, Khoroshkin--
Tolstoy circular normal orderings of the full root system, and bipartite Weyl involution inversion
decompositions and circular shifts:

1. **Convex (Normal) Orderings of Positive Roots**:
   * `RootPairing.Base.IsNormalRootList` and `RootPairing.Base.NormalRootOrdering`: duplicate-free
     enumerations `β₁, …, β_D` of `TauCeti.posRoots P b` satisfying strict betweenness
     `a < c < d` whenever `a < d` and `P.root β_c = P.root β_a + P.root β_d`;
   * Extremal simple-root theorem (`head_mem_support_of_isNormalRootList`,
     `getLast_mem_support_of_isNormalRootList`): the first and last roots of any normal ordering
     are simple roots in `b.support`;
   * Reflection rotation (`RootPairing.rotateNormalRootList`): moving the initial simple root `α_i`
     to the end while applying `s_i` to the remaining positive roots preserves `IsNormalRootList`;
   * **Papi--Zhelobenko Reduced-Word Correspondence**:
     `wordPrefixRoot`, `isNormalRootList_ofFn_wordPrefixRoot` (every reduced word of
     `TauCeti.longestElement P b` enumerates `posRoots P b` in normal order, with Zhelobenko's
     reflection factorization `wordProd_eq_prod_reverse_ofIdx`), and the converse reconstruction
     `exists_reduced_longestElement_of_isNormalRootList` together with Matsumoto braid-equivalence
     connectedness `braidEquivalent_of_normalRootOrdering`.
2. **Khoroshkin--Tolstoy Circular Normal Orderings**:
   * `RootPairing.circularRootList`, `RootPairing.Base.circularSteps`,
     `RootPairing.Base.IsMinimalCircularArc`: cyclic `2D`-root arrangement
     `(β₁, …, β_D, -β₁, …, -β_D)` around the circle with clockwise minimal arcs of step count
     `< D`;
   * **Minimal-Arc Convexity** (`isMinimalCircularArc_root_add`, Khoroshkin--Tolstoy 1991,
     Proposition 3.3): if `[p, q]` is a minimal circular arc and `CL[r] = CL[p] + CL[q]` is a root,
     then `r` lies strictly inside the arc (`[p, r]` and `[r, q]` are minimal arcs with additive
     clockwise step counts);
   * Half-circle positive systems (`RootPairing.circularHalfSystem`): every contiguous arc of length
     `D` on the circular normal ordering partitions `ι` into `S ⊔ (-S)` and is closed under root
     addition.
3. **Bipartite Weyl Involution Disjointness and Circular-Shift Length Invariance**:
   * `inversions_mul_involutions_of_disjoint`: for involutions `s₁, s₂ : P.weylGroup` (`s₁² = 1`,
     `s₂² = 1`), `Disjoint (inversions P b s₁) (inversions P b s₂)` implies
     `inversions P b (s₁ * s₂) = inversions P b s₂ ∪ (s₂ '' inversions P b s₁)` (disjoint) and
     additivity `l(s₁ * s₂) = l(s₁) + l(s₂)`;
   * `ncard_shiftedInversions_eq_ncard_inversions`: for any subset `A ⊆ inversions P b s₁` under a
     bipartite involution factorization `s = s₁ * s₂` with
     `s₂ '' inversions P b s₁ ⊆ posRoots P b \ (inversions P b s₁ ∪ inversions P b s₂)`, flipping
     `A ↦ -A` yields `(posRoots P b \ A) ∪ (-A)` with the exact same `s`-inversion count `l(s)`.

## Main declarations

* `RootPairing.Base.IsNormalRootList`, `RootPairing.Base.NormalRootOrdering`,
  `RootPairing.Base.reverse_isNormalRootList`,
  `RootPairing.Base.head_mem_support_of_isNormalRootList`,
  `RootPairing.Base.getLast_mem_support_of_isNormalRootList`,
  `RootPairing.rotateNormalRootList`, `RootPairing.Base.isNormalRootList_rotateNormalRootList`.
* `RootPairing.Base.wordPrefixRoot`, `RootPairing.Base.wordProd_eq_prod_reverse_ofIdx`,
  `RootPairing.Base.isNormalRootList_ofFn_wordPrefixRoot`,
  `RootPairing.Base.exists_reduced_longestElement_of_isNormalRootList`,
  `RootPairing.Base.braidEquivalent_of_normalRootOrdering`.
* `RootPairing.circularRootList`, `RootPairing.Base.circularSteps`,
  `RootPairing.Base.IsMinimalCircularArc`, `RootPairing.Base.isMinimalCircularArc_root_add`,
  `RootPairing.circularHalfSystem`, `RootPairing.Base.add_mem_circularHalfSystem`.
* `RootPairing.Base.inversions_mul_involutions_of_disjoint`,
  `RootPairing.Base.ncard_inversions_mul_involutions_of_disjoint`,
  `RootPairing.setInversions`, `RootPairing.Base.shiftedPosSet`,
  `RootPairing.Base.shiftedInversions_eq`,
  `RootPairing.Base.ncard_shiftedInversions_eq_ncard_inversions`.
-/

public noncomputable section

open Function Set

namespace RootPairing

section PairingLevelDefs

variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Set-level inversions `{i ∈ S | P.weylGroupToPerm w i ∉ S}` of `w : P.weylGroup` with respect to
an arbitrary subset `S ⊆ ι` of root indices. -/
def setInversions (S : Set ι) (w : P.weylGroup) : Set ι :=
  { i ∈ S | P.weylGroupToPerm w i ∉ S }

@[simp]
theorem mem_setInversions_iff (S : Set ι) (w : P.weylGroup) (i : ι) :
    i ∈ P.setInversions S w ↔ i ∈ S ∧ P.weylGroupToPerm w i ∉ S :=
  Iff.rfl

@[simp]
theorem setInversions_posRoots [CharZero R] (b : P.Base) (w : P.weylGroup) :
    P.setInversions (TauCeti.posRoots P b) w = TauCeti.inversions P b w := by
  ext i
  simp [mem_setInversions_iff, TauCeti.mem_inversions]

/-- Rotating a normal root list `(i :: T)` by moving `i` to the end and reflecting `T` in `i`. -/
def rotateNormalRootList (i : ι) (T : List ι) : List ι :=
  T.map (P.reflectionPerm i) ++ [i]

theorem rotateNormalRootList_def (i : ι) (T : List ι) :
    P.rotateNormalRootList i T = T.map (P.reflectionPerm i) ++ [i] := by
  rw [rotateNormalRootList]

@[simp]
theorem length_rotateNormalRootList (i : ι) (T : List ι) :
    (P.rotateNormalRootList i T).length = (i :: T).length := by
  rw [rotateNormalRootList_def]
  simp

/-- The `2D`-element circular root list `(β₁, …, β_D, -β₁, …, -β_D)` attached to a positive root
list `L = [β₁, …, β_D]`. -/
def circularRootList (L : List ι) : List ι :=
  let := P.indexNeg
  L ++ L.map (- ·)

theorem circularRootList_def (L : List ι) :
    let := P.indexNeg;
    P.circularRootList L = L ++ L.map (- ·) := by
  rw [circularRootList]

@[simp]
theorem length_circularRootList (L : List ι) :
    (P.circularRootList L).length = 2 * L.length := by
  let := P.indexNeg
  rw [P.circularRootList_def L]
  simp [two_mul]

lemma getElem_circularRootList_lt {L : List ι} {k : ℕ} (hk : k < L.length)
    (hk2 : k < (P.circularRootList L).length) :
    (P.circularRootList L)[k]'hk2 = L[k] := by
  let := P.indexNeg
  simp [P.circularRootList_def L, List.getElem_append_left, hk]

lemma getElem_circularRootList_ge {L : List ι} {k : ℕ} (hk1 : L.length ≤ k)
    (_hk2 : k < 2 * L.length) (hk3 : k < (P.circularRootList L).length) :
    let := P.indexNeg;
    (P.circularRootList L)[k]'hk3 = -(L[k - L.length]'(by omega)) := by
  let := P.indexNeg
  simp [P.circularRootList_def L, List.getElem_append_right hk1]

/-- Clockwise circular step distance `(q + 2D - p) mod 2D` between `p, q : Fin (2 * D)`. -/
def Base.circularSteps (D : ℕ) (p q : Fin (2 * D)) : ℕ :=
  (q.1 + 2 * D - p.1) % (2 * D)

theorem Base.circularSteps_def (D : ℕ) (p q : Fin (2 * D)) :
    Base.circularSteps D p q = (q.1 + 2 * D - p.1) % (2 * D) := by
  rw [Base.circularSteps]

/-- A pair `(p, q)` forms a strict clockwise minimal arc on `Fin (2 * D)` if
`0 < Base.circularSteps D p q` and `Base.circularSteps D p q < D`. -/
def Base.IsMinimalCircularArc (D : ℕ) (p q : Fin (2 * D)) : Prop :=
  0 < Base.circularSteps D p q ∧ Base.circularSteps D p q < D

theorem Base.isMinimalCircularArc_def (D : ℕ) (p q : Fin (2 * D)) :
    Base.IsMinimalCircularArc D p q ↔
      0 < Base.circularSteps D p q ∧ Base.circularSteps D p q < D := by
  rw [Base.IsMinimalCircularArc]

/-- The half-circle system of `D = L.length` roots starting clockwise at position
`p₀ : Fin (2 * L.length)`. -/
def circularHalfSystem (L : List ι) (p₀ : Fin (2 * L.length)) : Set ι :=
  { i : ι | ∃ q : Fin (2 * L.length),
    Base.circularSteps L.length p₀ q < L.length ∧
    (P.circularRootList L)[q.1]'(by rw [P.length_circularRootList]; exact q.2) = i }

theorem mem_circularHalfSystem_iff (L : List ι) (p₀ : Fin (2 * L.length)) (i : ι) :
    i ∈ P.circularHalfSystem L p₀ ↔
      ∃ q : Fin (2 * L.length),
        Base.circularSteps L.length p₀ q < L.length ∧
        (P.circularRootList L)[q.1]'(by rw [P.length_circularRootList]; exact q.2) = i := by
  rw [circularHalfSystem]; rfl

end PairingLevelDefs

namespace Base

/-! ### 1. Convex (normal) orderings of positive roots -/

section NormalOrdering

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- A duplicate-free list `L : List ι` is a *convex (normal) root list* for base `b` if `L`
enumerates `TauCeti.posRoots P b` and whenever `a < d` and
`P.root L[c] = P.root L[a] + P.root L[d]`, `c` lies strictly between `a` and `d`. -/
def IsNormalRootList (L : List ι) : Prop :=
  L.Nodup ∧
    { i : ι | i ∈ L } = TauCeti.posRoots P b ∧
    ∀ ⦃a c d : ℕ⦄ (ha : a < L.length) (hc : c < L.length) (hd : d < L.length),
      a < d → P.root L[c] = P.root L[a] + P.root L[d] → a < c ∧ c < d

/-- Unfolding characterization of `IsNormalRootList`. -/
theorem isNormalRootList_def (L : List ι) :
    b.IsNormalRootList L ↔
      L.Nodup ∧
        { i : ι | i ∈ L } = TauCeti.posRoots P b ∧
        ∀ ⦃a c d : ℕ⦄ (ha : a < L.length) (hc : c < L.length) (hd : d < L.length),
          a < d → P.root L[c] = P.root L[a] + P.root L[d] → a < c ∧ c < d := by
  rw [IsNormalRootList]

/-- Bundled carrier of normal (convex) orderings of the positive roots of `b`. -/
structure NormalRootOrdering where
  /-- Underlying duplicate-free ordered list of positive root indices. -/
  toList : List ι
  /-- Proof that `toList` is a normal ordering of `TauCeti.posRoots P b`. -/
  isNormal : b.IsNormalRootList toList

/-- Every element of a normal root list belongs to `TauCeti.posRoots P b`. -/
theorem mem_posRoots_of_mem_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L)
    {i : ι} (hi : i ∈ L) : i ∈ TauCeti.posRoots P b := by
  rw [isNormalRootList_def] at hL
  rw [← hL.2.1]
  exact hi

/-- Every positive root appears in any normal root list. -/
theorem mem_of_isNormalRootList_of_mem_posRoots {L : List ι} (hL : b.IsNormalRootList L)
    {i : ι} (hi : i ∈ TauCeti.posRoots P b) : i ∈ L := by
  rw [isNormalRootList_def] at hL
  rwa [← hL.2.1] at hi

/-- The length of any normal root list equals `(TauCeti.posRoots P b).ncard`. -/
theorem length_of_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L) :
    L.length = (TauCeti.posRoots P b).ncard := by
  classical
  rw [isNormalRootList_def] at hL
  rw [← hL.2.1, show ({ i : ι | i ∈ L } : Set ι) = ↑L.toFinset by ext x; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.1]

/-- Symmetric betweenness rule for `IsNormalRootList`: for distinct indices `a ≠ d` with
`P.root L[c] = P.root L[a] + P.root L[d]`, either `a < c < d` or `d < c < a`. -/
theorem between_of_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L)
    {a c d : ℕ} (ha : a < L.length) (hc : c < L.length) (hd : d < L.length)
    (had : a ≠ d) (hsum : P.root L[c] = P.root L[a] + P.root L[d]) :
    (a < c ∧ c < d) ∨ (d < c ∧ c < a) := by
  rw [isNormalRootList_def] at hL
  rcases lt_or_gt_of_ne had with hlt | hgt
  · exact Or.inl (hL.2.2 ha hc hd hlt hsum)
  · refine Or.inr (hL.2.2 hd hc ha hgt ?_)
    rw [add_comm]
    exact hsum

/-- Reversing a normal root list produces the opposite normal root list. -/
theorem reverse_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L) :
    b.IsNormalRootList L.reverse := by
  rw [isNormalRootList_def] at hL ⊢
  refine ⟨List.nodup_reverse.mpr hL.1, ?_, ?_⟩
  · ext i; simp [← hL.2.1]
  · intro a c d ha hc hd had hsum
    rw [List.length_reverse] at ha hc hd
    have ha' : L.length - 1 - a < L.length := by omega
    have hc' : L.length - 1 - c < L.length := by omega
    have hd' : L.length - 1 - d < L.length := by omega
    have hlt' : L.length - 1 - d < L.length - 1 - a := by omega
    simp only [List.getElem_reverse] at hsum
    have hsum' : P.root L[L.length - 1 - c] =
        P.root L[L.length - 1 - d] + P.root L[L.length - 1 - a] := by
      rw [add_comm]; exact hsum
    have hbet := hL.2.2 hd' hc' ha' hlt' hsum'
    omega

/-- In a normal ordering, every initial prefix `{L[k] | k < m}` is additively closed. -/
theorem prefix_add_closed_of_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L)
    {a c d m : ℕ} (ha : a < m) (hd : d < m) (hc : c < L.length) (hm : m ≤ L.length)
    (had : a ≠ d) (hsum : P.root L[c] = P.root L[a] + P.root L[d]) :
    c < m := by
  have hbet := b.between_of_isNormalRootList hL (lt_of_lt_of_le ha hm) hc
    (lt_of_lt_of_le hd hm) had hsum
  rcases hbet with ⟨_, hcd⟩ | ⟨_, hca⟩ <;> omega

/-- In a normal ordering, every final suffix `{L[k] | m ≤ k}` is additively closed. -/
theorem suffix_add_closed_of_isNormalRootList {L : List ι} (hL : b.IsNormalRootList L)
    {a c d m : ℕ} (ha : m ≤ a) (hd : m ≤ d) (haL : a < L.length) (hcL : c < L.length)
    (hdL : d < L.length) (had : a ≠ d) (hsum : P.root L[c] = P.root L[a] + P.root L[d]) :
    m ≤ c := by
  have hbet := b.between_of_isNormalRootList hL haL hcL hdL had hsum
  rcases hbet with ⟨hac, _⟩ | ⟨hdc, _⟩ <;> omega

private lemma root_ne_add_self [IsDomain R] [P.IsReduced] (x y : ι) :
    P.root x ≠ P.root y + P.root y := fun hsum ↦ by
  have : NeZero (2 : R) := ⟨by norm_num⟩
  have hli := P.linearIndependent_of_add_mem_range_root' (i := y) (j := y) ⟨x, hsum⟩
  have hrel : (1 : R) • P.root y + (-1 : R) • P.root y = 0 := by simp
  exact one_ne_zero (hli.eq_zero_of_pair hrel).1

/-- The first root of any nonempty normal root list is a simple root in `b.support`. -/
theorem head_mem_support_of_isNormalRootList [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {L : List ι} (hL : b.IsNormalRootList L) (hne : L ≠ []) :
    L.head hne ∈ b.support := by
  have hlen : 0 < L.length := List.length_pos_iff.mpr hne
  have h0eq : L.head hne = L[0] := List.head_eq_getElem hne
  rw [h0eq, TauCeti.mem_support_iff_isPos_and_forall_ne_add]
  have hpos0 : b.IsPos L[0] :=
    (TauCeti.mem_posRoots P b L[0]).mp
      (b.mem_posRoots_of_mem_isNormalRootList hL (List.getElem_mem hlen))
  refine ⟨hpos0, fun j k hj hk hsum ↦ ?_⟩
  have hjL : j ∈ L :=
    b.mem_of_isNormalRootList_of_mem_posRoots hL ((TauCeti.mem_posRoots P b j).mpr hj)
  have hkL : k ∈ L :=
    b.mem_of_isNormalRootList_of_mem_posRoots hL ((TauCeti.mem_posRoots P b k).mpr hk)
  obtain ⟨aj, haj, rfl⟩ := List.getElem_of_mem hjL
  obtain ⟨ak, hak, rfl⟩ := List.getElem_of_mem hkL
  by_cases hjk : aj = ak
  · subst hjk
    exact root_ne_add_self (P := P) L[0] L[aj] hsum
  · have hbet := b.between_of_isNormalRootList hL haj hlen hak hjk hsum
    rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- The last root of any nonempty normal root list is a simple root in `b.support`. -/
theorem getLast_mem_support_of_isNormalRootList [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {L : List ι} (hL : b.IsNormalRootList L) (hne : L ≠ []) :
    L.getLast hne ∈ b.support := by
  have hrev : L.reverse ≠ [] := by simpa using hne
  have hmem := b.head_mem_support_of_isNormalRootList (b.reverse_isNormalRootList hL) hrev
  rwa [List.head_reverse] at hmem

/-- Rotating a normal root list `(i :: T)` via `P.rotateNormalRootList` preserves
`IsNormalRootList`. -/
theorem isNormalRootList_rotateNormalRootList [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {i : ι} {T : List ι} (hL : b.IsNormalRootList (i :: T)) :
    b.IsNormalRootList (P.rotateNormalRootList i T) := by
  have hi : i ∈ b.support := by
    simpa using b.head_mem_support_of_isNormalRootList hL (List.cons_ne_nil i T)
  have hL_unfold := (b.isNormalRootList_def (i :: T)).mp hL
  have hnodup_cons := hL_unfold.1
  rw [List.nodup_cons] at hnodup_cons
  rcases hnodup_cons with ⟨hi_not_T, hT_nodup⟩
  have hT_set : { x : ι | x ∈ T } = TauCeti.posRoots P b \ {i} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ⟨b.mem_posRoots_of_mem_isNormalRootList hL (List.mem_cons_of_mem i hx),
      fun hxi ↦ hi_not_T (hxi ▸ hx)⟩, fun ⟨hxpos, hxne⟩ ↦ ?_⟩
    have hxmem := b.mem_of_isNormalRootList_of_mem_posRoots hL hxpos
    rcases List.mem_cons.mp hxmem with rfl | hxT
    · exact (hxne rfl).elim
    · exact hxT
  have hmap_set : { x : ι | x ∈ T.map (P.reflectionPerm i) } = TauCeti.posRoots P b \ {i} := by
    calc { x : ι | x ∈ T.map (P.reflectionPerm i) }
        = P.reflectionPerm i '' { x : ι | x ∈ T } := by
          ext x
          simp only [Set.mem_ofPred, List.mem_map, Set.mem_image]
      _ = P.reflectionPerm i '' (TauCeti.posRoots P b \ {i}) := by rw [hT_set]
      _ = TauCeti.posRoots P b \ {i} :=
        (TauCeti.bijOn_reflectionPerm_posRoots_diff_singleton P b hi).image_eq
  have hi_not_map : i ∉ T.map (P.reflectionPerm i) := by
    intro him
    have hmem : i ∈ TauCeti.posRoots P b \ {i} := hmap_set ▸ him
    exact hmem.2 rfl
  have hrot_nodup : (P.rotateNormalRootList i T).Nodup := by
    rw [P.rotateNormalRootList_def, List.nodup_append]
    refine ⟨hT_nodup.map (P.reflectionPerm i).injective, List.nodup_singleton i, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact fun hxi ↦ hi_not_map (hxi ▸ hx)
  have hrot_set : { x : ι | x ∈ P.rotateNormalRootList i T } = TauCeti.posRoots P b := by
    ext x
    have hmem_iff : x ∈ P.rotateNormalRootList i T ↔
        x ∈ { y : ι | y ∈ T.map (P.reflectionPerm i) } ∨ x = i := by
      simp [P.rotateNormalRootList_def]
    change x ∈ P.rotateNormalRootList i T ↔ x ∈ TauCeti.posRoots P b
    rw [hmem_iff, hmap_set]
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ by by_cases hxi : x = i; exacts [Or.inr hxi, Or.inl ⟨hx, hxi⟩]⟩
    rintro (⟨hx, _⟩ | rfl)
    · exact hx
    · exact TauCeti.support_subset_posRoots P b hi
  rw [b.isNormalRootList_def]
  refine ⟨hrot_nodup, hrot_set, ?_⟩
  intro a c d ha hc hd had hsum
  have hlen_rot : (P.rotateNormalRootList i T).length = T.length + 1 := by
    rw [P.length_rotateNormalRootList]; simp
  have ha' : a < T.length + 1 := hlen_rot ▸ ha
  have hc' : c < T.length + 1 := hlen_rot ▸ hc
  have hd' : d < T.length + 1 := hlen_rot ▸ hd
  have hpos_rot : ∀ k (hk : k < (P.rotateNormalRootList i T).length),
      b.IsPos (P.rotateNormalRootList i T)[k] := fun k hk ↦
    (TauCeti.mem_posRoots P b _).mp (hrot_set ▸ List.getElem_mem hk)
  have hget_last : (P.rotateNormalRootList i T)[T.length]'(by rw [hlen_rot]; omega) = i := by
    simp [P.rotateNormalRootList_def]
  have hc_lt : c < T.length := by
    by_contra hge
    have hc_eq : c = T.length := by omega
    have hci : (P.rotateNormalRootList i T)[c]'hc = i := by
      subst hc_eq; exact hget_last
    have hsum_i : P.root i =
        P.root ((P.rotateNormalRootList i T)[a]'ha) +
        P.root ((P.rotateNormalRootList i T)[d]'hd) :=
      (congrArg P.root hci).symm.trans hsum
    exact TauCeti.root_ne_add_of_mem_support hi (hpos_rot a ha) (hpos_rot d hd) hsum_i
  have ha_lt : a < T.length := by omega
  have hget_lt : ∀ k (hk : k < T.length) (hk2 : k < (P.rotateNormalRootList i T).length),
      (P.rotateNormalRootList i T)[k]'hk2 = P.reflectionPerm i T[k] := fun k hk _ ↦ by
    simp [P.rotateNormalRootList_def, List.getElem_append_left, hk]
  by_cases hd_lt : d < T.length
  · rw [hget_lt c hc_lt hc, hget_lt a ha_lt ha, hget_lt d hd_lt hd] at hsum
    have hrefl := congrArg (P.reflection i) hsum
    rw [map_add, ← P.root_reflectionPerm, ← P.root_reflectionPerm, ← P.root_reflectionPerm,
      P.reflectionPerm_self, P.reflectionPerm_self, P.reflectionPerm_self] at hrefl
    have hsum_T : P.root ((i :: T)[c + 1]'(by simp; omega)) =
        P.root ((i :: T)[a + 1]'(by simp; omega)) +
        P.root ((i :: T)[d + 1]'(by simp; omega)) := by
      simpa using hrefl
    have hbet := hL_unfold.2.2 (by simp; omega) (by simp; omega) (by simp; omega)
      (show a + 1 < d + 1 by omega) hsum_T
    omega
  · have hd_eq : d = T.length := by omega
    have hdi : (P.rotateNormalRootList i T)[d]'hd = i := by
      subst hd_eq; exact hget_last
    rw [hget_lt c hc_lt hc, hget_lt a ha_lt ha, hdi] at hsum
    have hrefl := congrArg (P.reflection i) hsum
    rw [map_add, ← P.root_reflectionPerm, ← P.root_reflectionPerm, P.reflectionPerm_self,
      P.reflectionPerm_self, P.reflection_apply_self] at hrefl
    have hsum' : P.root ((i :: T)[a + 1]'(by simp; omega)) =
        P.root ((i :: T)[0]'(by simp)) + P.root ((i :: T)[c + 1]'(by simp; omega)) := by
      change P.root T[a] = P.root i + P.root T[c]
      rw [hrefl]; abel
    have hbet := hL_unfold.2.2 (by simp) (by simp; omega) (by simp; omega)
      (show 0 < c + 1 by omega) hsum'
    omega

end NormalOrdering

/-! ### 2. Papi--Zhelobenko correspondence with reduced decompositions of `w₀` -/

section PapiZhelobenko

variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- The `k`-th prefix root `β_k = s_{i_0} ⋯ s_{i_{k-1}}(α_{i_k})` associated to a word
`ω : List b.support`. -/
def wordPrefixRoot (ω : List b.support) (k : Fin ω.length) : ι :=
  P.weylGroupToPerm (TauCeti.wordProd P b (ω.take k.1)) (ω[k] : ι)

lemma wordPrefixRoot_def (ω : List b.support) (k : Fin ω.length) :
    b.wordPrefixRoot ω k =
      P.weylGroupToPerm (TauCeti.wordProd P b (ω.take k.1)) (ω[k] : ι) := by
  rw [wordPrefixRoot]

@[simp]
lemma wordPrefixRoot_cons_zero (a : b.support) (ω : List b.support) :
    b.wordPrefixRoot (a :: ω) 0 = (a : ι) := by
  rw [wordPrefixRoot_def]
  change P.weylGroupToPerm (TauCeti.wordProd P b []) (a : ι) = (a : ι)
  rw [TauCeti.wordProd_nil, map_one, Equiv.Perm.one_apply]

lemma wordPrefixRoot_cons_succ (a : b.support) (ω : List b.support) (k : Fin ω.length) :
    b.wordPrefixRoot (a :: ω) k.succ =
      P.reflectionPerm (a : ι) (b.wordPrefixRoot ω k) := by
  rw [wordPrefixRoot_def, wordPrefixRoot_def]
  change P.weylGroupToPerm (TauCeti.wordProd P b (a :: ω.take k.1)) (ω[k] : ι) = _
  rw [TauCeti.wordProd_cons, map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx_apply]

lemma wordPrefixRoot_take {ω : List b.support} {m : ℕ} (hm : m ≤ ω.length)
    (k : Fin (ω.take m).length) :
    b.wordPrefixRoot (ω.take m) k =
      b.wordPrefixRoot ω
        ⟨k.1, lt_of_lt_of_le (lt_of_lt_of_le k.2 (List.length_take_le m ω)) hm⟩ := by
  have hk_lt : k.1 < m := lt_of_lt_of_le k.2 (List.length_take_le m ω)
  rw [wordPrefixRoot_def, wordPrefixRoot_def]
  simp [List.take_take, Nat.min_eq_left (le_of_lt hk_lt)]

private lemma wordProd_reverse_eq_inv (ω : List b.support) :
    TauCeti.wordProd P b ω.reverse = (TauCeti.wordProd P b ω)⁻¹ := by
  induction ω with
  | nil => rw [List.reverse_nil, TauCeti.wordProd_nil, inv_one]
  | cons a ω ih =>
    rw [List.reverse_cons, TauCeti.wordProd_append, ih, TauCeti.wordProd_cons,
      TauCeti.wordProd_nil, mul_one, TauCeti.wordProd_cons, mul_inv_rev,
      weylGroup.ofIdx_inv_eq]

/-- Zhelobenko's reflection factorization: for any word `ω = [i_0, …, i_{m-1}]` in `b.support`,
`s_{i_0} ⋯ s_{i_{m-1}} = s_{β_{m-1}} ⋯ s_{β_0}` where `β_k = b.wordPrefixRoot ω k`. -/
theorem wordProd_eq_prod_reverse_ofIdx (ω : List b.support) :
    TauCeti.wordProd P b ω =
      ((List.ofFn (fun k : Fin ω.length ↦
        weylGroup.ofIdx P (b.wordPrefixRoot ω k))).reverse).prod := by
  induction ω with
  | nil => simp [TauCeti.wordProd_nil]
  | cons a ω ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      wordPrefixRoot_cons_zero]
    have hconj : ∀ k : Fin ω.length,
        weylGroup.ofIdx P (b.wordPrefixRoot (a :: ω) k.succ) =
          weylGroup.ofIdx P (a : ι) *
            weylGroup.ofIdx P (b.wordPrefixRoot ω k) *
            (weylGroup.ofIdx P (a : ι))⁻¹ := fun k ↦ by
      rw [wordPrefixRoot_cons_succ, ← weylGroupToPerm_ofIdx_apply,
        weylGroup.ofIdx_weylGroupToPerm_eq_conj]
    have hprod_conj : ∀ L : List P.weylGroup,
        (L.map (fun x ↦ weylGroup.ofIdx P (a : ι) * x * (weylGroup.ofIdx P (a : ι))⁻¹)).prod =
          weylGroup.ofIdx P (a : ι) * L.prod * (weylGroup.ofIdx P (a : ι))⁻¹ := fun L ↦ by
      induction L with
      | nil => simp
      | cons x xs ihL =>
        rw [List.map_cons, List.prod_cons, ihL, List.prod_cons]
        group
    have hfn : List.ofFn (fun k : Fin ω.length ↦
        weylGroup.ofIdx P (b.wordPrefixRoot (a :: ω) k.succ)) =
        (List.ofFn (fun k : Fin ω.length ↦ weylGroup.ofIdx P (b.wordPrefixRoot ω k))).map
          (fun x ↦ weylGroup.ofIdx P (a : ι) * x * (weylGroup.ofIdx P (a : ι))⁻¹) := by
      ext n x
      simp [hconj]
    rw [hfn, ← List.map_reverse, hprod_conj, ← ih, weylGroup.ofIdx_inv_eq]
    have hsq : (weylGroup.ofIdx P (a : ι)) * (weylGroup.ofIdx P (a : ι)) = 1 :=
      weylGroup.ofIdx_mul_self P (a : ι)
    calc TauCeti.wordProd P b (a :: ω)
        = weylGroup.ofIdx P (a : ι) * TauCeti.wordProd P b ω * 1 := by
          rw [TauCeti.wordProd_cons, mul_one]
      _ = weylGroup.ofIdx P (a : ι) * TauCeti.wordProd P b ω *
            (weylGroup.ofIdx P (a : ι) * weylGroup.ofIdx P (a : ι)) := by rw [hsq]
      _ = weylGroup.ofIdx P (a : ι) * TauCeti.wordProd P b ω *
            weylGroup.ofIdx P (a : ι) * weylGroup.ofIdx P (a : ι) := by group

section CrystallographicReduced

variable [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

private lemma isReduced_reverse {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω) :
    (TauCeti.weylCoxeterSystem P b).IsReduced ω.reverse := by
  rw [TauCeti.isReduced_weylCoxeterSystem_iff] at hω ⊢
  rw [b.wordProd_reverse_eq_inv, TauCeti.ncard_inversions_inv, List.length_reverse]
  exact hω

private lemma wordPrefixRoot_eq_reducedWordRoot_reverse (ω : List b.support) (k : Fin ω.length) :
    b.wordPrefixRoot ω k =
      b.reducedWordRoot ω.reverse ⟨ω.length - 1 - k.1, by simp; omega⟩ := by
  have hk_lt : k.1 < ω.length := k.2
  rw [wordPrefixRoot_def, b.reducedWordRoot_def, TauCeti.weylCoxeterSystem_wordProd]
  have hdrop : ω.reverse.drop (ω.length - 1 - k.1 + 1) = (ω.take k.1).reverse := by
    have hk : ω.length - 1 - k.1 + 1 = ω.length - k.1 := by omega
    have hk2 : ω.length - (ω.length - k.1) = k.1 := by omega
    rw [hk, List.drop_reverse, hk2]
  rw [hdrop, b.wordProd_reverse_eq_inv, inv_inv]
  congr 1
  simp only [Fin.getElem_fin, List.getElem_reverse]
  congr 2
  omega

/-- For any reduced word `ω`, `b.wordPrefixRoot ω` is injective and its range equals
`TauCeti.inversions P b (TauCeti.wordProd P b ω)⁻¹`. -/
theorem wordPrefixRoot_injective_and_range {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω) :
    Injective (b.wordPrefixRoot ω) ∧
      range (b.wordPrefixRoot ω) = TauCeti.inversions P b (TauCeti.wordProd P b ω)⁻¹ := by
  have hrev := b.isReduced_reverse hω
  let e : Fin ω.length ≃ Fin ω.reverse.length :=
    Fin.revPerm.trans (finCongr List.length_reverse.symm)
  have heq : b.wordPrefixRoot ω = b.reducedWordRoot ω.reverse ∘ e := by
    ext k
    rw [Function.comp_apply, b.wordPrefixRoot_eq_reducedWordRoot_reverse]
    congr 1
    ext
    simp [e, Fin.revPerm, Fin.val_rev]
    omega
  rw [heq]
  refine ⟨(b.reducedWordRoot_injective hrev).comp e.injective, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
    b.range_reducedWordRoot_eq_inversions hrev, TauCeti.weylCoxeterSystem_wordProd,
    b.wordProd_reverse_eq_inv]

/-- **Papi's forward theorem**: for every reduced decomposition `ω` of `TauCeti.longestElement P b`,
`List.ofFn (b.wordPrefixRoot ω)` is a normal ordering of `TauCeti.posRoots P b`. -/
theorem isNormalRootList_ofFn_wordPrefixRoot [P.IsRootSystem] {ω : List b.support}
    (hred : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hprod : TauCeti.wordProd P b ω = TauCeti.longestElement P b) :
    b.IsNormalRootList (List.ofFn (b.wordPrefixRoot ω)) := by
  obtain ⟨hinj, hrange⟩ := b.wordPrefixRoot_injective_and_range hred
  rw [hprod, TauCeti.longestElement_inv, TauCeti.inversions_longestElement] at hrange
  rw [b.isNormalRootList_def]
  refine ⟨List.nodup_ofFn.mpr hinj, ?_, ?_⟩
  · rw [← hrange]
    ext x; simp
  · intro a c d ha' hc' hd' had hsum
    have ha : a < ω.length := by simpa using ha'
    have hc : c < ω.length := by simpa using hc'
    have hd : d < ω.length := by simpa using hd'
    simp only [List.getElem_ofFn] at hsum
    have hprefix_mem : ∀ (m : ℕ) (hm : m ≤ ω.length) (k : Fin ω.length),
        k.1 < m ↔
          b.wordPrefixRoot ω k ∈ TauCeti.inversions P b (TauCeti.wordProd P b (ω.take m))⁻¹ := by
      intro m hm k
      have hred_m : (TauCeti.weylCoxeterSystem P b).IsReduced (ω.take m) := hred.take m
      obtain ⟨_, hrange_m⟩ := b.wordPrefixRoot_injective_and_range hred_m
      rw [← hrange_m]
      constructor
      · intro hkm
        refine ⟨⟨k.1, by rw [List.length_take_of_le hm]; exact hkm⟩, ?_⟩
        exact b.wordPrefixRoot_take hm _
      · rintro ⟨j, hj⟩
        rw [b.wordPrefixRoot_take hm j] at hj
        have hkj : j.1 = k.1 := congrArg Fin.val (hinj hj)
        have hjlt : j.1 < m := lt_of_lt_of_le j.2 (List.length_take_le m ω)
        omega
    have ha_in_d : b.wordPrefixRoot ω ⟨a, ha⟩ ∈
        TauCeti.inversions P b (TauCeti.wordProd P b (ω.take (d + 1)))⁻¹ :=
      (hprefix_mem (d + 1) (by omega) ⟨a, ha⟩).mp (show a < d + 1 by omega)
    have hd_in_d : b.wordPrefixRoot ω ⟨d, hd⟩ ∈
        TauCeti.inversions P b (TauCeti.wordProd P b (ω.take (d + 1)))⁻¹ :=
      (hprefix_mem (d + 1) (by omega) ⟨d, hd⟩).mp (show d < d + 1 by omega)
    have hc_in_d : b.wordPrefixRoot ω ⟨c, hc⟩ ∈
        TauCeti.inversions P b (TauCeti.wordProd P b (ω.take (d + 1)))⁻¹ :=
      TauCeti.add_mem_inversions P b _ ha_in_d hd_in_d hsum
    have hc_le_d : c < d + 1 := (hprefix_mem (d + 1) (by omega) ⟨c, hc⟩).mpr hc_in_d
    have hc_ne_d : c ≠ d := fun hcd ↦ by
      subst hcd
      exact (P.root_ne_and_root_ne_neg_of_root_eq_add (by rw [add_comm]; exact hsum)).1 rfl
    have hc_lt_d : c < d := by omega
    have hpos_a : b.IsPos (b.wordPrefixRoot ω ⟨a, ha⟩) :=
      (TauCeti.mem_posRoots P b _).mp (hrange ▸ ⟨⟨a, ha⟩, rfl⟩)
    have hpos_d : b.IsPos (b.wordPrefixRoot ω ⟨d, hd⟩) :=
      (TauCeti.mem_posRoots P b _).mp (hrange ▸ ⟨⟨d, hd⟩, rfl⟩)
    have hc_in_c : b.wordPrefixRoot ω ⟨c, hc⟩ ∈
        TauCeti.inversions P b (TauCeti.wordProd P b (ω.take (c + 1)))⁻¹ :=
      (hprefix_mem (c + 1) (by omega) ⟨c, hc⟩).mp (show c < c + 1 by omega)
    have ha_or_d := TauCeti.mem_inversions_or_mem_inversions_of_add_mem P b _
      hpos_a hpos_d hsum hc_in_c
    have ha_le_c : a < c + 1 := by
      rcases ha_or_d with ha_c | hd_c
      · exact (hprefix_mem (c + 1) (by omega) ⟨a, ha⟩).mpr ha_c
      · have hd_lt_c : d < c + 1 := (hprefix_mem (c + 1) (by omega) ⟨d, hd⟩).mpr hd_c
        omega
    have ha_ne_c : a ≠ c := fun hac ↦ by
      subst hac
      exact (P.root_ne_and_root_ne_neg_of_root_eq_add hsum).1 rfl
    exact ⟨by omega, hc_lt_d⟩

/-- **Papi's converse theorem**: every normal root list `L` arises as
`List.ofFn (b.wordPrefixRoot ω)` for a reduced decomposition `ω` of `TauCeti.longestElement P b`. -/
theorem exists_reduced_longestElement_of_isNormalRootList [P.IsRootSystem]
    {L : List ι} (hL : b.IsNormalRootList L) :
    ∃ ω : List b.support,
      (TauCeti.weylCoxeterSystem P b).IsReduced ω ∧
      TauCeti.wordProd P b ω = TauCeti.longestElement P b ∧
      List.ofFn (b.wordPrefixRoot ω) = L := by
  have hstep : ∀ (n : ℕ), n ≤ L.length →
      ∃ (ω : List b.support) (L' : List ι),
        ω.length = n ∧
        b.IsNormalRootList L' ∧
        L'.length = L.length ∧
        (TauCeti.inversions P b (TauCeti.wordProd P b ω)).ncard = n ∧
        (∀ (k : ℕ) (hk : k < n) (hkω : k < ω.length) (hkL : k < L.length),
          b.wordPrefixRoot ω ⟨k, hkω⟩ = L[k]'hkL) ∧
        (∀ (j : ℕ) (hj : n + j < L.length) (hjL' : j < L'.length),
          L'[j]'hjL' =
            P.weylGroupToPerm (TauCeti.wordProd P b ω)⁻¹ (L[n + j]'hj)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], L, rfl, hL, rfl, ?_, fun _ hk _ _ ↦ (Nat.not_lt_zero _ hk).elim,
        fun j hj hjL' ↦ ?_⟩
      · rw [TauCeti.wordProd_nil, TauCeti.ncard_inversions_one]
      · rw [TauCeti.wordProd_nil, inv_one, map_one, Equiv.Perm.one_apply]
        congr 1; omega
    | succ n ih =>
      intro hn
      obtain ⟨ω, L', hω_len, hL'_norm, hL'_len, hinv_n, hpref, hrem⟩ := ih (by omega)
      have hL'_ne : L' ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨i, T, hL'_eq⟩ := List.exists_cons_of_ne_nil hL'_ne
      have hi_supp : i ∈ b.support := by
        have := b.head_mem_support_of_isNormalRootList hL'_norm hL'_ne
        simpa [hL'_eq] using this
      let a : b.support := ⟨i, hi_supp⟩
      let ω' : List b.support := ω ++ [a]
      let L'' : List ι := P.rotateNormalRootList i T
      have hL''_norm : b.IsNormalRootList L'' :=
        b.isNormalRootList_rotateNormalRootList (hL'_eq ▸ hL'_norm)
      have hL''_len : L''.length = L.length := by
        rw [P.length_rotateNormalRootList, ← hL'_eq, hL'_len]
      have hi_eq : i = P.weylGroupToPerm (TauCeti.wordProd P b ω)⁻¹ (L[n]'(by omega)) := by
        have h0 := hrem 0 (by omega) (by omega)
        simpa [hL'_eq] using h0
      have hu_a : P.weylGroupToPerm (TauCeti.wordProd P b ω) i = L[n]'(by omega) := by
        calc P.weylGroupToPerm (TauCeti.wordProd P b ω) i
            = P.weylGroupToPerm (TauCeti.wordProd P b ω)
                (P.weylGroupToPerm (TauCeti.wordProd P b ω)⁻¹ (L[n]'(by omega))) :=
              congrArg _ hi_eq
          _ = L[n]'(by omega) := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              Equiv.Perm.one_apply]
      have ha_not_inv : i ∉ TauCeti.inversions P b (TauCeti.wordProd P b ω) := by
        intro hinv
        have hpos_Ln : b.IsPos (L[n]'(by omega)) :=
          (TauCeti.mem_posRoots P b _).mp
            (b.mem_posRoots_of_mem_isNormalRootList hL (List.getElem_mem (by omega)))
        exact ((TauCeti.mem_inversions P b _ i).mp hinv).2 (hu_a ▸ hpos_Ln)
      have hword_ω' : TauCeti.wordProd P b ω' =
          TauCeti.wordProd P b ω * weylGroup.ofIdx P i := by
        rw [TauCeti.wordProd_append, TauCeti.wordProd_cons, TauCeti.wordProd_nil, mul_one]
      have hinv_succ : (TauCeti.inversions P b (TauCeti.wordProd P b ω')).ncard = n + 1 := by
        rw [hword_ω', TauCeti.ncard_inversions_mul_ofIdx_of_notMem P _ b hi_supp ha_not_inv, hinv_n]
      have hω'_len : ω'.length = n + 1 := by simp [ω', hω_len]
      refine ⟨ω', L'', hω'_len, hL''_norm, hL''_len, hinv_succ, ?_, ?_⟩
      · intro k hk hkω' hkL
        by_cases hkn : k < n
        · have hkω : k < ω.length := by omega
          have hk_take : ω'.take k = ω.take k :=
            List.take_append_of_le_length (le_of_lt hkω)
          have hk_get : (ω'[k]'hkω' : ι) = (ω[k]'hkω : ι) := by
            rw [List.getElem_append_left hkω]
          rw [wordPrefixRoot_def]
          change P.weylGroupToPerm (TauCeti.wordProd P b (ω'.take k)) (ω'[k]'hkω' : ι) = L[k]'hkL
          rw [hk_take, hk_get]
          have hpref_k := hpref k hkn hkω hkL
          rw [wordPrefixRoot_def] at hpref_k
          exact hpref_k
        · have hk_eq : k = n := by omega
          subst hk_eq
          rw [wordPrefixRoot_def]
          change P.weylGroupToPerm (TauCeti.wordProd P b (ω'.take k)) (ω'[k]'hkω' : ι) = L[k]'hkL
          have htake_k : ω'.take k = ω := by simp [ω', hω_len]
          have hget_k : (ω'[k]'hkω' : ι) = i := by simp [ω', hω_len, a]
          rw [htake_k, hget_k, hu_a]
      · intro j hj hjL''
        have hT_len : T.length = L.length - 1 := by
          have := congrArg List.length hL'_eq; simp at this; omega
        have hj_lt_T : j < T.length := by omega
        have hL''_j : L''[j]'hjL'' = P.reflectionPerm i (T[j]'hj_lt_T) := by
          simp [L'', P.rotateNormalRootList_def, List.getElem_append_left, hj_lt_T]
        have hT_j : T[j]'hj_lt_T = L'[j + 1]'(by omega) := by
          simp [hL'_eq]
        have hrem_j := hrem (j + 1) (by omega) (by omega)
        have hidx : n + 1 + j = n + (j + 1) := by omega
        rw [hL''_j, hT_j, hword_ω', mul_inv_rev, weylGroup.ofIdx_inv_eq, map_mul,
          Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx_apply]
        congr 1
        simpa [hidx] using hrem_j
  obtain ⟨ω, _, hω_len, _, _, hinv_D, hpref, _⟩ := hstep L.length le_rfl
  have hD : L.length = (TauCeti.posRoots P b).ncard := b.length_of_isNormalRootList hL
  have hred : (TauCeti.weylCoxeterSystem P b).IsReduced ω := by
    rw [TauCeti.isReduced_weylCoxeterSystem_iff, hinv_D, hω_len]
  have hprod : TauCeti.wordProd P b ω = TauCeti.longestElement P b :=
    TauCeti.eq_longestElement_iff_ncard_inversions.mpr (hinv_D.trans hD)
  refine ⟨ω, hred, hprod, List.ext_getElem (by rw [List.length_ofFn, hω_len]) fun k hk₁ hk₂ ↦ ?_⟩
  rw [List.getElem_ofFn]
  exact hpref k hk₂ (by simpa using hk₁) hk₂

/-- **Matsumoto braid-connectedness of normal root orderings**: any two normal orderings of
`TauCeti.posRoots P b` arise from braid-equivalent reduced decompositions of
`TauCeti.longestElement P b`. -/
theorem braidEquivalent_of_normalRootOrdering [P.IsRootSystem]
    (O₁ O₂ : b.NormalRootOrdering) :
    ∃ ω₁ ω₂ : List b.support,
      (TauCeti.weylCoxeterSystem P b).IsReduced ω₁ ∧
      (TauCeti.weylCoxeterSystem P b).IsReduced ω₂ ∧
      List.ofFn (b.wordPrefixRoot ω₁) = O₁.toList ∧
      List.ofFn (b.wordPrefixRoot ω₂) = O₂.toList ∧
      CoxeterSystem.BraidEquivalent (TauCeti.coxeterMatrixOfBase P b) ω₁ ω₂ := by
  obtain ⟨ω₁, hred₁, hprod₁, hL₁⟩ := b.exists_reduced_longestElement_of_isNormalRootList O₁.isNormal
  obtain ⟨ω₂, hred₂, hprod₂, hL₂⟩ := b.exists_reduced_longestElement_of_isNormalRootList O₂.isNormal
  refine ⟨ω₁, ω₂, hred₁, hred₂, hL₁, hL₂,
    TauCeti.braidEquivalent_of_isReduced_wordProd_eq (TauCeti.weylCoxeterSystem P b) hred₁ hred₂ ?_⟩
  rw [TauCeti.weylCoxeterSystem_wordProd, TauCeti.weylCoxeterSystem_wordProd, hprod₁, hprod₂]

end CrystallographicReduced

end PapiZhelobenko

/-! ### 3. Khoroshkin--Tolstoy circular normal orderings and minimal-arc convexity -/

section CircularNormalOrdering

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- If `L` is a normal root list, `P.circularRootList L` is duplicate-free and contains every root
in `ι`. -/
theorem nodup_and_mem_circularRootList {L : List ι} (hL : b.IsNormalRootList L) :
    (P.circularRootList L).Nodup ∧ ∀ i : ι, i ∈ P.circularRootList L := by
  let := P.indexNeg
  have hL_unfold := (b.isNormalRootList_def L).mp hL
  have hmap_set : { i : ι | i ∈ L.map (- ·) } = TauCeti.negRoots P b := by
    calc { i : ι | i ∈ L.map (- ·) }
        = (- ·) '' { i : ι | i ∈ L } := by
          ext x
          simp only [Set.mem_ofPred, List.mem_map, Set.mem_image]
      _ = (- ·) '' TauCeti.posRoots P b := by rw [hL_unfold.2.1]
      _ = (fun i ↦ P.reflectionPerm i i) '' TauCeti.posRoots P b := rfl
      _ = TauCeti.negRoots P b := TauCeti.image_reflectionPerm_self_posRoots P b
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [P.circularRootList_def L, List.nodup_append]
    refine ⟨hL_unfold.1, hL_unfold.1.map (Equiv.neg ι).injective, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have hpos : x ∈ TauCeti.posRoots P b := b.mem_posRoots_of_mem_isNormalRootList hL hx
    have hneg : x ∈ TauCeti.negRoots P b := hmap_set ▸ hy
    exact (TauCeti.disjoint_posRoots_negRoots P b).le_bot ⟨hpos, hneg⟩
  · rw [P.circularRootList_def L, List.mem_append]
    rcases TauCeti.mem_posRoots_or_mem_negRoots P b i with hpos | hneg
    · exact Or.inl (b.mem_of_isNormalRootList_of_mem_posRoots hL hpos)
    · have him : i ∈ { j : ι | j ∈ L.map (- ·) } := hmap_set ▸ hneg
      exact Or.inr him

/-- **Khoroshkin--Tolstoy minimal-arc convexity**: if `(p, q)` is a minimal circular arc for a
normal root list `L` and `P.root CL[r] = P.root CL[p] + P.root CL[q]`, then `(p, r)` and `(r, q)`
are minimal circular arcs and `circularSteps D p r + circularSteps D r q = circularSteps D p q`. -/
theorem isMinimalCircularArc_root_add [IsDomain R] [P.IsReduced]
    {L : List ι} (hL : b.IsNormalRootList L)
    {p q r : Fin (2 * L.length)} (hpq : IsMinimalCircularArc L.length p q)
    (hsum : P.root ((P.circularRootList L)[r.1]'(by rw [P.length_circularRootList]; exact r.2)) =
      P.root ((P.circularRootList L)[p.1]'(by rw [P.length_circularRootList]; exact p.2)) +
      P.root ((P.circularRootList L)[q.1]'(by rw [P.length_circularRootList]; exact q.2))) :
    IsMinimalCircularArc L.length p r ∧
      IsMinimalCircularArc L.length r q ∧
      circularSteps L.length p r + circularSteps L.length r q = circularSteps L.length p q := by
  let := P.indexNeg
  have hL_unfold := (b.isNormalRootList_def L).mp hL
  rcases (isMinimalCircularArc_def L.length p q).mp hpq with ⟨hpq_pos, hpq_lt⟩
  have hsteps_calc : ∀ x y : Fin (2 * L.length),
      circularSteps L.length x y =
        if x.1 ≤ y.1 then y.1 - x.1 else y.1 + 2 * L.length - x.1 := by
    intro x y
    rw [circularSteps_def]
    split_ifs with hle
    · have heq : y.1 + 2 * L.length - x.1 = (y.1 - x.1) + 2 * L.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hpos_L : ∀ k (hk : k < L.length), b.IsPos (L[k]'hk) := fun k hk ↦
    (TauCeti.mem_posRoots P b _).mp
      (b.mem_posRoots_of_mem_isNormalRootList hL (List.getElem_mem hk))
  by_cases hp : p.1 < L.length <;> by_cases hq : q.1 < L.length
  · -- Case 1: p < D, q < D
    have hp_lt_q : p.1 < q.1 := by
      rw [hsteps_calc] at hpq_pos hpq_lt
      split_ifs at hpq_pos hpq_lt with hle <;> omega
    rw [P.getElem_circularRootList_lt hp, P.getElem_circularRootList_lt hq] at hsum
    have hr : r.1 < L.length := by
      by_contra hge
      have hge' : L.length ≤ r.1 := by omega
      rw [P.getElem_circularRootList_ge hge' r.2, P.root_neg_index] at hsum
      have hpos_r := Base.IsPos.add (hpos_L p.1 hp) (hpos_L q.1 hq)
        (by rw [P.root_neg_index]; exact hsum)
      exact ((Base.IsPos.neg_iff_not b _).mp hpos_r) (hpos_L (r.1 - L.length) (by omega))
    rw [P.getElem_circularRootList_lt hr] at hsum
    obtain ⟨hpr, hrq⟩ := hL_unfold.2.2 hp hr hq hp_lt_q hsum
    simp only [isMinimalCircularArc_def, hsteps_calc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
  · -- Case 2: p < D, D ≤ q
    have hq_ge : L.length ≤ q.1 := by omega
    set q' := q.1 - L.length
    have hq'_lt_p : q' < p.1 := by
      rw [hsteps_calc] at hpq_lt
      split_ifs at hpq_lt <;> omega
    rw [P.getElem_circularRootList_lt hp, P.getElem_circularRootList_ge hq_ge q.2,
      P.root_neg_index] at hsum
    by_cases hr : r.1 < L.length
    · rw [P.getElem_circularRootList_lt hr] at hsum
      have hsum' : P.root (L[p.1]'hp) = P.root (L[q']'(by omega)) + P.root (L[r.1]'hr) := by
        rw [eq_sub_of_add_eq hsum.symm, sub_neg_eq_add, add_comm]
      have hne_qr : q' ≠ r.1 := fun heq ↦ by
        have hL_eq : L[q']'(by omega) = L[r.1]'hr := by simp [heq]
        exact root_ne_add_self (P := P) (L[p.1]'hp) (L[r.1]'hr) (by rw [hsum', hL_eq])
      have hbet := b.between_of_isNormalRootList hL (by omega) hp hr hne_qr hsum'
      have hp_lt_r : p.1 < r.1 := by rcases hbet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
      simp only [isMinimalCircularArc_def, hsteps_calc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
    · have hr_ge : L.length ≤ r.1 := by omega
      set r' := r.1 - L.length
      rw [P.getElem_circularRootList_ge hr_ge r.2, P.root_neg_index] at hsum
      have hsum' : P.root (L[q']'(by omega)) = P.root (L[p.1]'hp) + P.root (L[r']'(by omega)) := by
        have h1 := eq_sub_of_add_eq' hsum.symm
        rw [← neg_inj]
        convert h1 using 1
        abel
      have hne_pr : p.1 ≠ r' := fun heq ↦ by
        have hL_eq : L[r']'(by omega) = L[p.1]'hp := by simp [← heq]
        exact root_ne_add_self (P := P) (L[q']'(by omega)) (L[p.1]'hp) (by rw [hsum', hL_eq])
      have hbet := b.between_of_isNormalRootList hL hp (by omega) (by omega) hne_pr hsum'
      have hr'_lt_q' : r' < q' := by rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      simp only [isMinimalCircularArc_def, hsteps_calc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
  · -- Case 3: D ≤ p, q < D
    have hp_ge : L.length ≤ p.1 := by omega
    set p' := p.1 - L.length
    have hq_lt_p' : q.1 < p' := by
      rw [hsteps_calc] at hpq_lt
      split_ifs at hpq_lt <;> omega
    rw [P.getElem_circularRootList_ge hp_ge p.2, P.getElem_circularRootList_lt hq,
      P.root_neg_index] at hsum
    by_cases hr : r.1 < L.length
    · rw [P.getElem_circularRootList_lt hr] at hsum
      have hsum' : P.root (L[q.1]'hq) = P.root (L[p']'(by omega)) + P.root (L[r.1]'hr) := by
        rw [eq_sub_of_add_eq' hsum.symm, sub_neg_eq_add, add_comm]
      have hne_pr : p' ≠ r.1 := fun heq ↦ by
        have hL_eq : L[p']'(by omega) = L[r.1]'hr := by simp [heq]
        exact root_ne_add_self (P := P) (L[q.1]'hq) (L[r.1]'hr) (by rw [hsum', hL_eq])
      have hbet := b.between_of_isNormalRootList hL (by omega) hq hr hne_pr hsum'
      have hr_lt_q : r.1 < q.1 := by rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      simp only [isMinimalCircularArc_def, hsteps_calc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
    · have hr_ge : L.length ≤ r.1 := by omega
      set r' := r.1 - L.length
      rw [P.getElem_circularRootList_ge hr_ge r.2, P.root_neg_index] at hsum
      have hsum' : P.root (L[p']'(by omega)) = P.root (L[q.1]'hq) + P.root (L[r']'(by omega)) := by
        have h1 := eq_sub_of_add_eq hsum.symm
        rw [← neg_inj]
        convert h1 using 1
        abel
      have hne_qr : q.1 ≠ r' := fun heq ↦ by
        have hL_eq : L[r']'(by omega) = L[q.1]'hq := by simp [← heq]
        exact root_ne_add_self (P := P) (L[p']'(by omega)) (L[q.1]'hq) (by rw [hsum', hL_eq])
      have hbet := b.between_of_isNormalRootList hL hq (by omega) (by omega) hne_qr hsum'
      have hp'_lt_r' : p' < r' := by rcases hbet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
      simp only [isMinimalCircularArc_def, hsteps_calc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
  · -- Case 4: D ≤ p, D ≤ q
    have hp_ge : L.length ≤ p.1 := by omega
    have hq_ge : L.length ≤ q.1 := by omega
    set p' := p.1 - L.length
    set q' := q.1 - L.length
    have hp'_lt_q' : p' < q' := by
      rw [hsteps_calc] at hpq_pos hpq_lt
      split_ifs at hpq_pos hpq_lt <;> omega
    rw [P.getElem_circularRootList_ge hp_ge p.2, P.getElem_circularRootList_ge hq_ge q.2,
      P.root_neg_index, P.root_neg_index] at hsum
    have hr_ge : L.length ≤ r.1 := by
      by_contra hlt
      have hr_lt : r.1 < L.length := by omega
      rw [P.getElem_circularRootList_lt hr_lt] at hsum
      have hneg_eq : P.root (-(L[r.1]'hr_lt)) =
          P.root (L[p']'(by omega)) + P.root (L[q']'(by omega)) := by
        rw [P.root_neg_index, hsum]; abel
      have hpos_neg := Base.IsPos.add (hpos_L p' (by omega)) (hpos_L q' (by omega)) hneg_eq
      exact ((Base.IsPos.neg_iff_not b _).mp hpos_neg) (hpos_L r.1 hr_lt)
    set r' := r.1 - L.length
    rw [P.getElem_circularRootList_ge hr_ge r.2, P.root_neg_index] at hsum
    have hsum' : P.root (L[r']'(by omega)) =
        P.root (L[p']'(by omega)) + P.root (L[q']'(by omega)) := by
      rw [← neg_inj, hsum]; abel
    obtain ⟨hpr', hrq'⟩ := hL_unfold.2.2 (by omega) (by omega) (by omega) hp'_lt_q' hsum'
    simp only [isMinimalCircularArc_def, hsteps_calc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega

/-- Every half-circle root system `P.circularHalfSystem L p₀` of a normal root list `L` is
additively closed (`P.IsAddClosed`) and partitions `ι` into `S` and `-S`. -/
theorem add_mem_circularHalfSystem [IsDomain R] [P.IsReduced]
    {L : List ι} (hL : b.IsNormalRootList L) (p₀ : Fin (2 * L.length)) :
    P.IsAddClosed (P.circularHalfSystem L p₀) ∧
      (let := P.indexNeg;
        Disjoint (P.circularHalfSystem L p₀) ((- ·) '' P.circularHalfSystem L p₀) ∧
        P.circularHalfSystem L p₀ ∪ ((- ·) '' P.circularHalfSystem L p₀) = Set.univ) := by
  let := P.indexNeg
  obtain ⟨hCL_nodup, hCL_all⟩ := b.nodup_and_mem_circularRootList hL
  have hD_pos : 0 < 2 * L.length := by have := p₀.2; omega
  have hanti : ∀ q : Fin (2 * L.length),
      let q' : Fin (2 * L.length) := ⟨(q.1 + L.length) % (2 * L.length), Nat.mod_lt _ hD_pos⟩;
      (P.circularRootList L)[q'.1]'(by rw [P.length_circularRootList]; exact q'.2) =
        -((P.circularRootList L)[q.1]'(by rw [P.length_circularRootList]; exact q.2)) ∧
      (circularSteps L.length p₀ q < L.length ↔ L.length ≤ circularSteps L.length p₀ q') := by
    intro q
    dsimp only
    have hmod_val : (q.1 + L.length) % (2 * L.length) =
        if q.1 < L.length then q.1 + L.length else q.1 - L.length := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · have heq : q.1 + L.length = (q.1 - L.length) + 2 * L.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · by_cases hlt : q.1 < L.length
      · have hge : L.length ≤ (q.1 + L.length) % (2 * L.length) := by rw [hmod_val]; simp [hlt]
        rw [P.getElem_circularRootList_ge hge (Nat.mod_lt _ hD_pos),
          P.getElem_circularRootList_lt hlt]
        congr 1; congr 1; rw [hmod_val]; simp [hlt]
      · have hge : L.length ≤ q.1 := by omega
        have hlt' : (q.1 + L.length) % (2 * L.length) < L.length := by
          rw [hmod_val]; simp [hlt]; omega
        rw [P.getElem_circularRootList_lt hlt', P.getElem_circularRootList_ge hge q.2, neg_neg]
        congr 1; rw [hmod_val]; simp [hlt]
    · simp only [circularSteps_def, hmod_val]
      have h1 : ∀ x : ℕ, x < 2 * L.length →
          (x + 2 * L.length - p₀.1) % (2 * L.length) =
            if p₀.1 ≤ x then x - p₀.1 else x + 2 * L.length - p₀.1 := by
        intro x hx
        split_ifs with hle
        · have heq : x + 2 * L.length - p₀.1 = (x - p₀.1) + 2 * L.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1 q.1 q.2, h1 _ (by split_ifs <;> omega)]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [P.isAddClosed_iff]
    intro x hx y hy z hz
    obtain ⟨qx, hqx, rfl⟩ := (P.mem_circularHalfSystem_iff L p₀ x).mp hx
    obtain ⟨qy, hqy, rfl⟩ := (P.mem_circularHalfSystem_iff L p₀ y).mp hy
    obtain ⟨rz, hrz_lt, hrz_eq⟩ := List.getElem_of_mem (hCL_all z)
    let r : Fin (2 * L.length) := ⟨rz, by rw [← P.length_circularRootList]; exact hrz_lt⟩
    have hz' : P.root ((P.circularRootList L)[r.1]'(by rw [P.length_circularRootList]; exact r.2)) =
        P.root ((P.circularRootList L)[qx.1]'(by rw [P.length_circularRootList]; exact qx.2)) +
        P.root ((P.circularRootList L)[qy.1]'(by rw [P.length_circularRootList]; exact qy.2)) := by
      simpa [r, hrz_eq] using hz
    have hne_xy : qx ≠ qy := fun hEq ↦ by
      subst hEq
      exact root_ne_add_self (P := P)
        ((P.circularRootList L)[r.1]'(by rw [P.length_circularRootList]; exact r.2))
        ((P.circularRootList L)[qx.1]'(by rw [P.length_circularRootList]; exact qx.2)) hz'
    have hm_calc : ∀ u v : Fin (2 * L.length),
        (v.1 + 2 * L.length - u.1) % (2 * L.length) =
          if u.1 ≤ v.1 then v.1 - u.1 else v.1 + 2 * L.length - u.1 := by
      intro u v; split_ifs with hle
      · have heq : v.1 + 2 * L.length - u.1 = (v.1 - u.1) + 2 * L.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hstep_diff : ∀ a c : Fin (2 * L.length),
        circularSteps L.length p₀ a < circularSteps L.length p₀ c →
        circularSteps L.length a c =
          circularSteps L.length p₀ c - circularSteps L.length p₀ a := by
      intro a c hlt
      simp only [circularSteps_def] at hlt ⊢
      rw [hm_calc p₀ a, hm_calc p₀ c] at hlt ⊢
      rw [hm_calc a c]
      split_ifs at hlt ⊢ <;> omega
    have hstep_inj : circularSteps L.length p₀ qx ≠ circularSteps L.length p₀ qy :=
      fun heq ↦ hne_xy <| by
        apply Fin.ext
        simp only [circularSteps_def, hm_calc p₀ qx, hm_calc p₀ qy] at heq
        split_ifs at heq <;> omega
    have hstep_add : ∀ a c : Fin (2 * L.length),
        circularSteps L.length p₀ a + circularSteps L.length a c < 2 * L.length →
        circularSteps L.length p₀ c =
          circularSteps L.length p₀ a + circularSteps L.length a c := by
      intro a c hlt
      have hmod : (circularSteps L.length p₀ a + circularSteps L.length a c) % (2 * L.length) =
          circularSteps L.length p₀ c := by
        simp only [circularSteps_def]
        rw [← Nat.add_mod]
        have heq : (a.1 + 2 * L.length - p₀.1) + (c.1 + 2 * L.length - a.1) =
            (c.1 + 2 * L.length - p₀.1) + 2 * L.length := by omega
        rw [heq, Nat.add_mod_right]
      rw [← hmod, Nat.mod_eq_of_lt hlt]
    rw [P.mem_circularHalfSystem_iff]
    rcases lt_or_gt_of_ne hstep_inj with hlt | hgt
    · have hxy_arc : IsMinimalCircularArc L.length qx qy := by
        rw [isMinimalCircularArc_def, hstep_diff qx qy hlt]; omega
      obtain ⟨hxr, _, hsum_steps⟩ := b.isMinimalCircularArc_root_add hL hxy_arc hz'
      rw [isMinimalCircularArc_def] at hxr
      refine ⟨r, ?_, hrz_eq⟩
      have hpr_eq : circularSteps L.length p₀ r =
          circularSteps L.length p₀ qx + circularSteps L.length qx r :=
        hstep_add qx r (by omega)
      rw [hstep_diff qx qy hlt] at hsum_steps
      omega
    · have hyx_arc : IsMinimalCircularArc L.length qy qx := by
        rw [isMinimalCircularArc_def, hstep_diff qy qx hgt]; omega
      obtain ⟨hyr, _, hsum_steps⟩ := b.isMinimalCircularArc_root_add hL hyx_arc
        (by rw [add_comm]; exact hz')
      rw [isMinimalCircularArc_def] at hyr
      refine ⟨r, ?_, hrz_eq⟩
      have hpr_eq : circularSteps L.length p₀ r =
          circularSteps L.length p₀ qy + circularSteps L.length qy r :=
        hstep_add qy r (by omega)
      rw [hstep_diff qy qx hgt] at hsum_steps
      omega
  · rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    obtain ⟨qx, hqx, hqx_eq⟩ := (P.mem_circularHalfSystem_iff L p₀ _).mp hx
    obtain ⟨qy, hqy, hqy_eq⟩ := (P.mem_circularHalfSystem_iff L p₀ _).mp hy
    obtain ⟨hanti_eq, hanti_step⟩ := hanti qy
    have hCL_eq :
        (P.circularRootList L)[qx.1]'(by rw [P.length_circularRootList]; exact qx.2) =
        (P.circularRootList L)[(qy.1 + L.length) % (2 * L.length)]'(by
          rw [P.length_circularRootList]; exact Nat.mod_lt _ hD_pos) := by
      rw [hqx_eq, ← hqy_eq]; exact hanti_eq.symm
    have hqx_qy' : qx = ⟨(qy.1 + L.length) % (2 * L.length), Nat.mod_lt _ hD_pos⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff hCL_nodup).mp hCL_eq)
    rw [← hqx_qy'] at hanti_step
    have hge := hanti_step.mp hqy
    omega
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (hCL_all x)
    let q : Fin (2 * L.length) := ⟨k, by rw [← P.length_circularRootList]; exact hk_lt⟩
    by_cases hq_lt : circularSteps L.length p₀ q < L.length
    · exact Or.inl ((P.mem_circularHalfSystem_iff L p₀ x).mpr ⟨q, hq_lt, hk_eq⟩)
    · obtain ⟨hanti_eq, hanti_step⟩ := hanti q
      have hq'_lt : circularSteps L.length p₀
          ⟨(q.1 + L.length) % (2 * L.length), Nat.mod_lt _ hD_pos⟩ < L.length := by
        by_contra hge
        exact hq_lt (hanti_step.mpr (by omega))
      refine Or.inr ⟨(P.circularRootList L)[(q.1 + L.length) % (2 * L.length)]'(by
          rw [P.length_circularRootList]; exact Nat.mod_lt _ hD_pos),
        (P.mem_circularHalfSystem_iff L p₀ _).mpr ⟨_, hq'_lt, rfl⟩, ?_⟩
      dsimp only
      rw [hanti_eq, neg_neg, hk_eq]

end CircularNormalOrdering

/-! ### 4. Bipartite Weyl involution disjointness and circular-shift length invariance -/

section BipartiteShift

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- **Bipartite involution inversion decomposition**: if `s₁, s₂ : P.weylGroup` are involutions
(`s₁ * s₁ = 1`, `s₂ * s₂ = 1`) with disjoint inversion sets, then
`inversions P b (s₁ * s₂) = inversions P b s₂ ∪ P.weylGroupToPerm s₂ '' inversions P b s₁`
with disjoint summands. -/
theorem inversions_mul_involutions_of_disjoint {s₁ s₂ : P.weylGroup}
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hdisj : Disjoint (TauCeti.inversions P b s₁) (TauCeti.inversions P b s₂)) :
    Disjoint (TauCeti.inversions P b s₂)
        (P.weylGroupToPerm s₂ '' TauCeti.inversions P b s₁) ∧
      TauCeti.inversions P b (s₁ * s₂) =
        TauCeti.inversions P b s₂ ∪ P.weylGroupToPerm s₂ '' TauCeti.inversions P b s₁ := by
  let := P.indexNeg
  have hs₁_perm : ∀ x : ι, P.weylGroupToPerm s₁ (P.weylGroupToPerm s₁ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₁, map_one, Equiv.Perm.one_apply]
  have hs₂_perm : ∀ x : ι, P.weylGroupToPerm s₂ (P.weylGroupToPerm s₂ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₂, map_one, Equiv.Perm.one_apply]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro β hβ ⟨α, hα, rfl⟩
    have hneg := ((TauCeti.mem_inversions P b s₂ _).mp hβ).2
    rw [hs₂_perm] at hneg
    exact hneg ((TauCeti.mem_inversions P b s₁ α).mp hα).1
  · ext β
    simp only [Set.mem_union, Set.mem_image, TauCeti.mem_inversions, map_mul, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨hβ_pos, hneg⟩
      by_cases hs₂β : b.IsPos (P.weylGroupToPerm s₂ β)
      · exact Or.inr ⟨P.weylGroupToPerm s₂ β, ⟨hs₂β, hneg⟩, hs₂_perm β⟩
      · exact Or.inl ⟨hβ_pos, hs₂β⟩
    · rintro (⟨hβ_pos, hs₂β_neg⟩ | ⟨α, ⟨hα_pos, hs₁α_neg⟩, rfl⟩)
      · refine ⟨hβ_pos, fun hs₁s₂_pos ↦ ?_⟩
        set α := -(P.weylGroupToPerm s₂ β)
        have hα_pos : b.IsPos α := (Base.IsPos.neg_iff_not b _).mpr hs₂β_neg
        have hα_s₁ : α ∈ TauCeti.inversions P b s₁ := by
          rw [TauCeti.mem_inversions]
          refine ⟨hα_pos, ?_⟩
          rw [P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not, not_not]
          exact hs₁s₂_pos
        have hα_s₂ : α ∈ TauCeti.inversions P b s₂ := by
          rw [TauCeti.mem_inversions]
          refine ⟨hα_pos, ?_⟩
          rw [P.weylGroupToPerm_neg, hs₂_perm, Base.IsPos.neg_iff_not, not_not]
          exact hβ_pos
        exact hdisj.le_bot ⟨hα_s₁, hα_s₂⟩
      · have hα_not_s₂ : α ∉ TauCeti.inversions P b s₂ := fun h ↦
          hdisj.le_bot ⟨(TauCeti.mem_inversions P b s₁ α).mpr ⟨hα_pos, hs₁α_neg⟩, h⟩
        rw [TauCeti.mem_inversions] at hα_not_s₂
        have hs₂α_pos : b.IsPos (P.weylGroupToPerm s₂ α) := by tauto
        rw [hs₂_perm]
        exact ⟨hs₂α_pos, hs₁α_neg⟩

/-- **Length additivity for involutions**: for involutions `s₁, s₂ : P.weylGroup` on a finite root
index type, `l(s₁ * s₂) = l(s₁) + l(s₂)` iff `Disjoint (inversions P b s₁) (inversions P b s₂)`. -/
theorem ncard_inversions_mul_involutions_of_disjoint [Finite ι] {s₁ s₂ : P.weylGroup}
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) :
    (TauCeti.inversions P b (s₁ * s₂)).ncard =
        (TauCeti.inversions P b s₁).ncard + (TauCeti.inversions P b s₂).ncard ↔
      Disjoint (TauCeti.inversions P b s₁) (TauCeti.inversions P b s₂) := by
  let := P.indexNeg
  have hs₂_perm : ∀ x : ι, P.weylGroupToPerm s₂ (P.weylGroupToPerm s₂ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₂, map_one, Equiv.Perm.one_apply]
  refine ⟨fun hcard ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro α hα₁ hα₂
    have hα₁' := (TauCeti.mem_inversions P b s₁ α).mp hα₁
    have hα₂' := (TauCeti.mem_inversions P b s₂ α).mp hα₂
    set β₀ := -(P.weylGroupToPerm s₂ α)
    have hβ₀_in_s₂ : β₀ ∈ TauCeti.inversions P b s₂ := by
      rw [TauCeti.mem_inversions]
      refine ⟨(Base.IsPos.neg_iff_not b _).mpr hα₂'.2, ?_⟩
      rw [P.weylGroupToPerm_neg, hs₂_perm, Base.IsPos.neg_iff_not, not_not]
      exact hα₁'.1
    have hβ₀_not_prod : β₀ ∉ TauCeti.inversions P b (s₁ * s₂) := by
      rw [TauCeti.mem_inversions, map_mul, Equiv.Perm.mul_apply]
      intro h
      apply h.2
      rw [P.weylGroupToPerm_neg, hs₂_perm, P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not]
      exact hα₁'.2
    have hsub : TauCeti.inversions P b (s₁ * s₂) ⊆
        (TauCeti.inversions P b s₂ \ {β₀}) ∪
          P.weylGroupToPerm s₂ '' TauCeti.inversions P b s₁ := by
      intro β hβ
      have hβ' := (TauCeti.mem_inversions P b (s₁ * s₂) β).mp hβ
      rw [map_mul, Equiv.Perm.mul_apply] at hβ'
      by_cases hs₂β : b.IsPos (P.weylGroupToPerm s₂ β)
      · exact Or.inr ⟨P.weylGroupToPerm s₂ β,
          (TauCeti.mem_inversions P b s₁ _).mpr ⟨hs₂β, hβ'.2⟩, hs₂_perm β⟩
      · refine Or.inl ⟨(TauCeti.mem_inversions P b s₂ β).mpr ⟨hβ'.1, hs₂β⟩,
          fun hEq ↦ hβ₀_not_prod ?_⟩
        rw [Set.mem_singleton_iff] at hEq
        subst hEq
        exact hβ
    have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 := Set.ncard_union_le (TauCeti.inversions P b s₂ \ {β₀})
      (P.weylGroupToPerm s₂ '' TauCeti.inversions P b s₁)
    have himg : (P.weylGroupToPerm s₂ '' TauCeti.inversions P b s₁).ncard =
        (TauCeti.inversions P b s₁).ncard :=
      Set.ncard_image_of_injective _ (P.weylGroupToPerm s₂).injective
    have hsdiff : (TauCeti.inversions P b s₂ \ {β₀}).ncard + 1 =
        (TauCeti.inversions P b s₂).ncard := by
      simpa using Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr hβ₀_in_s₂) (Set.toFinite _)
    omega
  · obtain ⟨hdisj', heq⟩ := b.inversions_mul_involutions_of_disjoint hs₁ hs₂ hdisj
    rw [heq, Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (P.weylGroupToPerm s₂).injective, add_comm]

/-- Shifted positive root set `(posRoots P b \ A) ∪ (-A)` obtained by flipping signs on `A`. -/
def shiftedPosSet (A : Set ι) : Set ι :=
  let := P.indexNeg
  (TauCeti.posRoots P b \ A) ∪ ((- ·) '' A)

theorem shiftedPosSet_def (A : Set ι) :
    let := P.indexNeg;
    b.shiftedPosSet A = (TauCeti.posRoots P b \ A) ∪ ((- ·) '' A) := by
  rw [shiftedPosSet]

/-- Explicit formula for the `(s₁ * s₂)`-inversions of `b.shiftedPosSet A` when `s₁, s₂` are
involutions, `s₂ '' inversions P b s₁ ⊆ posRoots P b \ (inversions P b s₁ ∪ inversions P b s₂)`,
and `A ⊆ inversions P b s₁`. -/
theorem shiftedInversions_eq {s₁ s₂ : P.weylGroup}
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hs₂_maps : MapsTo (P.weylGroupToPerm s₂) (TauCeti.inversions P b s₁)
      (TauCeti.posRoots P b \ (TauCeti.inversions P b s₁ ∪ TauCeti.inversions P b s₂)))
    {A : Set ι} (hA : A ⊆ TauCeti.inversions P b s₁) :
    let := P.indexNeg;
    P.setInversions (b.shiftedPosSet A) (s₁ * s₂) =
      (TauCeti.inversions P b (s₁ * s₂) \
          ((fun α ↦ P.weylGroupToPerm s₂ (-(P.weylGroupToPerm s₁ α))) '' A)) ∪
        ((- ·) '' A) := by
  let := P.indexNeg
  have hs₁_perm : ∀ x : ι, P.weylGroupToPerm s₁ (P.weylGroupToPerm s₁ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₁, map_one, Equiv.Perm.one_apply]
  have hs₂_perm : ∀ x : ι, P.weylGroupToPerm s₂ (P.weylGroupToPerm s₂ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₂, map_one, Equiv.Perm.one_apply]
  have hneg_s₁ : ∀ α ∈ TauCeti.inversions P b s₁,
      -(P.weylGroupToPerm s₁ α) ∈ TauCeti.inversions P b s₁ := fun α hα ↦ by
    have hα' := (TauCeti.mem_inversions P b s₁ α).mp hα
    rw [TauCeti.mem_inversions]
    refine ⟨(Base.IsPos.neg_iff_not b _).mpr hα'.2, ?_⟩
    rw [P.weylGroupToPerm_neg, hs₁_perm, Base.IsPos.neg_iff_not, not_not]
    exact hα'.1
  have hs_A : ∀ a ∈ A, P.weylGroupToPerm (s₁ * s₂) a ∈ TauCeti.posRoots P b \ A := by
    intro a ha
    have ha₁ := hA ha
    have hs₂a := hs₂_maps ha₁
    have hs₂a_pos : b.IsPos (P.weylGroupToPerm s₂ a) :=
      (TauCeti.mem_posRoots P b _).mp hs₂a.1
    have hs₂a_not_s₁ : P.weylGroupToPerm s₂ a ∉ TauCeti.inversions P b s₁ :=
      fun h ↦ hs₂a.2 (Or.inl h)
    have hpos_sa : b.IsPos (P.weylGroupToPerm (s₁ * s₂) a) := by
      rw [map_mul, Equiv.Perm.mul_apply]
      by_contra hneg
      exact hs₂a_not_s₁ ((TauCeti.mem_inversions P b s₁ _).mpr ⟨hs₂a_pos, hneg⟩)
    refine ⟨(TauCeti.mem_posRoots P b _).mpr hpos_sa, fun ha' ↦ ?_⟩
    have hs₁_neg : ¬ b.IsPos (P.weylGroupToPerm s₁ (P.weylGroupToPerm (s₁ * s₂) a)) :=
      ((TauCeti.mem_inversions P b s₁ _).mp (hA ha')).2
    rw [map_mul, Equiv.Perm.mul_apply, hs₁_perm] at hs₁_neg
    exact hs₁_neg hs₂a_pos
  set f : ι → ι := fun α ↦ P.weylGroupToPerm s₂ (-(P.weylGroupToPerm s₁ α))
  have hf_apply : ∀ α : ι, P.weylGroupToPerm (s₁ * s₂) (f α) = -α := fun α ↦ by
    simp only [f, map_mul, Equiv.Perm.mul_apply, hs₂_perm, P.weylGroupToPerm_neg, hs₁_perm]
  have hf_iff : ∀ x α : ι, P.weylGroupToPerm (s₁ * s₂) x = -α ↔ x = f α := fun x α ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hf_apply α⟩
    have h1 := congrArg (fun y ↦ P.weylGroupToPerm s₂ (P.weylGroupToPerm s₁ y)) h
    simpa only [f, map_mul, Equiv.Perm.mul_apply, hs₁_perm, hs₂_perm,
      P.weylGroupToPerm_neg] using h1
  have hf_pos : ∀ a ∈ A, f a ∈ TauCeti.inversions P b (s₁ * s₂) ∧ f a ∉ A := by
    intro a ha
    have ha₁ := hA ha
    have ha₁' := (TauCeti.mem_inversions P b s₁ a).mp ha₁
    have hm := hs₂_maps (hneg_s₁ a ha₁)
    have hfa_pos : b.IsPos (f a) := (TauCeti.mem_posRoots P b _).mp hm.1
    refine ⟨(TauCeti.mem_inversions P b (s₁ * s₂) _).mpr ⟨hfa_pos, ?_⟩,
      fun hfaA ↦ hm.2 (Or.inl (hA hfaA))⟩
    rw [hf_apply, Base.IsPos.neg_iff_not, not_not]
    exact ha₁'.1
  have hno_pos_to_A : ∀ x : ι, b.IsPos x → P.weylGroupToPerm (s₁ * s₂) x ∉ A := by
    intro x hx ha
    have h1 : P.weylGroupToPerm (s₁ * s₂) (-x) = -(P.weylGroupToPerm (s₁ * s₂) x) :=
      P.weylGroupToPerm_neg _ x
    have hx_eq : -x = f (P.weylGroupToPerm (s₁ * s₂) x) := (hf_iff (-x) _).mp h1
    have hfa_pos : b.IsPos (f (P.weylGroupToPerm (s₁ * s₂) x)) :=
      ((TauCeti.mem_inversions P b (s₁ * s₂) _).mp (hf_pos _ ha).1).1
    rw [← hx_eq, Base.IsPos.neg_iff_not] at hfa_pos
    exact hfa_pos hx
  ext x
  rw [P.mem_setInversions_iff, b.shiftedPosSet_def A]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, TauCeti.mem_posRoots,
    TauCeti.mem_inversions]
  constructor
  · rintro ⟨(⟨hx_pos, hx_not_A⟩ | ⟨a, haA, rfl⟩), hx_out⟩
    · push Not at hx_out
      rcases hx_out with ⟨hnot_pos_sdiff, hnot_neg_A⟩
      have hsx_not_A : P.weylGroupToPerm (s₁ * s₂) x ∉ A := hno_pos_to_A x hx_pos
      have hsx_neg : ¬ b.IsPos (P.weylGroupToPerm (s₁ * s₂) x) :=
        fun hpos ↦ hsx_not_A (hnot_pos_sdiff hpos)
      refine Or.inl ⟨⟨hx_pos, hsx_neg⟩, ?_⟩
      rintro ⟨a, haA, rfl⟩
      exact hnot_neg_A a haA (hf_apply a).symm
    · exact Or.inr ⟨a, haA, rfl⟩
  · rintro (⟨⟨hx_pos, hsx_neg⟩, hx_not_f⟩ | ⟨a, haA, rfl⟩)
    · have hx_not_A : x ∉ A := fun hxA ↦ hsx_neg ((TauCeti.mem_posRoots P b _).mp (hs_A x hxA).1)
      refine ⟨Or.inl ⟨hx_pos, hx_not_A⟩, ?_⟩
      rintro (⟨hsx_pos, _⟩ | ⟨a, haA, hsa_eq⟩)
      · exact hsx_neg hsx_pos
      · exact hx_not_f ⟨a, haA, ((hf_iff x a).mp hsa_eq.symm).symm⟩
    · refine ⟨Or.inr ⟨a, haA, rfl⟩, ?_⟩
      have hsa := hs_A a haA
      have hsa_pos : b.IsPos (P.weylGroupToPerm (s₁ * s₂) a) :=
        (TauCeti.mem_posRoots P b _).mp hsa.1
      rw [P.weylGroupToPerm_neg]
      rintro (⟨hneg_pos, _⟩ | ⟨a', ha'A, hneg_eq⟩)
      · exact ((Base.IsPos.neg_iff_not b _).mp hneg_pos) hsa_pos
      · exact hsa.2 (neg_inj.mp hneg_eq ▸ ha'A)

/-- **Circular-shift length invariance**: under the hypotheses of `shiftedInversions_eq` on a
finite root index type, `(P.setInversions (b.shiftedPosSet A) (s₁ * s₂)).ncard =
(TauCeti.inversions P b (s₁ * s₂)).ncard`. -/
theorem ncard_shiftedInversions_eq_ncard_inversions [Finite ι] {s₁ s₂ : P.weylGroup}
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (hs₂_maps : MapsTo (P.weylGroupToPerm s₂) (TauCeti.inversions P b s₁)
      (TauCeti.posRoots P b \ (TauCeti.inversions P b s₁ ∪ TauCeti.inversions P b s₂)))
    {A : Set ι} (hA : A ⊆ TauCeti.inversions P b s₁) :
    (P.setInversions (b.shiftedPosSet A) (s₁ * s₂)).ncard =
      (TauCeti.inversions P b (s₁ * s₂)).ncard := by
  let := P.indexNeg
  rw [b.shiftedInversions_eq hs₁ hs₂ hs₂_maps hA]
  set f : ι → ι := fun α ↦ P.weylGroupToPerm s₂ (-(P.weylGroupToPerm s₁ α))
  have hf_inj : Injective f :=
    (P.weylGroupToPerm s₂).injective.comp ((Equiv.neg ι).injective.comp
      (P.weylGroupToPerm s₁).injective)
  have hs₁_perm : ∀ x : ι, P.weylGroupToPerm s₁ (P.weylGroupToPerm s₁ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₁, map_one, Equiv.Perm.one_apply]
  have hs₂_perm : ∀ x : ι, P.weylGroupToPerm s₂ (P.weylGroupToPerm s₂ x) = x := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← map_mul, hs₂, map_one, Equiv.Perm.one_apply]
  have hsub : f '' A ⊆ TauCeti.inversions P b (s₁ * s₂) := by
    rintro _ ⟨a, haA, rfl⟩
    have ha₁' := (TauCeti.mem_inversions P b s₁ a).mp (hA haA)
    have hneg_a : -(P.weylGroupToPerm s₁ a) ∈ TauCeti.inversions P b s₁ := by
      rw [TauCeti.mem_inversions]
      refine ⟨(Base.IsPos.neg_iff_not b _).mpr ha₁'.2, ?_⟩
      rw [P.weylGroupToPerm_neg, hs₁_perm, Base.IsPos.neg_iff_not, not_not]
      exact ha₁'.1
    have hm := hs₂_maps hneg_a
    rw [TauCeti.mem_inversions]
    refine ⟨(TauCeti.mem_posRoots P b _).mp hm.1, ?_⟩
    simp only [f, map_mul, Equiv.Perm.mul_apply, hs₂_perm, P.weylGroupToPerm_neg, hs₁_perm,
      Base.IsPos.neg_iff_not, not_not]
    exact ha₁'.1
  have hdisj_union : Disjoint (TauCeti.inversions P b (s₁ * s₂) \ (f '' A)) ((- ·) '' A) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx_inv, _⟩ ⟨a, haA, rfl⟩
    have hx_pos := ((TauCeti.mem_inversions P b (s₁ * s₂) _).mp hx_inv).1
    have ha_pos := ((TauCeti.mem_inversions P b s₁ a).mp (hA haA)).1
    exact ((Base.IsPos.neg_iff_not b a).mp hx_pos) ha_pos
  rw [Set.ncard_union_eq hdisj_union (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective A neg_injective,
    ← Set.ncard_image_of_injective A hf_inj,
    Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)]

end BipartiteShift

end Base
end RootPairing
