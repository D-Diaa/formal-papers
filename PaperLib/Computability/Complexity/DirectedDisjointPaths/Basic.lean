/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Disjoint Paths: Problem Encoding, Weak Duality, and Split Network

This module defines the set-to-set vertex-disjoint directed paths problem on finite digraphs
`V_n = {0, ..., n - 1}`, the binary instance encoding `encDDP`, weak duality against vertex
separators, and the unit-capacity vertex-splitting flow network `N(I)` with basic degree and
flow-cut duality bounds.

## Main definitions

- `PaperLib.Computability.DirectedDisjointPaths.IsSimpleDirPath`,
  `PaperLib.Computability.DirectedDisjointPaths.IsDisjointPathFamily`,
  `PaperLib.Computability.DirectedDisjointPaths.IsVertexSeparator`: simple directed `A`--`B`
  paths, pairwise vertex-disjoint `k`-families, and `A`--`B` vertex separators on `V_n`.
- `PaperLib.Computability.DirectedDisjointPaths.DDPInstance`,
  `PaperLib.Computability.DirectedDisjointPaths.DDPInstance.IsWellFormed`,
  `PaperLib.Computability.DirectedDisjointPaths.ddpLanguage`,
  `PaperLib.Computability.DirectedDisjointPaths.encDDP`: decision instance, well-formedness,
  set-to-set vertex-disjoint directed paths language `L_DDP`, and binary encoding `encDDP`.
- `PaperLib.Computability.DirectedDisjointPaths.splitCap`,
  `PaperLib.Computability.DirectedDisjointPaths.IsUnitSplitFlow`,
  `PaperLib.Computability.DirectedDisjointPaths.IsSTCut`,
  `PaperLib.Computability.DirectedDisjointPaths.cutCap`: unit-capacity vertex-splitting network
  on `2 * n + 2` vertices, feasible unit-capacity `s`--`t` flows, and `s`--`t` cuts.

## Main results

- `PaperLib.Computability.DirectedDisjointPaths.weakDuality`,
  `PaperLib.Computability.DirectedDisjointPaths.weakDuality_bounds`: weak duality `k ≤ |Y|` and
  `k ≤ min(|A|, |B|, n)`.
- `PaperLib.Computability.DirectedDisjointPaths.flowVal_nonneg_and_le`,
  `PaperLib.Computability.DirectedDisjointPaths.flow_degree_vIn_vOut`,
  `PaperLib.Computability.DirectedDisjointPaths.flow_cut_duality`: unit degree bounds and
  flow-cut weak duality with complementary slackness.

## References

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer-Verlag, Berlin, 2003, Section 9.1.
- Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009.
-/

public section

namespace PaperLib.Computability.DirectedDisjointPaths

open Turing.MultiTapeTM

/-! ### 1. Directed Paths, Vertex Separators, and Problem Encoding -/

section PathsAndInstances

/-- A finite vertex list `p` is a simple directed `A`--`B` path in `(V_n, adj)` if it is
nonempty, duplicate-free, lies in `{0, ..., n - 1}`, starts in `A`, ends in `B`, and traverses
valid directed arcs. -/
@[expose] def IsSimpleDirPath (n : ℕ) (adj : ℕ → ℕ → Bool) (A B : Finset ℕ)
    (p : List ℕ) : Prop :=
  p.Nodup ∧ p ≠ [] ∧ (∀ v ∈ p, v < n) ∧ (∃ a ∈ A, p.head? = some a) ∧
    (∃ b ∈ B, p.getLast? = some b) ∧
    (∀ i (hi : i + 1 < p.length), adj p[i] p[i + 1] = true)

/-- A list `P` of `k` paths is a valid `k`-family of pairwise vertex-disjoint simple directed
`A`--`B` paths in `(V_n, adj)`. -/
@[expose] def IsDisjointPathFamily (n : ℕ) (adj : ℕ → ℕ → Bool) (A B : Finset ℕ) (k : ℕ)
    (P : List (List ℕ)) : Prop :=
  P.length = k ∧ (∀ p ∈ P, IsSimpleDirPath n adj A B p) ∧ P.Pairwise List.Disjoint

/-- A vertex subset `Y ⊆ {0, ..., n - 1}` is an `A`--`B` vertex separator in `(V_n, adj)` if
every simple directed `A`--`B` path intersects `Y`. -/
@[expose] def IsVertexSeparator (n : ℕ) (adj : ℕ → ℕ → Bool) (A B Y : Finset ℕ) : Prop :=
  (∀ y ∈ Y, y < n) ∧ ∀ p, IsSimpleDirPath n adj A B p → ∃ y ∈ p, y ∈ Y

/-- Taking a prefix of a valid `k`-family yields a valid `m`-family for any `m ≤ k`. -/
theorem IsDisjointPathFamily.take {n : ℕ} {adj : ℕ → ℕ → Bool} {A B : Finset ℕ} {k m : ℕ}
    {P : List (List ℕ)} (hP : IsDisjointPathFamily n adj A B k P) (hmk : m ≤ k) :
    IsDisjointPathFamily n adj A B m (P.take m) := by
  refine ⟨by rw [List.length_take, hP.1, min_eq_left hmk], ?_, ?_⟩
  · exact fun p hp => hP.2.1 p (List.mem_of_mem_take hp)
  · exact hP.2.2.sublist (List.take_sublist m P)

/-- Every singleton `[v]` with `v ∈ A ∩ B` and `v < n` is a simple directed `A`--`B` path. -/
theorem isSimpleDirPath_singleton {n : ℕ} {adj : ℕ → ℕ → Bool} {A B : Finset ℕ} {v : ℕ}
    (hvn : v < n) (hvA : v ∈ A) (hvB : v ∈ B) : IsSimpleDirPath n adj A B [v] := by
  refine ⟨List.nodup_singleton v, List.cons_ne_nil v [], ?_, ⟨v, hvA, rfl⟩, ⟨v, hvB, rfl⟩, ?_⟩
  · intro u hu; rw [List.mem_singleton] at hu; subst hu; exact hvn
  · intro i hi; simp at hi

/-- Every `A`--`B` vertex separator contains `A ∩ B` (within `{0, ..., n - 1}`). -/
theorem inter_subset_of_isVertexSeparator {n : ℕ} {adj : ℕ → ℕ → Bool} {A B Y : Finset ℕ}
    (hY : IsVertexSeparator n adj A B Y) {v : ℕ} (hvn : v < n) (hvA : v ∈ A) (hvB : v ∈ B) :
    v ∈ Y := by
  obtain ⟨y, hy, hyY⟩ := hY.2 [v] (isSimpleDirPath_singleton hvn hvA hvB)
  rw [List.mem_singleton] at hy
  rwa [← hy]

/-- Instance of the set-to-set vertex-disjoint directed paths problem:
`(n, adjMatrix, aMask, bMask, target)`. -/
@[ext]
structure DDPInstance where
  /-- Number of vertices `n`, so the vertex set is `{0, ..., n - 1}`. -/
  n : ℕ
  /-- `n × n` Boolean adjacency matrix stored row-major. -/
  adjMatrix : List (List Bool)
  /-- Length-`n` Boolean membership mask for source terminal set `A`. -/
  aMask : List Bool
  /-- Length-`n` Boolean membership mask for target terminal set `B`. -/
  bMask : List Bool
  /-- Requested minimum number of vertex-disjoint `A`--`B` paths. -/
  target : ℤ
  deriving DecidableEq

/-- Well-formedness of a `DDPInstance`: `adjMatrix` is `n × n` and both masks have length `n`. -/
@[expose] def DDPInstance.IsWellFormed (I : DDPInstance) : Prop :=
  I.adjMatrix.length = I.n ∧ (∀ r ∈ I.adjMatrix, r.length = I.n) ∧
    I.aMask.length = I.n ∧ I.bMask.length = I.n

/-- Totalized Boolean well-formedness check for `DDPInstance`. -/
@[expose] def DDPInstance.isWellFormedBool (I : DDPInstance) : Bool :=
  decide (I.adjMatrix.length = I.n) &&
    I.adjMatrix.all (fun r => decide (r.length = I.n)) &&
    decide (I.aMask.length = I.n) &&
    decide (I.bMask.length = I.n)

theorem DDPInstance.isWellFormedBool_eq_true_iff (I : DDPInstance) :
    I.isWellFormedBool = true ↔ I.IsWellFormed := by
  simp [DDPInstance.isWellFormedBool, DDPInstance.IsWellFormed, Bool.and_eq_true, List.all_eq_true]
  tauto

/-- Adjacency predicate `D(I)` extracted from `I.adjMatrix`. -/
@[expose] def DDPInstance.adj (I : DDPInstance) (u v : ℕ) : Bool :=
  (I.adjMatrix.getD u []).getD v false

/-- Boolean membership predicate for `A(I)` on `{0, ..., I.n - 1}`. -/
@[expose] def DDPInstance.inA (I : DDPInstance) (v : ℕ) : Bool :=
  decide (v < I.n) && I.aMask.getD v false

/-- Boolean membership predicate for `B(I)` on `{0, ..., I.n - 1}`. -/
@[expose] def DDPInstance.inB (I : DDPInstance) (v : ℕ) : Bool :=
  decide (v < I.n) && I.bMask.getD v false

/-- Source terminal set `A(I) ⊆ {0, ..., I.n - 1}`. -/
@[expose] def DDPInstance.srcSet (I : DDPInstance) : Finset ℕ :=
  (Finset.range I.n).filter fun v => I.aMask.getD v false

/-- Target terminal set `B(I) ⊆ {0, ..., I.n - 1}`. -/
@[expose] def DDPInstance.tgtSet (I : DDPInstance) : Finset ℕ :=
  (Finset.range I.n).filter fun v => I.bMask.getD v false

@[simp] theorem DDPInstance.mem_srcSet {I : DDPInstance} {v : ℕ} :
    v ∈ I.srcSet ↔ I.inA v = true := by
  simp [DDPInstance.srcSet, DDPInstance.inA, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]

@[simp] theorem DDPInstance.mem_tgtSet {I : DDPInstance} {v : ℕ} :
    v ∈ I.tgtSet ↔ I.inB v = true := by
  simp [DDPInstance.tgtSet, DDPInstance.inB, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]

theorem DDPInstance.srcSet_lt {I : DDPInstance} {v : ℕ} (hv : v ∈ I.srcSet) : v < I.n :=
  (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)

theorem DDPInstance.tgtSet_lt {I : DDPInstance} {v : ℕ} (hv : v ∈ I.tgtSet) : v < I.n :=
  (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)

/-- Decision language `L_DDP` of well-formed instances admitting `max(target, 0)` pairwise
vertex-disjoint simple directed `A(I)`--`B(I)` paths. -/
@[expose] def ddpLanguage : Set DDPInstance :=
  {I | I.IsWellFormed ∧
    ∃ P : List (List ℕ), IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet I.target.toNat P}

/-- Equivalence between `I ∈ ddpLanguage` and existence of a valid `k`-family with
`I.target ≤ k`. -/
theorem mem_ddpLanguage_iff_exists_ge (I : DDPInstance) :
    I ∈ ddpLanguage ↔ I.IsWellFormed ∧
      ∃ k : ℕ, I.target ≤ k ∧
        ∃ P : List (List ℕ), IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet k P := by
  constructor
  · rintro ⟨hwf, P, hP⟩
    exact ⟨hwf, I.target.toNat, by omega, P, hP⟩
  · rintro ⟨hwf, k, hk, P, hP⟩
    refine ⟨hwf, P.take I.target.toNat, hP.take ?_⟩
    omega

/-- Binary encoding `encDDP` of `DDPInstance`: `n` in framed unary, `adjMatrix` as a framed list
of bit lists, `aMask` and `bMask` as framed bit lists, and `target` in signed binary. -/
@[expose] def encDDP : DDPInstance ↪ List Bool :=
  encOfEquiv
    { toFun := fun I => (I.n, I.adjMatrix, I.aMask, I.bMask, I.target)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (encPair encUnary
      (encPair (encList encBits) (encPair encBits (encPair encBits encIntBin))))

@[simp] theorem encDDP_apply (I : DDPInstance) :
    encDDP I = encPair encUnary
      (encPair (encList encBits) (encPair encBits (encPair encBits encIntBin)))
      (I.n, I.adjMatrix, I.aMask, I.bMask, I.target) := rfl

/-- **Weak Duality and Cardinality Bound**: any valid `k`-family of vertex-disjoint `A`--`B`
paths has cardinality at most `|Y|` for any `A`--`B` vertex separator `Y`, and at most
`min(|A|, |B|, n)` when `A, B ⊆ {0, ..., n - 1}`. -/
theorem weakDuality {n : ℕ} {adj : ℕ → ℕ → Bool} {A B Y : Finset ℕ} {k : ℕ}
    {P : List (List ℕ)} (hP : IsDisjointPathFamily n adj A B k P)
    (hY : IsVertexSeparator n adj A B Y) : k ≤ Y.card := by
  have hex : ∀ i : Fin k, ∃ y : ℕ, y ∈ P[i.val]'(by rw [hP.1]; exact i.isLt) ∧ y ∈ Y := by
    intro i
    have hmem : P[i.val]'(by rw [hP.1]; exact i.isLt) ∈ P := List.getElem_mem _
    exact hY.2 _ (hP.2.1 _ hmem)
  choose f hfP hfY using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := by
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl h
      · exact absurd (Fin.ext h) hne
      · exact Or.inr h
    rcases hlt with h | h
    · have hdisj := List.pairwise_iff_getElem.mp hP.2.2 i.val j.val
        (by rw [hP.1]; exact i.isLt) (by rw [hP.1]; exact j.isLt) h
      exact hdisj (hfP i) (hij ▸ hfP j)
    · have hdisj := List.pairwise_iff_getElem.mp hP.2.2 j.val i.val
        (by rw [hP.1]; exact j.isLt) (by rw [hP.1]; exact i.isLt) h
      exact hdisj (hfP j) (hij ▸ hfP i)
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
    (fun i => f i) (fun i _ => hfY i) (fun i _ j _ h => hinj h)
  simpa using hcard

theorem weakDuality_bounds {n : ℕ} {adj : ℕ → ℕ → Bool} {A B : Finset ℕ} {k : ℕ}
    {P : List (List ℕ)} (hA : ∀ a ∈ A, a < n) (hB : ∀ b ∈ B, b < n)
    (hP : IsDisjointPathFamily n adj A B k P) :
    k ≤ min (min A.card B.card) n := by
  have sepA : IsVertexSeparator n adj A B A := by
    refine ⟨hA, fun p hp => ?_⟩
    obtain ⟨a, haA, hhead⟩ := hp.2.2.2.1
    exact ⟨a, List.mem_of_head? hhead, haA⟩
  have sepB : IsVertexSeparator n adj A B B := by
    refine ⟨hB, fun p hp => ?_⟩
    obtain ⟨b, hbB, hlast⟩ := hp.2.2.2.2.1
    exact ⟨b, List.mem_of_getLast? hlast, hbB⟩
  have sepN : IsVertexSeparator n adj A B (Finset.range n) := by
    refine ⟨fun y hy => Finset.mem_range.mp hy, fun p hp => ?_⟩
    obtain ⟨a, _, hhead⟩ := hp.2.2.2.1
    have ha : a ∈ p := List.mem_of_head? hhead
    exact ⟨a, ha, Finset.mem_range.mpr (hp.2.2.1 a ha)⟩
  have hkA := weakDuality hP sepA
  have hkB := weakDuality hP sepB
  have hkN := weakDuality hP sepN
  rw [Finset.card_range] at hkN
  omega

end PathsAndInstances

/-! ### 2. Vertex-Splitting Network and Flow-Cut Bounds -/

section SplitNetwork

/-- Number of vertices in the vertex-splitting network: `N = 2 * n + 2`. -/
@[expose] def splitSize (n : ℕ) : ℕ := 2 * n + 2

/-- Source vertex `s = 0` of the split network. -/
@[expose] def splitSrc : ℕ := 0

/-- Sink vertex `t = 1` of the split network. -/
@[expose] def splitSnk : ℕ := 1

/-- In-copy `v^in = 2 + v` of vertex `v ∈ V_n`. -/
@[expose] def vIn (v : ℕ) : ℕ := 2 + v

/-- Out-copy `v^out = 2 + n + v` of vertex `v ∈ V_n`. -/
@[expose] def vOut (n v : ℕ) : ℕ := 2 + n + v

theorem splitSize_eq (n : ℕ) : splitSize n = 2 * n + 2 := rfl

theorem vIn_eq (v : ℕ) : vIn v = 2 + v := rfl

theorem vOut_eq (n v : ℕ) : vOut n v = 2 + n + v := rfl

/-- Unit-capacity matrix entry `cap_I(x, y) ∈ {0, 1}` on the split network `N(I)`. -/
@[expose] def splitCap (I : DDPInstance) (x y : ℕ) : Bool :=
  (decide (x = 0) && decide (2 ≤ y) && decide (y < 2 + I.n) && I.inA (y - 2)) ||
  (decide (2 ≤ x) && decide (x < 2 + I.n) && decide (y = x + I.n)) ||
  (decide (2 + I.n ≤ x) && decide (x < 2 * I.n + 2) &&
    decide (2 ≤ y) && decide (y < 2 + I.n) && I.adj (x - (2 + I.n)) (y - 2)) ||
  (decide (2 + I.n ≤ x) && decide (x < 2 * I.n + 2) &&
    decide (y = 1) && I.inB (x - (2 + I.n)))

theorem splitCap_eq_true_iff (I : DDPInstance) (x y : ℕ) :
    splitCap I x y = true ↔
      (∃ a < I.n, I.inA a = true ∧ x = 0 ∧ y = vIn a) ∨
      (∃ v < I.n, x = vIn v ∧ y = vOut I.n v) ∨
      (∃ u < I.n, ∃ v < I.n, I.adj u v = true ∧ x = vOut I.n u ∧ y = vIn v) ∨
      (∃ b < I.n, I.inB b = true ∧ x = vOut I.n b ∧ y = 1) := by
  simp only [splitCap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, vIn, vOut]
  constructor
  · rintro (((⟨⟨⟨rfl, hy2⟩, hyn⟩, hyA⟩ | ⟨⟨hx2, hxn⟩, rfl⟩) |
        ⟨⟨⟨⟨hxn1, hxn2⟩, hy2⟩, hyn⟩, hadj⟩) | ⟨⟨⟨hxn1, hxn2⟩, rfl⟩, hyB⟩)
    · exact Or.inl ⟨y - 2, by omega, hyA, rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨x - 2, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x - (2 + I.n), by omega, y - 2, by omega, hadj,
        by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x - (2 + I.n), by omega, hyB, by omega, rfl⟩))
  · rintro (⟨a, ha, haA, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩ | ⟨u, hu, v, hv, hadj, rfl, rfl⟩ |
        ⟨b, hb, hbB, rfl, rfl⟩)
    · left; left; left; exact ⟨⟨⟨rfl, by omega⟩, by omega⟩, by simpa using haA⟩
    · left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · left; right; refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      simpa [show 2 + I.n + u - (2 + I.n) = u by omega, show 2 + v - 2 = v by omega] using hadj
    · right; refine ⟨⟨⟨by omega, by omega⟩, rfl⟩, ?_⟩
      simpa [show 2 + I.n + b - (2 + I.n) = b by omega] using hbB

theorem splitCap_lt_of_eq_true {I : DDPInstance} {x y : ℕ} (h : splitCap I x y = true) :
    x < splitSize I.n ∧ y < splitSize I.n := by
  rw [splitCap_eq_true_iff] at h
  simp only [splitSize, vIn, vOut] at *
  rcases h with ⟨a, ha, _, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩ |
      ⟨u, hu, v, hv, _, rfl, rfl⟩ | ⟨b, hb, _, rfl, rfl⟩ <;> omega

theorem splitCap_in_src_eq_false (I : DDPInstance) (x : ℕ) : splitCap I x 0 = false := by
  by_contra h
  have h1 : splitCap I x 0 = true := Bool.eq_true_of_not_eq_false h
  rw [splitCap_eq_true_iff] at h1
  simp only [vIn, vOut] at h1
  rcases h1 with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, hy⟩ | ⟨_, _, _, _, _, _, hy⟩ |
      ⟨_, _, _, _, hy⟩ <;> omega

theorem splitCap_out_snk_eq_false (I : DDPInstance) (y : ℕ) : splitCap I 1 y = false := by
  by_contra h
  have h1 : splitCap I 1 y = true := Bool.eq_true_of_not_eq_false h
  rw [splitCap_eq_true_iff] at h1
  simp only [vIn, vOut] at h1
  rcases h1 with ⟨_, _, _, hx, _⟩ | ⟨_, _, hx, _⟩ | ⟨_, _, _, _, _, hx, _⟩ |
      ⟨_, _, _, hx, _⟩ <;> omega

/-- Total inflow into `x` over `0 ≤ u < N` for a Boolean flow indicator `f`. -/
@[expose] def flowInflow (N : ℕ) (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  ∑ u ∈ Finset.range N, if f u x then 1 else 0

/-- Total outflow from `x` over `0 ≤ w < N` for a Boolean flow indicator `f`. -/
@[expose] def flowOutflow (N : ℕ) (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  ∑ w ∈ Finset.range N, if f x w then 1 else 0

/-- Net flow value out of source `s = 0` in `ℤ`. -/
@[expose] def flowVal (I : DDPInstance) (f : ℕ → ℕ → Bool) : ℤ :=
  (flowOutflow (splitSize I.n) f 0 : ℤ) - (flowInflow (splitSize I.n) f 0 : ℤ)

/-- Feasible unit-capacity `s`--`t` flow on the split network `N(I)`. -/
@[expose] def IsUnitSplitFlow (I : DDPInstance) (f : ℕ → ℕ → Bool) : Prop :=
  (∀ x y, f x y = true → splitCap I x y = true) ∧
    ∀ x, x < splitSize I.n → x ≠ 0 → x ≠ 1 →
      flowInflow (splitSize I.n) f x = flowOutflow (splitSize I.n) f x

/-- An `s`--`t` cut `S ⊆ {0, ..., N - 1}` with `0 ∈ S` and `1 ∉ S`. -/
@[expose] def IsSTCut (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < N) ∧ 0 ∈ S ∧ 1 ∉ S

/-- Capacity of an `s`--`t` cut `S` in `N(I)`. -/
@[expose] def cutCap (I : DDPInstance) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ Finset.range (splitSize I.n) \ S, if splitCap I x y then 1 else 0

theorem flowInflow_eq (N : ℕ) (f : ℕ → ℕ → Bool) (x : ℕ) :
    flowInflow N f x = ∑ u ∈ Finset.range N, if f u x then 1 else 0 := rfl

theorem flowOutflow_eq (N : ℕ) (f : ℕ → ℕ → Bool) (x : ℕ) :
    flowOutflow N f x = ∑ w ∈ Finset.range N, if f x w then 1 else 0 := rfl

theorem flowVal_eq (I : DDPInstance) (f : ℕ → ℕ → Bool) :
    flowVal I f =
      (flowOutflow (splitSize I.n) f 0 : ℤ) - (flowInflow (splitSize I.n) f 0 : ℤ) := rfl

theorem cutCap_eq (I : DDPInstance) (S : Finset ℕ) :
    cutCap I S = ∑ x ∈ S, ∑ y ∈ Finset.range (splitSize I.n) \ S, if splitCap I x y then 1 else 0 :=
  rfl

private lemma sum_ite_one_zero_le_one {N : ℕ} {P : ℕ → Bool} {z : ℕ} (hz : z < N)
    (huniq : ∀ u, P u = true → u = z) :
    (∑ u ∈ Finset.range N, if P u then 1 else 0) = if P z then 1 else 0 := by
  have hsingle : ∀ u ∈ Finset.range N, u ≠ z → (if P u then 1 else 0) = 0 := by
    intro u _ huz
    cases hPu : P u with
    | false => rfl
    | true => exact absurd (huniq u hPu) huz
  rw [Finset.sum_eq_single z hsingle (fun hzN => absurd (Finset.mem_range.mpr hz) hzN)]

theorem flow_inflow_src {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f) :
    flowInflow (splitSize I.n) f 0 = 0 := by
  unfold flowInflow
  refine Finset.sum_eq_zero fun u _ => ?_
  cases h : f u 0 with
  | false => rfl
  | true =>
    have hc := hf.1 u 0 h
    rw [splitCap_in_src_eq_false] at hc
    cases hc

theorem flow_outflow_snk {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f) :
    flowOutflow (splitSize I.n) f 1 = 0 := by
  unfold flowOutflow
  refine Finset.sum_eq_zero fun w _ => ?_
  cases h : f 1 w with
  | false => rfl
  | true =>
    have hc := hf.1 1 w h
    rw [splitCap_out_snk_eq_false] at hc
    cases hc

theorem flowVal_eq_sum_src {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f) :
    flowVal I f = ((∑ a ∈ Finset.range I.n, if f 0 (vIn a) then 1 else 0 : ℕ) : ℤ) := by
  rw [flowVal, flow_inflow_src hf, Nat.cast_zero, sub_zero]
  congr 1
  unfold flowOutflow
  have hsub : ∀ y ∈ Finset.range (splitSize I.n),
      (if f 0 y then 1 else 0) =
        if y ∈ (Finset.range I.n).image vIn then (if f 0 y then 1 else 0) else 0 := by
    intro y _
    by_cases hy : y ∈ (Finset.range I.n).image vIn
    · simp [hy]
    · cases hf0y : f 0 y with
      | false => simp [hy]
      | true =>
        have hc := hf.1 0 y hf0y
        rw [splitCap_eq_true_iff] at hc
        simp only [vIn, vOut] at hc
        rcases hc with ⟨a, ha, _, _, rfl⟩ | ⟨_, _, hx, _⟩ |
            ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
        · exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩) hy
        · omega
        · omega
        · omega
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  have hfilt : (Finset.range (splitSize I.n)).filter (· ∈ (Finset.range I.n).image vIn) =
      (Finset.range I.n).image vIn := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, splitSize, vIn]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨a, ha, rfl⟩; exact ⟨by omega, ⟨a, ha, rfl⟩⟩
  rw [hfilt, Finset.sum_image]
  intro a _ b _ hab
  simp only [vIn] at hab
  omega

theorem flowVal_nonneg_and_le {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f) :
    0 ≤ flowVal I f ∧ flowVal I f ≤ I.srcSet.card ∧ I.srcSet.card ≤ I.n := by
  have hv := flowVal_eq_sum_src hf
  have hleA : (∑ a ∈ Finset.range I.n, if f 0 (vIn a) then 1 else 0) ≤ I.srcSet.card := by
    have hsplit : ∀ a ∈ Finset.range I.n,
        (if f 0 (vIn a) then 1 else 0) ≤ if a ∈ I.srcSet then 1 else 0 := by
      intro a ha
      split_ifs with h1 h2
      · exact le_rfl
      · have hc := hf.1 0 (vIn a) h1
        rw [splitCap_eq_true_iff] at hc
        simp only [vIn, vOut] at hc
        rcases hc with ⟨a', ha', ha'A, _, hy⟩ | ⟨_, _, hx, _⟩ |
            ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
        · have : a = a' := by omega
          subst this
          exact absurd (I.mem_srcSet.mpr ha'A) h2
        · omega
        · omega
        · omega
      · exact Nat.zero_le _
      · exact le_rfl
    calc (∑ a ∈ Finset.range I.n, if f 0 (vIn a) then 1 else 0)
        ≤ ∑ a ∈ Finset.range I.n, if a ∈ I.srcSet then 1 else 0 :=
          Finset.sum_le_sum hsplit
      _ = ((Finset.range I.n).filter (· ∈ I.srcSet)).card := (Finset.card_filter _ _).symm
      _ ≤ I.srcSet.card := Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2
  have hAn : I.srcSet.card ≤ I.n := by
    calc I.srcSet.card ≤ (Finset.range I.n).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = I.n := Finset.card_range I.n
  refine ⟨by rw [hv]; exact Int.natCast_nonneg _, ?_, hAn⟩
  rw [hv]
  exact Int.ofNat_le.mpr hleA

theorem flow_degree_vIn_vOut {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f)
    {v : ℕ} (hv : v < I.n) :
    flowInflow (splitSize I.n) f (vIn v) =
        (if f (vIn v) (vOut I.n v) then 1 else 0) ∧
      flowOutflow (splitSize I.n) f (vIn v) =
        (if f (vIn v) (vOut I.n v) then 1 else 0) ∧
      flowInflow (splitSize I.n) f (vOut I.n v) =
        (if f (vIn v) (vOut I.n v) then 1 else 0) ∧
      flowOutflow (splitSize I.n) f (vOut I.n v) =
        (if f (vIn v) (vOut I.n v) then 1 else 0) := by
  have hout_in : flowOutflow (splitSize I.n) f (vIn v) =
      if f (vIn v) (vOut I.n v) then 1 else 0 := by
    refine sum_ite_one_zero_le_one (z := vOut I.n v) (by simp [splitSize, vOut]; omega) ?_
    intro w hfw
    have hc := hf.1 (vIn v) w hfw
    rw [splitCap_eq_true_iff] at hc
    simp only [vIn, vOut] at *
    rcases hc with ⟨_, _, _, hx, _⟩ | ⟨v', _, hx, hy⟩ |
        ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ <;> omega
  have hin_out : flowInflow (splitSize I.n) f (vOut I.n v) =
      if f (vIn v) (vOut I.n v) then 1 else 0 := by
    refine sum_ite_one_zero_le_one (z := vIn v) (by simp [splitSize, vIn]; omega) ?_
    intro u hfu
    have hc := hf.1 u (vOut I.n v) hfu
    rw [splitCap_eq_true_iff] at hc
    simp only [vIn, vOut] at *
    rcases hc with ⟨_, _, _, _, hy⟩ | ⟨v', _, hx, hy⟩ |
        ⟨_, _, _, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> omega
  have hcons_in : flowInflow (splitSize I.n) f (vIn v) =
      flowOutflow (splitSize I.n) f (vIn v) :=
    hf.2 (vIn v) (by simp [splitSize, vIn]; omega) (by simp [vIn]) (by simp [vIn]; omega)
  have hcons_out : flowInflow (splitSize I.n) f (vOut I.n v) =
      flowOutflow (splitSize I.n) f (vOut I.n v) :=
    hf.2 (vOut I.n v) (by simp [splitSize, vOut]; omega) (by simp [vOut]) (by simp [vOut]; omega)
  exact ⟨hcons_in.trans hout_in, hout_in, hin_out, hcons_out.symm.trans hin_out⟩

theorem flow_cut_duality {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f)
    {S : Finset ℕ} (hS : IsSTCut (splitSize I.n) S) :
    flowVal I f =
      (∑ x ∈ S, ∑ y ∈ Finset.range (splitSize I.n) \ S, (if f x y then (1 : ℤ) else 0)) -
      (∑ x ∈ Finset.range (splitSize I.n) \ S, ∑ y ∈ S, (if f x y then (1 : ℤ) else 0)) ∧
      flowVal I f ≤ cutCap I S ∧
      (flowVal I f = cutCap I S ↔
        (∀ x ∈ S, ∀ y ∈ Finset.range (splitSize I.n) \ S, f x y = splitCap I x y) ∧
        (∀ x ∈ Finset.range (splitSize I.n) \ S, ∀ y ∈ S, f x y = false)) := by
  set N := splitSize I.n
  set V := Finset.range N
  have hSV : S ⊆ V := fun x hx => Finset.mem_range.mpr (hS.1 x hx)
  have hsum_cut : flowVal I f =
      (∑ x ∈ S, ∑ y ∈ V \ S, (if f x y then (1 : ℤ) else 0)) -
      (∑ x ∈ V \ S, ∑ y ∈ S, (if f x y then (1 : ℤ) else 0)) := by
    have hbal : (∑ x ∈ S, ((flowOutflow N f x : ℤ) - (flowInflow N f x : ℤ))) = flowVal I f := by
      have h0 : ∀ x ∈ S, x ≠ 0 →
          (flowOutflow N f x : ℤ) - (flowInflow N f x : ℤ) = 0 := by
        intro x hx hx0
        have hx1 : x ≠ 1 := fun h => hS.2.2 (h ▸ hx)
        have hcons := hf.2 x (hS.1 x hx) hx0 hx1
        change flowInflow N f x = flowOutflow N f x at hcons
        omega
      rw [Finset.sum_eq_single 0 (fun x hx hx0 => h0 x hx hx0) (fun h => absurd hS.2.1 h)]
      rfl
    rw [← hbal]
    have hsplit_out : ∀ x ∈ S, (flowOutflow N f x : ℤ) =
        (∑ y ∈ S, if f x y then (1 : ℤ) else 0) +
        (∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) := by
      intro x _
      unfold flowOutflow
      push_cast
      rw [← Finset.sum_sdiff hSV, add_comm]
    have hsplit_in : ∀ x ∈ S, (flowInflow N f x : ℤ) =
        (∑ u ∈ S, if f u x then (1 : ℤ) else 0) +
        (∑ u ∈ V \ S, if f u x then (1 : ℤ) else 0) := by
      intro x _
      unfold flowInflow
      push_cast
      rw [← Finset.sum_sdiff hSV, add_comm]
    calc (∑ x ∈ S, ((flowOutflow N f x : ℤ) - (flowInflow N f x : ℤ)))
        = (∑ x ∈ S, (flowOutflow N f x : ℤ)) - ∑ x ∈ S, (flowInflow N f x : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = ((∑ x ∈ S, ∑ y ∈ S, if f x y then (1 : ℤ) else 0) +
            ∑ x ∈ S, ∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) -
          ((∑ x ∈ S, ∑ u ∈ S, if f u x then (1 : ℤ) else 0) +
            ∑ x ∈ S, ∑ u ∈ V \ S, if f u x then (1 : ℤ) else 0) := by
          rw [Finset.sum_congr rfl hsplit_out, Finset.sum_congr rfl hsplit_in,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ x ∈ S, ∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) -
            ∑ x ∈ V \ S, ∑ y ∈ S, if f x y then (1 : ℤ) else 0 := by
          have hswap1 : (∑ x ∈ S, ∑ u ∈ S, if f u x then (1 : ℤ) else 0) =
              ∑ u ∈ S, ∑ x ∈ S, if f u x then (1 : ℤ) else 0 := Finset.sum_comm
          have hswap2 : (∑ x ∈ S, ∑ u ∈ V \ S, if f u x then (1 : ℤ) else 0) =
              ∑ u ∈ V \ S, ∑ x ∈ S, if f u x then (1 : ℤ) else 0 := Finset.sum_comm
          rw [hswap1, hswap2]
          ring
  have hcell_le : ∀ x y, (if f x y then (1 : ℤ) else 0) ≤
      if splitCap I x y then (1 : ℤ) else 0 := by
    intro x y
    cases hxy : f x y with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    | true => simp [hf.1 x y hxy]
  have hfwd_le : (∑ x ∈ S, ∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) ≤ (cutCap I S : ℤ) := by
    unfold cutCap
    push_cast
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hcell_le x y
  have hbwd_nonneg : 0 ≤ ∑ x ∈ V \ S, ∑ y ∈ S, if f x y then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> omega
  have hle : flowVal I f ≤ cutCap I S := by
    rw [hsum_cut]
    linarith
  refine ⟨hsum_cut, hle, ?_⟩
  constructor
  · intro heq
    rw [hsum_cut] at heq
    have hfwd_eq : (∑ x ∈ S, ∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) = (cutCap I S : ℤ) := by
      linarith
    have hbwd_eq : (∑ x ∈ V \ S, ∑ y ∈ S, if f x y then (1 : ℤ) else 0) = 0 := by linarith
    constructor
    · intro x hx y hy
      have hterm : (if f x y then (1 : ℤ) else 0) = if splitCap I x y then (1 : ℤ) else 0 := by
        have hle_row : ∀ x' ∈ S,
            (∑ y' ∈ V \ S, if f x' y' then (1 : ℤ) else 0) ≤
              ∑ y' ∈ V \ S, if splitCap I x' y' then (1 : ℤ) else 0 :=
          fun x' _ => Finset.sum_le_sum fun y' _ => hcell_le x' y'
        have hcap_cast : (cutCap I S : ℤ) =
            ∑ x' ∈ S, ∑ y' ∈ V \ S, if splitCap I x' y' then (1 : ℤ) else 0 := by
          unfold cutCap; push_cast; rfl
        rw [hcap_cast] at hfwd_eq
        have hrow := (Finset.sum_eq_sum_iff_of_le hle_row).mp hfwd_eq x hx
        exact (Finset.sum_eq_sum_iff_of_le fun y' _ => hcell_le x y').mp hrow y hy
      cases hfxy : f x y <;> cases hcxy : splitCap I x y <;> simp_all
    · intro x hx y hy
      have hrow : (∑ y' ∈ S, if f x y' then (1 : ℤ) else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> omega).mp hbwd_eq x hx
      have hcell : (if f x y then (1 : ℤ) else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> omega).mp hrow y hy
      cases hfxy : f x y <;> simp_all
  · rintro ⟨hfwd, hbwd⟩
    rw [hsum_cut]
    have h1 : (∑ x ∈ S, ∑ y ∈ V \ S, if f x y then (1 : ℤ) else 0) = (cutCap I S : ℤ) := by
      unfold cutCap; push_cast
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        rw [hfwd x hx y hy]
    have h2 : (∑ x ∈ V \ S, ∑ y ∈ S, if f x y then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by simp [hbwd x hx y hy]
    linarith

end SplitNetwork

end PaperLib.Computability.DirectedDisjointPaths
