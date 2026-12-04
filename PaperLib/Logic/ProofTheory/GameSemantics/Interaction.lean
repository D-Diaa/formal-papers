module

import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Interaction Sequences, View Partitions, and Definite Segment Nests

This module (`PaperLib.Logic.ProofTheory.GameSemantics.Interaction`) formalizes Coquand's
combinatorial theory of interaction sequences arising from game semantics of classical arithmetic
and backtracking dialogues, together with the parity invariants, finite segment partitions, the
no-return property, the nest structure of definite segments, and well-foundedness / infinite view
partitions.

An interaction sequence consists of a pointer map $\varphi : \mathbb{N} \to \mathbb{N}$ and views
$V(n) \subseteq [0, n)$ satisfying $V(1) = \{0\}$, $\varphi(n) \in V(n)$ for $n > 0$, and the
inductive recurrence $V(n + 1) = \{n\} \cup V(\varphi(n))$ for $n > 0$, normalized by
$\varphi(0) = 0$. Each move $k$ determines a closed segment $S(k) = [\varphi(k), k]$; at every
finite stage $n$, the segments $\{S(k) \mid k \in V(n)\}$ partition $[0, n)$ in strictly descending
pointer-linked order. A move $k$ (and its segment $S(k)$) is *definite* if $k$ is never answered
by any positive stage ($\forall n > 0,\ \varphi(n) \neq k$). By the no-return lemma, distinct
definite segments are either disjoint or strictly nested (`definite_nest`).

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.GameSemantics.InteractionSeq`: interaction sequence $(V, \varphi)$ with view subsets,
  pointer validity, and view recurrence; `PaperLib.GameSemantics.viewOfPtr` and
  `PaperLib.GameSemantics.InteractionSeq.ofPtr` reconstruct $(V, \varphi)$ from a valid pointer
  map.
- `PaperLib.GameSemantics.InteractionSeq.seg`, `PaperLib.GameSemantics.InteractionSeq.viewChain`:
  closed segments $[\varphi(k), k]$ and strictly descending pointer-linked view chains.
- `PaperLib.GameSemantics.InteractionSeq.IsDefinite`: definite moves not answered by any positive
  stage.
- `PaperLib.GameSemantics.InteractionSeq.IsWellFounded`,
  `PaperLib.GameSemantics.InteractionSeq.IsPartition`: well-founded interaction sequences and
  infinite view partitions of $\mathbb{N}$.
- `PaperLib.GameSemantics.InteractionSeq.predSeq`,
  `PaperLib.GameSemantics.InteractionSeq.alternatingZero`: canonical non-well-founded (with two
  distinct infinite partitions) and well-founded examples.

## Main results

- `PaperLib.GameSemantics.InteractionSeq.view_eq_viewOfPtr`: uniqueness of views from pointers.
- `PaperLib.GameSemantics.InteractionSeq.mem_view_parity`,
  `PaperLib.GameSemantics.InteractionSeq.ptr_parity_ne`,
  `PaperLib.GameSemantics.InteractionSeq.mem_view_same_parity`: parity alternation of views and
  pointers.
- `PaperLib.GameSemantics.InteractionSeq.biUnion_seg_view`,
  `PaperLib.GameSemantics.InteractionSeq.pairwiseDisjoint_seg_view`,
  `PaperLib.GameSemantics.InteractionSeq.view_eq_of_prefix_partition`: finite segment partitions of
  $[0, n)$ indexed by the descending view chain.
- `PaperLib.GameSemantics.InteractionSeq.not_mem_view_Ico_of_forall_ptr_ne`,
  `PaperLib.GameSemantics.InteractionSeq.definite_nest`,
  `PaperLib.GameSemantics.InteractionSeq.definite_nest_Ioo`: the no-return lemma and the nest
  lemma for definite segments.
- `PaperLib.GameSemantics.InteractionSeq.isWellFounded_iff_no_infinite_chain`,
  `PaperLib.GameSemantics.InteractionSeq.isPartition_iff`,
  `PaperLib.GameSemantics.InteractionSeq.IsPartition.same_parity`,
  `PaperLib.GameSemantics.InteractionSeq.IsPartition.view_succ_eq`: well-foundedness and infinite
  view partition characterizations.

## References

- T. Coquand, *A semantics of evidence for classical arithmetic*, Journal of Symbolic Logic
  (1995), DOI: `10.2307/2275524`.
- A. Blass, *A game semantics for linear logic*, Annals of Pure and Applied Logic 56 (1992),
  no. 1–3, 183–220, DOI: `10.1016/0168-0072(92)90073-9`.
- J. D. Laird, *A game semantics of names and pointers*, Annals of Pure and Applied Logic
  (2007), DOI: `10.1016/j.apal.2007.10.006`.
-/

public section

namespace PaperLib.GameSemantics

/-! ### Interaction sequences and pointer reconstruction -/

/-- An interaction sequence `(V, φ)` on `ℕ`, consisting of a view `V n ⊆ [0, n)` at each stage `n`
and a pointer map `φ : ℕ → ℕ` with `φ 0 = 0`, `φ n ∈ V n` for `n > 0`, `V 1 = {0}`, and the
inductive recurrence `V (n + 1) = {n} ∪ V (φ n)` for `n > 0`. -/
@[ext]
structure InteractionSeq where
  /-- The view `V n ⊆ [0, n)` at stage `n`. -/
  view : ℕ → Set ℕ
  /-- The pointer `φ n ∈ V n` (for `n > 0`) recording which earlier move stage `n` answers. -/
  ptr : ℕ → ℕ
  /-- Normalization `ptr 0 = 0`. -/
  ptr_zero : ptr 0 = 0
  /-- `V n ⊆ [0, n)` for all `n`. -/
  view_subset : ∀ n k, k ∈ view n → k < n
  /-- `φ n ∈ V n` for all `n > 0`. -/
  ptr_mem_view : ∀ n, 0 < n → ptr n ∈ view n
  /-- Base condition `V 1 = {0}`. -/
  view_one : view 1 = {0}
  /-- Inductive recurrence `V (n + 1) = {n} ∪ V (φ n)` for all `n > 0`. -/
  view_succ : ∀ n, 0 < n → view (n + 1) = insert n (view (ptr n))

attribute [simp, grind =] InteractionSeq.ptr_zero InteractionSeq.view_one

/-- Total recursive view construction `viewOfPtr φ n` from an arbitrary map `φ : ℕ → ℕ`. Whenever
`φ n < n`, it satisfies `viewOfPtr φ (n + 1) = insert n (viewOfPtr φ (φ n))`, and otherwise
`viewOfPtr φ (n + 1) = {n}` (so `viewOfPtr φ 1 = {0}` unconditionally). -/
def viewOfPtr (φ : ℕ → ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => if _h : φ n < n then insert n (viewOfPtr φ (φ n)) else {n}
termination_by n => n

@[simp, grind =]
theorem viewOfPtr_zero (φ : ℕ → ℕ) : viewOfPtr φ 0 = ∅ := by
  rw [viewOfPtr]

@[simp, grind =]
theorem viewOfPtr_one (φ : ℕ → ℕ) : viewOfPtr φ 1 = {0} := by
  rw [viewOfPtr]
  simp

/-- Inductive recurrence of `viewOfPtr` when `φ n < n`. -/
theorem viewOfPtr_succ_of_lt {φ : ℕ → ℕ} {n : ℕ} (h : φ n < n) :
    viewOfPtr φ (n + 1) = insert n (viewOfPtr φ (φ n)) := by
  rw [viewOfPtr]
  simp [h]

@[simp]
theorem self_mem_viewOfPtr_succ (φ : ℕ → ℕ) (n : ℕ) : n ∈ viewOfPtr φ (n + 1) := by
  rw [viewOfPtr]
  split_ifs <;> simp

/-- Every element of `viewOfPtr φ n` is strictly less than `n`. -/
theorem viewOfPtr_subset (φ : ℕ → ℕ) (n k : ℕ) (hk : k ∈ viewOfPtr φ n) : k < n := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => simp at hk
    | succ m =>
      rw [viewOfPtr] at hk
      split_ifs at hk with h
      · rcases Set.mem_insert_iff.mp hk with rfl | hmem
        · exact Nat.lt_succ_self k
        · exact Nat.lt_trans (ih (φ m) (Nat.lt_succ_of_lt h) k hmem) (Nat.lt_succ_of_lt h)
      · rw [Set.mem_singleton_iff] at hk
        omega

namespace InteractionSeq

/-- Construct an `InteractionSeq` from a pointer function `φ : ℕ → ℕ` satisfying `φ 0 = 0`,
`φ n < n`, and `φ n ∈ viewOfPtr φ n` for all `n > 0`. -/
def ofPtr (φ : ℕ → ℕ) (h0 : φ 0 = 0) (hlt : ∀ n, 0 < n → φ n < n)
    (hmem : ∀ n, 0 < n → φ n ∈ viewOfPtr φ n) : InteractionSeq where
  view := viewOfPtr φ
  ptr := φ
  ptr_zero := h0
  view_subset := viewOfPtr_subset φ
  ptr_mem_view := hmem
  view_one := viewOfPtr_one φ
  view_succ _ hn := viewOfPtr_succ_of_lt (hlt _ hn)

@[simp, grind =]
theorem ofPtr_view (φ : ℕ → ℕ) (h0 : φ 0 = 0) (hlt : ∀ n, 0 < n → φ n < n)
    (hmem : ∀ n, 0 < n → φ n ∈ viewOfPtr φ n) :
    (ofPtr φ h0 hlt hmem).view = viewOfPtr φ := by rfl

@[simp, grind =]
theorem ofPtr_ptr (φ : ℕ → ℕ) (h0 : φ 0 = 0) (hlt : ∀ n, 0 < n → φ n < n)
    (hmem : ∀ n, 0 < n → φ n ∈ viewOfPtr φ n) :
    (ofPtr φ h0 hlt hmem).ptr = φ := by rfl

section BasicAPI

variable (I : InteractionSeq)

@[simp, grind =]
theorem view_zero : I.view 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ Nat.not_lt_zero k (I.view_subset 0 k hk)

@[simp, grind =]
theorem ptr_one : I.ptr 1 = 0 := by
  have h := I.ptr_mem_view 1 Nat.one_pos
  rwa [I.view_one, Set.mem_singleton_iff] at h

/-- For every positive stage `n`, the pointer `I.ptr n` is strictly less than `n`. -/
theorem ptr_lt {n : ℕ} (hn : 0 < n) : I.ptr n < n :=
  I.view_subset n (I.ptr n) (I.ptr_mem_view n hn)

/-- For every stage `n`, `I.ptr n ≤ n`. -/
theorem ptr_le (n : ℕ) : I.ptr n ≤ n := by
  cases n with
  | zero => simp
  | succ m => exact le_of_lt (I.ptr_lt (Nat.succ_pos m))

@[simp, grind =]
theorem mem_view_succ_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    k ∈ I.view (n + 1) ↔ k = n ∨ k ∈ I.view (I.ptr n) := by
  rw [I.view_succ n hn, Set.mem_insert_iff]

@[simp]
theorem self_mem_view_succ (n : ℕ) : n ∈ I.view (n + 1) := by
  cases n with
  | zero => simp
  | succ m => exact (I.mem_view_succ_iff (Nat.succ_pos m) (m + 1)).mpr (Or.inl rfl)

@[simp, grind =]
theorem view_two : I.view 2 = {1} := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, I.view_succ 1 Nat.one_pos, I.ptr_one, I.view_zero]
  simp

@[simp, grind =]
theorem ptr_two : I.ptr 2 = 1 := by
  have h := I.ptr_mem_view 2 (by decide)
  rwa [I.view_two, Set.mem_singleton_iff] at h

/-- If a positive stage `n` points to `0`, then stage `n + 1` must point to `n`. -/
theorem ptr_succ_of_ptr_eq_zero {n : ℕ} (hn : 0 < n) (h : I.ptr n = 0) :
    I.ptr (n + 1) = n := by
  have hmem := I.ptr_mem_view (n + 1) (Nat.succ_pos n)
  rw [I.view_succ n hn, h, I.view_zero] at hmem
  simpa using hmem

/-- Every view `I.view n` is finite (being a subset of `Set.Iio n`). -/
theorem finite_view (n : ℕ) : (I.view n).Finite :=
  (Set.finite_lt_nat n).subset fun k hk ↦ I.view_subset n k hk

/-- The view function of an interaction sequence agrees with `viewOfPtr I.ptr`. -/
theorem view_eq_viewOfPtr (n : ℕ) : I.view n = viewOfPtr I.ptr n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ p =>
        have hlt : I.ptr (p + 1) < p + 1 := I.ptr_lt (Nat.succ_pos p)
        rw [I.view_succ (p + 1) (Nat.succ_pos p), viewOfPtr_succ_of_lt hlt,
          ih (I.ptr (p + 1)) (Nat.lt_succ_of_lt hlt)]

/-! ### Parity invariants -/

/-- Every move in `I.view n` has parity opposite to `n`. -/
theorem mem_view_parity {n k : ℕ} (hk : k ∈ I.view n) : k % 2 ≠ n % 2 := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => simp at hk
    | succ m =>
      cases m with
      | zero =>
        rw [I.view_one, Set.mem_singleton_iff] at hk
        omega
      | succ p =>
        rw [I.mem_view_succ_iff (Nat.succ_pos p)] at hk
        rcases hk with rfl | hmem
        · omega
        · have h1 := ih (I.ptr (p + 1))
            (Nat.lt_succ_of_lt (I.ptr_lt (Nat.succ_pos p))) hmem
          have h2 := ih (p + 1) (Nat.lt_succ_self (p + 1))
            (I.ptr_mem_view (p + 1) (Nat.succ_pos p))
          omega

/-- For every positive stage `n`, the pointer `I.ptr n` has parity opposite to `n`. -/
theorem ptr_parity_ne {n : ℕ} (hn : 0 < n) : I.ptr n % 2 ≠ n % 2 :=
  I.mem_view_parity (I.ptr_mem_view n hn)

/-- Any two moves in the same view `I.view n` have the same parity. -/
theorem mem_view_same_parity {n a b : ℕ} (ha : a ∈ I.view n) (hb : b ∈ I.view n) :
    a % 2 = b % 2 := by
  have h1 := I.mem_view_parity ha
  have h2 := I.mem_view_parity hb
  omega

/-! ### Segments and finite partitions of `[0, n)` -/

/-- The closed segment `S(k) = [φ(k), k]` associated to move `k` in `I`. -/
def seg (k : ℕ) : Set ℕ := Set.Icc (I.ptr k) k

/-- Definitional expansion of `InteractionSeq.seg`. -/
theorem seg_def (k : ℕ) : I.seg k = Set.Icc (I.ptr k) k := by rfl

@[simp, grind =]
theorem seg_zero : I.seg 0 = {0} := by
  simp [seg_def]

@[simp, grind =]
theorem mem_seg_iff (k x : ℕ) : x ∈ I.seg k ↔ I.ptr k ≤ x ∧ x ≤ k := by rfl

/-- Every move `k` belongs to its own segment `I.seg k`. -/
theorem self_mem_seg (k : ℕ) : k ∈ I.seg k :=
  ⟨I.ptr_le k, le_rfl⟩

/-- The pointer `I.ptr k` belongs to the segment `I.seg k`. -/
theorem ptr_mem_seg (k : ℕ) : I.ptr k ∈ I.seg k :=
  ⟨le_rfl, I.ptr_le k⟩

/-- Every segment `I.seg k` is nonempty (it contains `k`). -/
theorem nonempty_seg (k : ℕ) : (I.seg k).Nonempty :=
  ⟨k, I.self_mem_seg k⟩

end BasicAPI

/-- The view at stage `n` enumerated as a strictly descending pointer-linked list:
`viewChain 0 = []` and `viewChain (n + 1) = n :: viewChain (I.ptr n)`. -/
def viewChain (I : InteractionSeq) : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: I.viewChain (I.ptr n)
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (I.ptr_le n)

section PartitionAndNest

variable (I : InteractionSeq)

@[simp, grind =]
theorem viewChain_zero : I.viewChain 0 = [] := by
  rw [viewChain]

@[simp, grind =]
theorem viewChain_succ (n : ℕ) : I.viewChain (n + 1) = n :: I.viewChain (I.ptr n) := by
  rw [viewChain]

/-- The view chain at stage `1` is `[0]`. -/
@[grind =]
theorem viewChain_one : I.viewChain 1 = [0] := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, I.viewChain_succ, I.ptr_zero, I.viewChain_zero]

/-- The view chain at stage `n` is nonempty whenever `0 < n`. -/
theorem viewChain_ne_nil {n : ℕ} (hn : 0 < n) : I.viewChain n ≠ [] := by
  cases n with
  | zero => omega
  | succ m => simp

@[simp, grind =]
theorem mem_viewChain_iff (n k : ℕ) : k ∈ I.viewChain n ↔ k ∈ I.view n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ p =>
        rw [I.viewChain_succ, List.mem_cons, I.mem_view_succ_iff (Nat.succ_pos p),
          ih (I.ptr (p + 1)) (Nat.lt_succ_of_lt (I.ptr_lt (Nat.succ_pos p)))]

/-- The view chain `I.viewChain n` is strictly decreasing. -/
theorem viewChain_pairwise_gt (n : ℕ) : (I.viewChain n).Pairwise (· > ·) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [I.viewChain_succ, List.pairwise_cons]
      refine ⟨fun k hk ↦ ?_, ih (I.ptr m) (Nat.lt_succ_of_le (I.ptr_le m))⟩
      rw [I.mem_viewChain_iff] at hk
      exact Nat.lt_of_lt_of_le (I.view_subset (I.ptr m) k hk) (I.ptr_le m)

/-- The view chain `I.viewChain n` has no duplicate elements. -/
theorem viewChain_nodup (n : ℕ) : (I.viewChain n).Nodup :=
  (I.viewChain_pairwise_gt n).imp fun h ↦ ne_of_gt h

/-- For `n > 0`, the head of `I.viewChain n` is `n - 1`. -/
theorem viewChain_head {n : ℕ} (hn : 0 < n) : (I.viewChain n).head? = some (n - 1) := by
  cases n with
  | zero => omega
  | succ m => simp

/-- Consecutive elements `a, b` of `I.viewChain n` satisfy the pointer adjacency `I.ptr a = b + 1`.
-/
theorem viewChain_chain_rel (n : ℕ) : (I.viewChain n).IsChain (fun a b ↦ I.ptr a = b + 1) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [I.viewChain_succ]
      cases hptr : I.ptr m with
      | zero => simp
      | succ p =>
        have hlt : p + 1 < m + 1 := by
          rw [← hptr]
          exact Nat.lt_succ_of_le (I.ptr_le m)
        have htail := ih (p + 1) hlt
        rw [I.viewChain_succ] at htail ⊢
        exact List.IsChain.cons_cons hptr htail

/-- The last element of a nonempty view chain `I.viewChain n` points to `0`. -/
theorem viewChain_getLast_ptr_zero {n : ℕ} (h : I.viewChain n ≠ []) :
    I.ptr ((I.viewChain n).getLast h) = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact absurd I.viewChain_zero h
    | succ m =>
      cases hptr : I.ptr m with
      | zero =>
        simp [hptr]
      | succ p =>
        have hlt : p + 1 < m + 1 := by
          rw [← hptr]
          exact Nat.lt_succ_of_le (I.ptr_le m)
        have hne : I.viewChain (p + 1) ≠ [] := I.viewChain_ne_nil (Nat.succ_pos p)
        have hlast : (I.viewChain (m + 1)).getLast h = (I.viewChain (p + 1)).getLast hne := by
          simp [hptr]
        rw [hlast]
        exact ih (p + 1) hlt hne

/-- The segments indexed by `I.view n` cover `[0, n)`. -/
theorem biUnion_seg_view (n : ℕ) : (⋃ k ∈ I.view n, I.seg k) = Set.Iio n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero =>
      ext x
      simp
    | succ m =>
      cases m with
      | zero =>
        ext x
        simp only [I.view_one, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
          I.seg_zero, Set.mem_Iio]
        omega
      | succ p =>
        have hlt : I.ptr (p + 1) < p + 1 := I.ptr_lt (Nat.succ_pos p)
        rw [I.view_succ (p + 1) (Nat.succ_pos p), Set.biUnion_insert,
          ih (I.ptr (p + 1)) (Nat.lt_succ_of_lt hlt)]
        ext x
        simp only [Set.mem_union, I.mem_seg_iff, Set.mem_Iio]
        omega

/-- The segments indexed by `I.view n` are pairwise disjoint. -/
theorem pairwiseDisjoint_seg_view (n : ℕ) : (I.view n).PairwiseDisjoint I.seg := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        rw [I.view_one]
        exact Set.pairwiseDisjoint_singleton 0 I.seg
      | succ p =>
        have hlt : I.ptr (p + 1) < p + 1 := I.ptr_lt (Nat.succ_pos p)
        rw [I.view_succ (p + 1) (Nat.succ_pos p)]
        refine (ih (I.ptr (p + 1)) (Nat.lt_succ_of_lt hlt)).insert fun k hk _ ↦ ?_
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have hklt : k < I.ptr (p + 1) := I.view_subset (I.ptr (p + 1)) k hk
        simp only [I.mem_seg_iff] at hx1 hx2
        omega

private theorem eq_viewChain_of_chain (R : List ℕ) (hR : R ≠ []) {m : ℕ}
    (hchain : R.IsChain (fun a b ↦ I.ptr a = b + 1))
    (hhead : R.head hR = m) (hlast : I.ptr (R.getLast hR) = 0) :
    R = I.viewChain (m + 1) := by
  induction R generalizing m with
  | nil => exact absurd rfl hR
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.head_cons] at hhead
      simp only [List.getLast_singleton] at hlast
      subst hhead
      simp [hlast]
    | cons b u =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases hchain with
      | cons_cons hab htail_chain =>
        have htail_last : I.ptr ((b :: u).getLast (List.cons_ne_nil b u)) = 0 := by
          simpa [List.getLast_cons (List.cons_ne_nil b u)] using hlast
        have hrec := ih (List.cons_ne_nil b u) htail_chain (List.head_cons) htail_last
        rw [I.viewChain_succ, hab, hrec]

/-- Uniqueness of a pointer-linked finite partition prefix: any nonempty list `L` with
`L.IsChain (fun a b ↦ I.ptr b = a + 1)`, `I.ptr (L.head hL) = 0`, and `L.getLast hL = n - 1`
(for `n > 0`) equals `(I.viewChain n).reverse`. -/
theorem view_eq_of_prefix_partition {L : List ℕ} (hL : L ≠ []) {n : ℕ} (hn : 0 < n)
    (hchain : L.IsChain (fun a b ↦ I.ptr b = a + 1))
    (hhead : I.ptr (L.head hL) = 0) (hlast : L.getLast hL = n - 1) :
    L = (I.viewChain n).reverse := by
  have hrev_ne : L.reverse ≠ [] := by simpa using hL
  have hrev_chain : L.reverse.IsChain (fun a b ↦ I.ptr a = b + 1) :=
    List.isChain_reverse.mpr hchain
  have hrev_head : L.reverse.head hrev_ne = n - 1 := by
    rw [List.head_reverse]
    exact hlast
  have hrev_last : I.ptr (L.reverse.getLast hrev_ne) = 0 := by
    rw [List.getLast_reverse]
    exact hhead
  have hrev_eq := I.eq_viewChain_of_chain L.reverse hrev_ne hrev_chain hrev_head hrev_last
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn'] at hrev_eq
  calc
    L = L.reverse.reverse := (List.reverse_reverse L).symm
    _ = (I.viewChain n).reverse := congrArg List.reverse hrev_eq

/-! ### Definite segments, no-return lemma, and definite segment nests -/

/-- A move `k` (and its segment `I.seg k`) is *definite* if no positive stage points to `k`. -/
@[expose] def IsDefinite (k : ℕ) : Prop := ∀ n, 0 < n → I.ptr n ≠ k

/-- Unfolding characterization of `InteractionSeq.IsDefinite`. -/
theorem isDefinite_iff (k : ℕ) : I.IsDefinite k ↔ ∀ n, 0 < n → I.ptr n ≠ k := Iff.rfl

/-- Move `0` is never definite since `I.ptr 1 = 0`. -/
theorem not_isDefinite_zero : ¬ I.IsDefinite 0 :=
  fun h ↦ h 1 Nat.one_pos I.ptr_one

/-- Every definite move is strictly positive. -/
theorem IsDefinite.pos {I : InteractionSeq} {k : ℕ} (hk : I.IsDefinite k) : 0 < k :=
  Nat.pos_of_ne_zero fun h ↦ I.not_isDefinite_zero (h ▸ hk)

/-- A definite move cannot point to `0` (otherwise `k + 1` would point to `k`). -/
theorem IsDefinite.ptr_ne_zero {I : InteractionSeq} {k : ℕ} (hk : I.IsDefinite k) :
    I.ptr k ≠ 0 :=
  fun h ↦ hk (k + 1) (Nat.succ_pos k) (I.ptr_succ_of_ptr_eq_zero hk.pos h)

/-- Every definite move has a strictly positive pointer. -/
theorem IsDefinite.ptr_pos {I : InteractionSeq} {k : ℕ} (hk : I.IsDefinite k) :
    0 < I.ptr k :=
  Nat.pos_of_ne_zero hk.ptr_ne_zero

/-- **No-Return Lemma**: if `0 < x` and no stage strictly between `x` and `n` points to `x`, then
every stage `m ∈ (x, n]` has a view disjoint from `[I.ptr x, x)`. -/
theorem not_mem_view_Ico_of_forall_ptr_ne {x n : ℕ} (hx : 0 < x)
    (hno : ∀ t, x < t → t < n → I.ptr t ≠ x) :
    ∀ m, x < m → m ≤ n → Disjoint (I.view m) (Set.Ico (I.ptr x) x) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hxm hmn
    cases m with
    | zero => omega
    | succ t =>
      rw [Set.disjoint_left]
      intro k hk hIco
      have htpos : 0 < t := by omega
      rw [I.mem_view_succ_iff htpos] at hk
      rcases hk with rfl | hkptr
      · exact absurd hIco.2 (by omega)
      · rcases eq_or_lt_of_le (show x ≤ t by omega) with rfl | hxt
        · have hklt : k < I.ptr x := I.view_subset (I.ptr x) k hkptr
          exact absurd hIco.1 (not_le_of_gt hklt)
        · have hdisj_t : Disjoint (I.view t) (Set.Ico (I.ptr x) x) :=
            ih t (Nat.lt_succ_self t) hxt (by omega)
          have hptr_not : I.ptr t ∉ Set.Ico (I.ptr x) x :=
            Set.disjoint_left.mp hdisj_t (I.ptr_mem_view t htpos)
          have hptr_ne : I.ptr t ≠ x := hno t hxt (by omega)
          rcases lt_or_ge (I.ptr t) (I.ptr x) with hlt | hge
          · have hklt : k < I.ptr t := I.view_subset (I.ptr t) k hkptr
            have := hIco.1
            omega
          · have hxlt_ptr : x < I.ptr t := by
              by_contra hle
              have : I.ptr t < x := lt_of_le_of_ne (not_lt.mp hle) hptr_ne
              exact hptr_not ⟨hge, this⟩
            have hptr_lt_t : I.ptr t < t := I.ptr_lt htpos
            have hdisj_ptr : Disjoint (I.view (I.ptr t)) (Set.Ico (I.ptr x) x) :=
              ih (I.ptr t) (by omega) hxlt_ptr (by omega)
            exact Set.disjoint_left.mp hdisj_ptr hkptr hIco

/-- If `0 < x < y` and `I.ptr y ∈ [I.ptr x, x]`, then some stage `t ∈ (x, y]` points to `x`. -/
theorem exists_ptr_eq_of_le_ptr_of_le {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h1 : I.ptr x ≤ I.ptr y) (h2 : I.ptr y ≤ x) :
    ∃ t, x < t ∧ t ≤ y ∧ I.ptr t = x := by
  by_contra h
  push Not at h
  have hne_y : I.ptr y ≠ x := h y hxy le_rfl
  have hlt_x : I.ptr y < x := lt_of_le_of_ne h2 hne_y
  have hno : ∀ t, x < t → t < y → I.ptr t ≠ x := fun t hxt hty ↦ h t hxt (le_of_lt hty)
  have hdisj := I.not_mem_view_Ico_of_forall_ptr_ne hx hno y hxy le_rfl
  exact Set.disjoint_left.mp hdisj (I.ptr_mem_view y (by omega)) ⟨h1, hlt_x⟩

/-- No stage `y > x` after a definite move `x` can point into `I.seg x`. -/
theorem IsDefinite.ptr_not_mem_seg {I : InteractionSeq} {x y : ℕ} (hx : I.IsDefinite x)
    (hxy : x < y) : I.ptr y ∉ I.seg x := by
  intro hmem
  rcases I.exists_ptr_eq_of_le_ptr_of_le hx.pos hxy hmem.1 hmem.2 with ⟨t, hxt, _, ht⟩
  exact hx t (by omega) ht

/-- If `x < y` and `x` is definite, then either `I.seg x` and `I.seg y` are disjoint or `I.seg x`
lies strictly inside `I.seg y` (`I.ptr y < I.ptr x ∧ x < y`). -/
theorem IsDefinite.disjoint_or_wellInside_of_lt {I : InteractionSeq} {x y : ℕ}
    (hx : I.IsDefinite x) (hxy : x < y) :
    Disjoint (I.seg x) (I.seg y) ∨ (I.ptr y < I.ptr x ∧ x < y) := by
  have hnot := hx.ptr_not_mem_seg hxy
  rw [I.mem_seg_iff] at hnot
  rcases lt_or_ge (I.ptr y) (I.ptr x) with hlt | hge
  · exact Or.inr ⟨hlt, hxy⟩
  · left
    have hgt : x < I.ptr y := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    simp only [I.mem_seg_iff] at hzx hzy
    omega

/-- **Nest Lemma**: any two distinct definite segments are either disjoint or one lies strictly
inside the other. -/
theorem definite_nest {a b : ℕ} (ha : I.IsDefinite a) (hb : I.IsDefinite b) (hab : a ≠ b) :
    Disjoint (I.seg a) (I.seg b) ∨
      (I.ptr b < I.ptr a ∧ a < b) ∨
      (I.ptr a < I.ptr b ∧ b < a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rcases ha.disjoint_or_wellInside_of_lt hlt with hdisj | hin
    · exact Or.inl hdisj
    · exact Or.inr (Or.inl hin)
  · rcases hb.disjoint_or_wellInside_of_lt hgt with hdisj | hin
    · exact Or.inl hdisj.symm
    · exact Or.inr (Or.inr hin)

/-- Open-interval form of the nest lemma for distinct definite segments: either they are disjoint,
or one segment is contained in the open interior `(I.ptr _, _)` of the other. -/
theorem definite_nest_Ioo {a b : ℕ} (ha : I.IsDefinite a) (hb : I.IsDefinite b) (hab : a ≠ b) :
    Disjoint (I.seg a) (I.seg b) ∨
      I.seg a ⊆ Set.Ioo (I.ptr b) b ∨
      I.seg b ⊆ Set.Ioo (I.ptr a) a := by
  rcases I.definite_nest ha hb hab with hdisj | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl hdisj
  · exact Or.inr (Or.inl fun z hz ↦ ⟨lt_of_lt_of_le h1 hz.1, lt_of_le_of_lt hz.2 h2⟩)
  · exact Or.inr (Or.inr fun z hz ↦ ⟨lt_of_lt_of_le h1 hz.1, lt_of_le_of_lt hz.2 h2⟩)

/-! ### Well-foundedness and infinite partitions -/

/-- An interaction sequence `I` is *well-founded* if the reverse pointer relation
`y ≺ x ↔ 0 < y ∧ I.ptr y = x` is well-founded (equivalently, there is no infinite chain of
responses `f 0 ← f 1 ← f 2 ← ⋯`). -/
@[expose] def IsWellFounded : Prop := WellFounded (fun y x : ℕ ↦ 0 < y ∧ I.ptr y = x)

/-- Unfolding characterization of `InteractionSeq.IsWellFounded`. -/
theorem isWellFounded_iff :
    I.IsWellFounded ↔ WellFounded (fun y x : ℕ ↦ 0 < y ∧ I.ptr y = x) := Iff.rfl

/-- Extract the underlying `WellFounded` witness from `I.IsWellFounded`. -/
theorem IsWellFounded.wellFounded {I : InteractionSeq} (hI : I.IsWellFounded) :
    WellFounded (fun y x : ℕ ↦ 0 < y ∧ I.ptr y = x) := hI

/-- `I` is well-founded if and only if there is no infinite pointer chain
`∀ k, 0 < f (k + 1) ∧ I.ptr (f (k + 1)) = f k`. -/
theorem isWellFounded_iff_no_infinite_chain :
    I.IsWellFounded ↔ ¬ ∃ f : ℕ → ℕ, ∀ k, 0 < f (k + 1) ∧ I.ptr (f (k + 1)) = f k := by
  rw [IsWellFounded, wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
  simp only [not_exists]

/-- A strictly increasing sequence `n : ℕ → ℕ` is an *infinite view partition* of `I` if
`I.ptr (n (k + 1)) = n k + 1` for all `k` and the segments `I.seg (n k)` form a pairwise disjoint
cover of `ℕ`. -/
@[expose] def IsPartition (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧
    (∀ k, I.ptr (n (k + 1)) = n k + 1) ∧
    (⋃ k, I.seg (n k)) = Set.univ ∧
    Pairwise (fun i j ↦ Disjoint (I.seg (n i)) (I.seg (n j)))

/-- A strictly increasing sequence `n : ℕ → ℕ` is a partition of `I` if and only if
`I.ptr (n 0) = 0` and `I.ptr (n (k + 1)) = n k + 1` for all `k`. -/
theorem isPartition_iff (n : ℕ → ℕ) :
    I.IsPartition n ↔ StrictMono n ∧ I.ptr (n 0) = 0 ∧ ∀ k, I.ptr (n (k + 1)) = n k + 1 := by
  constructor
  · rintro ⟨hmono, hstep, hcover, _⟩
    refine ⟨hmono, ?_, hstep⟩
    have h0 : (0 : ℕ) ∈ ⋃ k, I.seg (n k) := by rw [hcover]; trivial
    rcases Set.mem_iUnion.mp h0 with ⟨k, hk⟩
    cases k with
    | zero =>
      exact Nat.eq_zero_of_le_zero hk.1
    | succ j =>
      have := hk.1
      rw [hstep j] at this
      omega
  · rintro ⟨hmono, h0, hstep⟩
    refine ⟨hmono, hstep, ?_, ?_⟩
    · classical
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hex : ∃ k, x ≤ n k := ⟨x, hmono.id_le x⟩
      let k := Nat.find hex
      have hk : x ≤ n k := Nat.find_spec hex
      refine ⟨k, ?_, hk⟩
      cases hk0 : k with
      | zero =>
        rw [h0]
        exact Nat.zero_le x
      | succ j =>
        have hnot : ¬ x ≤ n j := Nat.find_min hex (by omega)
        rw [hstep j]
        omega
    · have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (I.seg (n a)) (I.seg (n b)) := by
        intro a b hab
        cases b with
        | zero => omega
        | succ m =>
          have hle : n a ≤ n m := hmono.monotone (by omega)
          rw [Set.disjoint_left]
          intro x hxa hxm
          simp only [I.mem_seg_iff] at hxa hxm
          rw [hstep m] at hxm
          omega
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hlt_disj hlt
      · exact (hlt_disj hgt).symm

/-- All moves in an infinite view partition have the same parity. -/
theorem IsPartition.same_parity {I : InteractionSeq} {n : ℕ → ℕ} (hn : I.IsPartition n)
    (i j : ℕ) : n i % 2 = n j % 2 := by
  rcases (I.isPartition_iff n).mp hn with ⟨hmono, _, hstep⟩
  have hconst : ∀ k, n k % 2 = n 0 % 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpos : 0 < n (k + 1) := lt_of_le_of_lt (Nat.zero_le (n k)) (hmono (Nat.lt_succ_self k))
      have hpar := I.ptr_parity_ne hpos
      rw [hstep k] at hpar
      omega
  rw [hconst i, hconst j]

/-- For an infinite view partition `n`, the view at stage `n k + 1` consists precisely of the
prefix `{n 0, n 1, …, n k}`. -/
theorem IsPartition.view_succ_eq {I : InteractionSeq} {n : ℕ → ℕ} (hn : I.IsPartition n) (k : ℕ) :
    I.view (n k + 1) = {x | ∃ i ≤ k, x = n i} := by
  rcases (I.isPartition_iff n).mp hn with ⟨hmono, h0, hstep⟩
  induction k with
  | zero =>
    ext x
    simp only [Set.mem_ofPred_eq, Nat.le_zero, exists_eq_left]
    rcases Nat.eq_zero_or_pos (n 0) with h0' | hpos
    · simp [h0']
    · rw [I.mem_view_succ_iff hpos, h0, I.view_zero]
      simp
  | succ k ih =>
    have hpos : 0 < n (k + 1) := lt_of_le_of_lt (Nat.zero_le (n k)) (hmono (Nat.lt_succ_self k))
    ext x
    rw [I.mem_view_succ_iff hpos, hstep k, ih]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩

end PartitionAndNest

/-! ### Canonical examples -/

/-- The predecessor interaction sequence with `φ 0 = 0` and `φ n = n - 1` for `n > 0`. This
sequence is not well-founded and admits two distinct infinite partitions (the even moves and the
odd moves). -/
def predSeq : InteractionSeq :=
  ofPtr (fun n ↦ n - 1) rfl (fun _ hn ↦ Nat.sub_lt hn Nat.one_pos) fun n hn ↦ by
    cases n with
    | zero => omega
    | succ m => exact self_mem_viewOfPtr_succ (fun k ↦ k - 1) m

@[simp, grind =]
theorem predSeq_ptr (n : ℕ) : predSeq.ptr n = n - 1 := by rfl

/-- `predSeq` is not well-founded: the identity sequence `k ↦ k` is an infinite pointer chain. -/
theorem not_isWellFounded_predSeq : ¬ predSeq.IsWellFounded := by
  rw [predSeq.isWellFounded_iff_no_infinite_chain, not_not]
  exact ⟨id, fun k ↦ ⟨Nat.succ_pos k, rfl⟩⟩

/-- The even moves `k ↦ 2 * k` form an infinite partition of `predSeq`. -/
theorem isPartition_predSeq_even : predSeq.IsPartition (fun k ↦ 2 * k) := by
  rw [predSeq.isPartition_iff]
  refine ⟨fun a b hab ↦ by dsimp only; omega, rfl, fun k ↦ ?_⟩
  simp only [predSeq_ptr]
  omega

/-- The odd moves `k ↦ 2 * k + 1` form a second infinite partition of `predSeq`. -/
theorem isPartition_predSeq_odd : predSeq.IsPartition (fun k ↦ 2 * k + 1) := by
  rw [predSeq.isPartition_iff]
  refine ⟨fun a b hab ↦ by dsimp only; omega, rfl, fun k ↦ ?_⟩
  simp only [predSeq_ptr]
  omega

private theorem zero_mem_viewOfPtr_alternatingZero_odd (k : ℕ) :
    0 ∈ viewOfPtr (fun n ↦ if n % 2 = 1 then 0 else n - 1) (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : (if (2 * k + 2) % 2 = 1 then 0 else 2 * k + 2 - 1) < 2 * k + 2 := by
      split_ifs <;> omega
    have hval : (if (2 * k + 2) % 2 = 1 then 0 else 2 * k + 2 - 1) = 2 * k + 1 := by
      split_ifs <;> omega
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, viewOfPtr_succ_of_lt hlt, hval]
    exact Set.mem_insert_of_mem _ ih

/-- The alternating-reset interaction sequence with `φ 0 = 0`, `φ (2 * k + 1) = 0`, and
`φ (2 * k + 2) = 2 * k + 1`. It is well-founded and admits the even moves `k ↦ 2 * k` as an
infinite partition. -/
def alternatingZero : InteractionSeq :=
  ofPtr (fun n ↦ if n % 2 = 1 then 0 else n - 1) (by decide)
    (fun n hn ↦ by
      split_ifs <;> omega)
    (fun n hn ↦ by
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        cases n with
        | zero => omega
        | succ m =>
          exact self_mem_viewOfPtr_succ (fun k ↦ if k % 2 = 1 then 0 else k - 1) m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
        have hdecomp : n = 2 * (n / 2) + 1 := by omega
        rw [hdecomp]
        exact zero_mem_viewOfPtr_alternatingZero_odd (n / 2))

/-- Explicit formula for the pointer of `alternatingZero`. -/
theorem alternatingZero_ptr (n : ℕ) :
    alternatingZero.ptr n = if n % 2 = 1 then 0 else n - 1 := by rfl

@[simp, grind =]
theorem alternatingZero_ptr_odd (k : ℕ) : alternatingZero.ptr (2 * k + 1) = 0 := by
  rw [alternatingZero_ptr]
  split_ifs <;> omega

@[simp, grind =]
theorem alternatingZero_ptr_even_succ (k : ℕ) :
    alternatingZero.ptr (2 * k + 2) = 2 * k + 1 := by
  rw [alternatingZero_ptr]
  split_ifs <;> omega

/-- `alternatingZero` is well-founded (every pointer chain has length at most `3`). -/
theorem isWellFounded_alternatingZero : alternatingZero.IsWellFounded := by
  rw [alternatingZero.isWellFounded_iff_no_infinite_chain]
  rintro ⟨f, hf⟩
  have hpos1 : 0 < f 1 := (hf 0).1
  have hpos2 : 0 < f 2 := (hf 1).1
  have hptr2 : alternatingZero.ptr (f 2) = f 1 := (hf 1).2
  have hptr3 : alternatingZero.ptr (f 3) = f 2 := (hf 2).2
  rw [alternatingZero_ptr] at hptr2 hptr3
  split_ifs at hptr3 with hm3
  · omega
  · have hm2 : f 2 % 2 = 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm2 h] at hptr2
    omega

/-- The even moves `k ↦ 2 * k` form an infinite partition of `alternatingZero`. -/
theorem isPartition_alternatingZero_even : alternatingZero.IsPartition (fun k ↦ 2 * k) := by
  rw [alternatingZero.isPartition_iff]
  refine ⟨fun a b hab ↦ by dsimp only; omega, by decide, fun k ↦ ?_⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, alternatingZero_ptr_even_succ]

end InteractionSeq

end PaperLib.GameSemantics
