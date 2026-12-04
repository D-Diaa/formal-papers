module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Compact

import PaperLib.Combinatorics.Ramsey.Hindman.EllisGalvinGlazer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order

/-!
# Milliken–Taylor Block Ramsey Theory, Ultrafilter Tensor Powers, and Folkman–Rado–Sanders

This module develops the block-sequence Ramsey calculus on `FIN` (the collection of nonempty finite
subsets of `ℕ`), constructs cofinal idempotent ultrafilters on `(β(FIN), ∪)` and their tensor
powers `U^{⊗ k}`, and proves the Milliken–Taylor Theorem together with its principal combinatorial
corollaries:

1. **Block Precedence, Block Sequences, and `blockSubsequenceFINk`**: We define `FinNonemptyNat`,
   the strict block precedence relation `BlockLt`, infinite block sequences `IsBlockSequence`,
   finite unions `finiteUnions`, and unmeshed `k`-block tuples `blockSubsequenceFINk`, together
   with monotonicity, characterizations via `max'` and `min'`, and non-vacuity and sharpness
   witnesses.
2. **Union Convolution on `β(FIN)`, Cofinal Idempotent Ultrafilters, and Tensor Powers**: We define
   union convolution `finUnionConv` on `Ultrafilter FinNonemptyNat`, establish its associativity
   and right-topological continuity, prove that cofinal ultrafilters `IsCofinalFinUltrafilter` form
   a nonempty compact Hausdorff subsemigroup, and deduce the existence of a cofinal idempotent
   ultrafilter `U` via the Ellis–Numakura lemma. We then define ultrafilter tensor powers
   `finTensorPow U k` and show that unmeshed `k`-block sequences belong to `finTensorPow U k`.
3. **Complete Milliken–Taylor Theorem and Corollaries**: Using the idempotent ultrafilter `U` and
   its tensor power `finTensorPow U k`, we prove the full `k`-block Milliken–Taylor theorem for
   finite unions (`millikenTaylor_finiteUnions_monochromatic`), deduce the finite-sum tuple
   Milliken–Taylor theorem (`millikenTaylor_finiteSumTuple_monochromatic`) via binary encoding, and
   recover Infinite Ramsey's Theorem (`infiniteRamsey_of_millikenTaylor`) as well as Hindman's
   finite-unions and finite-sums theorems (`k = 1`).
4. **Folkman–Rado–Sanders Finite-Sum Ramsey Theorem**: We deduce both the unbounded finite-sum
   Ramsey theorem (`folkmanRadoSanders_finiteSum_ramsey`) and its finite-bound version
   (`folkmanRadoSanders_finiteBound`) via Tychonoff compactness of `ℕ → Fin r`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace PaperLib.SetTheory.Ramsey

open Filter Set Topology

/-! ### Section 1: `FIN`, Block Precedence, Block Sequences, and `blockSubsequenceFINk` -/

/-- The type `FIN` of nonempty finite subsets of `ℕ`. -/
abbrev FinNonemptyNat := {s : Finset ℕ // s.Nonempty}

/-- Strict block precedence on finite sets of natural numbers: every element of `s` is strictly
smaller than every element of `t`. -/
def BlockLt (s t : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ t, a < b

/-- Definitional unfolding of `BlockLt`. -/
theorem blockLt_def (s t : Finset ℕ) :
    BlockLt s t = ∀ a ∈ s, ∀ b ∈ t, a < b := by
  delta BlockLt; rfl

/-- Membership characterization of `BlockLt`. -/
theorem blockLt_iff {s t : Finset ℕ} :
    BlockLt s t ↔ ∀ a ∈ s, ∀ b ∈ t, a < b :=
  Iff.rfl

/-- For nonempty finite sets, `BlockLt s t` is equivalent to `s.max' hs < t.min' ht`. -/
theorem blockLt_iff_max'_lt_min' {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) :
    BlockLt s t ↔ s.max' hs < t.min' ht := by
  constructor
  · intro h
    exact h _ (Finset.max'_mem s hs) _ (Finset.min'_mem t ht)
  · intro h a ha b hb
    exact lt_of_le_of_lt (Finset.le_max' s a ha) (lt_of_lt_of_le h (Finset.min'_le t b hb))

/-- Blocks satisfying `BlockLt s t` are disjoint. -/
theorem BlockLt.disjoint {s t : Finset ℕ} (h : BlockLt s t) : Disjoint s t :=
  Finset.disjoint_left.2 fun a has hat => lt_irrefl a (h a has a hat)

/-- Strict block precedence is transitive across a nonempty middle block. -/
theorem BlockLt.trans {s t u : Finset ℕ} (ht : t.Nonempty)
    (hst : BlockLt s t) (htu : BlockLt t u) : BlockLt s u := by
  obtain ⟨m, hm⟩ := ht
  exact fun a ha b hb => lt_trans (hst a ha m hm) (htu m hm b hb)

/-- Strict block precedence is irreflexive on nonempty blocks. -/
theorem BlockLt.irrefl {s : Finset ℕ} (hs : s.Nonempty) : ¬ BlockLt s s := by
  obtain ⟨a, ha⟩ := hs
  exact fun h => lt_irrefl a (h a ha a ha)

/-- `BlockLt` is preserved under finite union on the left. -/
theorem BlockLt.union_left {s₁ s₂ t : Finset ℕ} (h₁ : BlockLt s₁ t) (h₂ : BlockLt s₂ t) :
    BlockLt (s₁ ∪ s₂) t := fun a ha b hb =>
  (Finset.mem_union.1 ha).elim (fun h => h₁ a h b hb) (fun h => h₂ a h b hb)

/-- `BlockLt` is preserved under finite union on the right. -/
theorem BlockLt.union_right {s t₁ t₂ : Finset ℕ} (h₁ : BlockLt s t₁) (h₂ : BlockLt s t₂) :
    BlockLt s (t₁ ∪ t₂) := fun a ha b hb =>
  (Finset.mem_union.1 hb).elim (fun h => h₁ a ha b h) (fun h => h₂ a ha b h)

/-- `BlockLt` is downward-closed in its left argument. -/
theorem BlockLt.subset_left {s₁ s₂ t : Finset ℕ} (hsub : s₁ ⊆ s₂) (h : BlockLt s₂ t) :
    BlockLt s₁ t :=
  fun a ha b hb => h a (hsub ha) b hb

/-- `BlockLt` is downward-closed in its right argument. -/
theorem BlockLt.subset_right {s t₁ t₂ : Finset ℕ} (hsub : t₁ ⊆ t₂) (h : BlockLt s t₂) :
    BlockLt s t₁ :=
  fun a ha b hb => h a ha b (hsub hb)

/-- On singletons, `BlockLt {a} {b}` is equivalent to `a < b`. -/
theorem blockLt_singleton_iff {a b : ℕ} : BlockLt ({a} : Finset ℕ) {b} ↔ a < b := by
  simp only [blockLt_iff, Finset.mem_singleton, forall_eq]

/-- An infinite block sequence in `FIN` is a sequence `b : ℕ → Finset ℕ` of nonempty finite sets
such that `BlockLt (b m) (b n)` whenever `m < n`. -/
def IsBlockSequence (b : ℕ → Finset ℕ) : Prop :=
  (∀ n, (b n).Nonempty) ∧ ∀ m n, m < n → BlockLt (b m) (b n)

/-- Definitional unfolding of `IsBlockSequence`. -/
theorem isBlockSequence_def (b : ℕ → Finset ℕ) :
    IsBlockSequence b = ((∀ n, (b n).Nonempty) ∧ ∀ m n, m < n → BlockLt (b m) (b n)) := by
  delta IsBlockSequence; rfl

/-- Characterization of `IsBlockSequence`. -/
theorem isBlockSequence_iff {b : ℕ → Finset ℕ} :
    IsBlockSequence b ↔ (∀ n, (b n).Nonempty) ∧ ∀ m n, m < n → BlockLt (b m) (b n) :=
  Iff.rfl

/-- A sequence of nonempty blocks with `BlockLt (b n) (b (n + 1))` for all `n` is a block
sequence. -/
theorem isBlockSequence_of_succ {b : ℕ → Finset ℕ} (hne : ∀ n, (b n).Nonempty)
    (hsucc : ∀ n, BlockLt (b n) (b (n + 1))) : IsBlockSequence b := by
  refine ⟨hne, fun m n hmn => ?_⟩
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with hlt | rfl
    · exact (ih hlt).trans (hne k) (hsucc k)
    · exact hsucc m

/-- The blocks of an infinite block sequence are pairwise disjoint. -/
theorem IsBlockSequence.pairwise_disjoint {b : ℕ → Finset ℕ} (hb : IsBlockSequence b) :
    Pairwise fun m n => Disjoint (b m) (b n) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (hb.2 m n hlt).disjoint
  · exact (hb.2 n m hgt).disjoint.symm

/-- Indexed finite unions of a block sequence preserve strict block precedence. -/
theorem IsBlockSequence.biUnion_blockLt {b : ℕ → Finset ℕ} (hb : IsBlockSequence b)
    {F G : Finset ℕ} (hFG : BlockLt F G) : BlockLt (F.biUnion b) (G.biUnion b) := by
  intro x hx y hy
  rcases Finset.mem_biUnion.1 hx with ⟨m, hmF, hxm⟩
  rcases Finset.mem_biUnion.1 hy with ⟨n, hnG, hyn⟩
  exact hb.2 m n (hFG m hmF n hnG) x hxm y hyn

/-- The family `FU(b)` of all nonempty finite unions of blocks from `b`. -/
def finiteUnions (b : ℕ → Finset ℕ) : Set (Finset ℕ) :=
  {s : Finset ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ F.biUnion b = s}

/-- Definitional unfolding of `finiteUnions`. -/
theorem finiteUnions_def (b : ℕ → Finset ℕ) :
    finiteUnions b = {s : Finset ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ F.biUnion b = s} := by
  delta finiteUnions; rfl

/-- Membership characterization of `finiteUnions`. -/
theorem mem_finiteUnions_iff {b : ℕ → Finset ℕ} {s : Finset ℕ} :
    s ∈ finiteUnions b ↔ ∃ F : Finset ℕ, F.Nonempty ∧ F.biUnion b = s :=
  Iff.rfl

/-- Every term `b n` belongs to `finiteUnions b`. -/
theorem apply_mem_finiteUnions (b : ℕ → Finset ℕ) (n : ℕ) : b n ∈ finiteUnions b :=
  ⟨{n}, Finset.singleton_nonempty n, by simp⟩

/-- Every finite union of an infinite block sequence is nonempty. -/
theorem finiteUnions_nonempty_of_isBlockSequence {b : ℕ → Finset ℕ} (hb : IsBlockSequence b)
    {s : Finset ℕ} (hs : s ∈ finiteUnions b) : s.Nonempty := by
  rcases hs with ⟨F, ⟨n, hnF⟩, rfl⟩
  obtain ⟨a, ha⟩ := hb.1 n
  exact ⟨a, Finset.mem_biUnion.2 ⟨n, hnF, ha⟩⟩

/-- The set `FIN_k(B)` of unmeshed `k`-block sequences drawn from `B`: tuples `t : Fin k → Finset ℕ`
of nonempty blocks in `B` satisfying `BlockLt (t i) (t j)` whenever `i < j`. -/
def blockSubsequenceFINk (k : ℕ) (B : Set (Finset ℕ)) : Set (Fin k → Finset ℕ) :=
  {t | (∀ i, t i ∈ B ∧ (t i).Nonempty) ∧ ∀ i j : Fin k, i < j → BlockLt (t i) (t j)}

/-- Definitional unfolding of `blockSubsequenceFINk`. -/
theorem blockSubsequenceFINk_def (k : ℕ) (B : Set (Finset ℕ)) :
    blockSubsequenceFINk k B =
      {t | (∀ i, t i ∈ B ∧ (t i).Nonempty) ∧ ∀ i j : Fin k, i < j → BlockLt (t i) (t j)} := by
  delta blockSubsequenceFINk; rfl

/-- Membership characterization of `blockSubsequenceFINk`. -/
theorem mem_blockSubsequenceFINk_iff {k : ℕ} {B : Set (Finset ℕ)} {t : Fin k → Finset ℕ} :
    t ∈ blockSubsequenceFINk k B ↔
      (∀ i, t i ∈ B ∧ (t i).Nonempty) ∧ ∀ i j : Fin k, i < j → BlockLt (t i) (t j) :=
  Iff.rfl

/-- `blockSubsequenceFINk k` is monotone in its ambient block family `B`. -/
theorem blockSubsequenceFINk_mono {k : ℕ} {B₁ B₂ : Set (Finset ℕ)} (h : B₁ ⊆ B₂) :
    blockSubsequenceFINk k B₁ ⊆ blockSubsequenceFINk k B₂ :=
  fun _ ht => ⟨fun i => ⟨h (ht.1 i).1, (ht.1 i).2⟩, ht.2⟩

/-- Pulling back a block sequence along an unmeshed `k`-tuple of nonempty index blocks produces an
element of `blockSubsequenceFINk k (finiteUnions b)`. -/
theorem biUnion_mem_blockSubsequenceFINk {k : ℕ} {b : ℕ → Finset ℕ} (hb : IsBlockSequence b)
    {F : Fin k → Finset ℕ} (hF : ∀ i, (F i).Nonempty)
    (hF_lt : ∀ i j : Fin k, i < j → BlockLt (F i) (F j)) :
    (fun i => (F i).biUnion b) ∈ blockSubsequenceFINk k (finiteUnions b) := by
  refine ⟨fun i => ⟨⟨F i, hF i, rfl⟩, ?_⟩, fun i j hij => hb.biUnion_blockLt (hF_lt i j hij)⟩
  exact finiteUnions_nonempty_of_isBlockSequence hb ⟨F i, hF i, rfl⟩

/-- Non-vacuity witness: the singleton sequence `n ↦ {n}` is an infinite block sequence. -/
theorem isBlockSequence_singleton_nat : IsBlockSequence (fun n => ({n} : Finset ℕ)) :=
  isBlockSequence_of_succ (fun n => Finset.singleton_nonempty n)
    (fun n => blockLt_singleton_iff.2 (Nat.lt_succ_self n))

/-- Non-vacuity witness: `blockSubsequenceFINk k (finiteUnions (fun n => {n}))` is nonempty for
every `k : ℕ`. -/
theorem blockSubsequenceFINk_singleton_nonempty (k : ℕ) :
    (blockSubsequenceFINk k (finiteUnions (fun n => ({n} : Finset ℕ)))).Nonempty := by
  refine ⟨fun i => {i.1}, fun i => ⟨apply_mem_finiteUnions _ i.1, Finset.singleton_nonempty _⟩, ?_⟩
  intro i j hij
  exact blockLt_singleton_iff.2 hij

/-- Sharpness counterexample: the overlapping pair sequence `n ↦ {n, n + 1}` is not a block
sequence. -/
theorem not_isBlockSequence_overlapping :
    ¬ IsBlockSequence (fun n => ({n, n + 1} : Finset ℕ)) := by
  intro h
  have h01 : BlockLt ({0, 1} : Finset ℕ) {1, 2} := h.2 0 1 (by omega)
  have hlt : 1 < 1 := h01 1 (by simp) 1 (by simp)
  omega

/-- Sharpness counterexample: the meshed pair `({0, 2}, {1, 3})` does not lie in
`blockSubsequenceFINk 2 Set.univ`. -/
theorem not_mem_blockSubsequenceFINk_overlapping :
    (fun i : Fin 2 => if i = 0 then ({0, 2} : Finset ℕ) else {1, 3}) ∉
      blockSubsequenceFINk 2 Set.univ := by
  intro h
  have h01 : BlockLt ({0, 2} : Finset ℕ) {1, 3} := by
    simpa using h.2 0 1 (by decide)
  have hlt : 2 < 1 := h01 2 (by simp) 1 (by simp)
  omega

/-! ### Section 2: Union Convolution on `β(FIN)`, Cofinal Idempotents, and Tensor Powers -/

/-- Binary union on `FinNonemptyNat`. -/
@[expose] def finUnion (s t : FinNonemptyNat) : FinNonemptyNat :=
  ⟨s.1 ∪ t.1, s.2.mono Finset.subset_union_left⟩

/-- Underlying finite set of `finUnion s t`. -/
@[simp]
theorem finUnion_val (s t : FinNonemptyNat) : (finUnion s t).1 = s.1 ∪ t.1 :=
  rfl

/-- Binary union on `FinNonemptyNat` is associative. -/
theorem finUnion_assoc (s t u : FinNonemptyNat) :
    finUnion (finUnion s t) u = finUnion s (finUnion t u) :=
  Subtype.ext (Finset.union_assoc s.1 t.1 u.1)

/-- Union convolution on `Ultrafilter FinNonemptyNat`: a set `A` belongs to `finUnionConv p q` iff
`{s | {t | s ∪ t ∈ A} ∈ q} ∈ p`. -/
def finUnionConv (p q : Ultrafilter FinNonemptyNat) : Ultrafilter FinNonemptyNat :=
  p.bind fun s => q.map (finUnion s)

/-- Definitional unfolding of `finUnionConv`. -/
theorem finUnionConv_def (p q : Ultrafilter FinNonemptyNat) :
    finUnionConv p q = p.bind fun s => q.map (finUnion s) := by
  delta finUnionConv; rfl

/-- Membership characterization of `finUnionConv`. -/
@[simp]
theorem mem_finUnionConv_iff {p q : Ultrafilter FinNonemptyNat} {A : Set FinNonemptyNat} :
    A ∈ finUnionConv p q ↔
      {s : FinNonemptyNat | {t : FinNonemptyNat | finUnion s t ∈ A} ∈ q} ∈ p :=
  Iff.rfl

/-- Union convolution on `Ultrafilter FinNonemptyNat` is associative. -/
theorem finUnionConv_assoc (p q r : Ultrafilter FinNonemptyNat) :
    finUnionConv (finUnionConv p q) r = finUnionConv p (finUnionConv q r) := by
  ext A
  simp only [mem_finUnionConv_iff, mem_ofPred_eq, finUnion_assoc]

/-- For each `q`, left union convolution `p ↦ finUnionConv p q` is continuous on
`Ultrafilter FinNonemptyNat`. -/
theorem continuous_finUnionConv_left (q : Ultrafilter FinNonemptyNat) :
    Continuous fun p : Ultrafilter FinNonemptyNat => finUnionConv p q := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨A, rfl⟩
  simpa [preimage_ofPred_eq, mem_finUnionConv_iff] using
    ultrafilter_isOpen_basic
      {s : FinNonemptyNat | {t : FinNonemptyNat | finUnion s t ∈ A} ∈ q}

/-- An ultrafilter `p` on `FIN` is cofinal if for every bound `N : ℕ`, the set of nonempty finite
blocks lying strictly above `N` belongs to `p`. -/
def IsCofinalFinUltrafilter (p : Ultrafilter FinNonemptyNat) : Prop :=
  ∀ N : ℕ, {s : FinNonemptyNat | ∀ a ∈ s.1, N < a} ∈ p

/-- Definitional unfolding of `IsCofinalFinUltrafilter`. -/
theorem isCofinalFinUltrafilter_def (p : Ultrafilter FinNonemptyNat) :
    IsCofinalFinUltrafilter p = ∀ N : ℕ, {s : FinNonemptyNat | ∀ a ∈ s.1, N < a} ∈ p := by
  delta IsCofinalFinUltrafilter; rfl

/-- Characterization of `IsCofinalFinUltrafilter`. -/
theorem isCofinalFinUltrafilter_iff {p : Ultrafilter FinNonemptyNat} :
    IsCofinalFinUltrafilter p ↔ ∀ N : ℕ, {s : FinNonemptyNat | ∀ a ∈ s.1, N < a} ∈ p :=
  Iff.rfl

/-- Every cofinal ultrafilter contains `{t | BlockLt s t.1}` for every finite set `s`. -/
theorem IsCofinalFinUltrafilter.blockLt_mem {U : Ultrafilter FinNonemptyNat}
    (hU : IsCofinalFinUltrafilter U) (s : Finset ℕ) :
    {t : FinNonemptyNat | BlockLt s t.1} ∈ U := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hEq : {t : FinNonemptyNat | BlockLt (∅ : Finset ℕ) t.1} = Set.univ := by
      ext t
      simp [blockLt_iff]
    rw [hEq]
    exact U.univ_mem
  · refine U.mem_of_superset (hU (s.max' hs)) ?_
    intro t ht a ha b hb
    exact lt_of_le_of_lt (Finset.le_max' s a ha) (ht b hb)

/-- The set of cofinal ultrafilters on `FIN` is nonempty. -/
theorem isCofinalFinUltrafilter_nonempty :
    {p : Ultrafilter FinNonemptyNat | IsCofinalFinUltrafilter p}.Nonempty := by
  let f : ℕ → FinNonemptyNat := fun n => ⟨{n}, Finset.singleton_nonempty n⟩
  have hne : (Filter.atTop.map f).NeBot := Filter.map_neBot
  refine ⟨Ultrafilter.of (Filter.atTop.map f), fun N => ?_⟩
  apply Ultrafilter.of_le (Filter.atTop.map f)
  rw [Filter.mem_map]
  filter_upwards [Filter.eventually_gt_atTop N] with n hn a ha
  simp only [f, Finset.mem_singleton] at ha
  rwa [ha]

/-- Sharpness witness: the principal ultrafilter on `{0}` is not cofinal. -/
theorem not_isCofinalFinUltrafilter_pure :
    ¬ IsCofinalFinUltrafilter (pure (⟨{0}, Finset.singleton_nonempty 0⟩ : FinNonemptyNat)) := by
  intro h
  have hmem := h 0
  simp only [Ultrafilter.mem_pure, mem_ofPred_eq, Finset.mem_singleton, forall_eq] at hmem
  exact Nat.lt_irrefl 0 hmem

/-- The set of cofinal ultrafilters on `FIN` is compact in `Ultrafilter FinNonemptyNat`. -/
theorem isCompact_isCofinalFinUltrafilter :
    IsCompact {p : Ultrafilter FinNonemptyNat | IsCofinalFinUltrafilter p} := by
  have hEq :
      {p : Ultrafilter FinNonemptyNat | IsCofinalFinUltrafilter p} =
        ⋂ N : ℕ, {p : Ultrafilter FinNonemptyNat |
          {s : FinNonemptyNat | ∀ a ∈ s.1, N < a} ∈ p} := by
    ext p
    simp [isCofinalFinUltrafilter_iff]
  rw [hEq]
  refine (isClosed_iInter fun N => ?_).isCompact
  rw [← isOpen_compl_iff]
  have hcompl :
      {p : Ultrafilter FinNonemptyNat |
        {s : FinNonemptyNat | ∀ a ∈ s.1, N < a} ∈ p}ᶜ =
      {p : Ultrafilter FinNonemptyNat |
        {s : FinNonemptyNat | ∀ a ∈ s.1, N < a}ᶜ ∈ p} := by
    ext p
    simp [Ultrafilter.compl_mem_iff_notMem]
  rw [hcompl]
  exact ultrafilter_isOpen_basic _

/-- Cofinal ultrafilters are closed under union convolution. -/
theorem IsCofinalFinUltrafilter.finUnionConv {p q : Ultrafilter FinNonemptyNat}
    (hp : IsCofinalFinUltrafilter p) (hq : IsCofinalFinUltrafilter q) :
    IsCofinalFinUltrafilter (finUnionConv p q) := by
  intro N
  rw [mem_finUnionConv_iff]
  refine p.mem_of_superset (hp N) ?_
  intro s hs
  refine q.mem_of_superset (hq N) ?_
  intro t ht a ha
  exact (Finset.mem_union.1 ha).elim (hs a) (ht a)

/-- **Ellis–Numakura existence of a cofinal idempotent ultrafilter on `(β(FIN), ∪)`**: there exists
a cofinal ultrafilter `U` on `FIN` satisfying `finUnionConv U U = U`. -/
theorem exists_cofinal_idempotent_finUnionConv :
    ∃ U : Ultrafilter FinNonemptyNat, IsCofinalFinUltrafilter U ∧ finUnionConv U U = U := by
  obtain ⟨U, hU_cof, hU_idem⟩ :=
    PaperLib.Combinatorics.HindmanRado.ellisNumakura_exists_idempotent_compact_t2
      finUnionConv finUnionConv_assoc continuous_finUnionConv_left
      isCofinalFinUltrafilter_nonempty isCompact_isCofinalFinUltrafilter
      (fun _ hp _ hq => hp.finUnionConv hq)
  exact ⟨U, hU_cof, hU_idem⟩

/-- The `k`-fold Galvin–Glazer ultrafilter tensor power `U^{⊗ k}` on `Fin k → FinNonemptyNat`. -/
def finTensorPow (U : Ultrafilter FinNonemptyNat) : (k : ℕ) → Ultrafilter (Fin k → FinNonemptyNat)
  | 0 => pure Fin.elim0
  | k + 1 => U.bind fun s => (finTensorPow U k).map (Fin.cons s)

/-- Zero-th ultrafilter tensor power is `pure Fin.elim0`. -/
@[simp]
theorem finTensorPow_zero (U : Ultrafilter FinNonemptyNat) :
    finTensorPow U 0 = pure Fin.elim0 := by
  delta finTensorPow; rfl

/-- Successor unfolding of `finTensorPow`. -/
@[simp]
theorem finTensorPow_succ (U : Ultrafilter FinNonemptyNat) (k : ℕ) :
    finTensorPow U (k + 1) = U.bind fun s => (finTensorPow U k).map (Fin.cons s) := by
  delta finTensorPow; rfl

/-- Membership characterization for `finTensorPow U 0`. -/
theorem mem_finTensorPow_zero_iff {U : Ultrafilter FinNonemptyNat}
    {A : Set (Fin 0 → FinNonemptyNat)} :
    A ∈ finTensorPow U 0 ↔ Fin.elim0 ∈ A := by
  rw [finTensorPow_zero]
  rfl

/-- Membership characterization for `finTensorPow U (k + 1)`. -/
theorem mem_finTensorPow_succ_iff {U : Ultrafilter FinNonemptyNat} {k : ℕ}
    {A : Set (Fin (k + 1) → FinNonemptyNat)} :
    A ∈ finTensorPow U (k + 1) ↔
      {s : FinNonemptyNat |
        {t : Fin k → FinNonemptyNat | Fin.cons s t ∈ A} ∈ finTensorPow U k} ∈ U := by
  rw [finTensorPow_succ]
  rfl

private theorem all_gt_mem_finTensorPow {U : Ultrafilter FinNonemptyNat}
    (hU : IsCofinalFinUltrafilter U) (N : ℕ) :
    ∀ k : ℕ, {t : Fin k → FinNonemptyNat | ∀ i, ∀ a ∈ (t i).1, N < a} ∈ finTensorPow U k
  | 0 => by
    rw [mem_finTensorPow_zero_iff]
    intro i
    exact Fin.elim0 i
  | k + 1 => by
    rw [mem_finTensorPow_succ_iff]
    refine U.mem_of_superset (hU N) ?_
    intro s hs
    refine (finTensorPow U k).mem_of_superset (all_gt_mem_finTensorPow hU N k) ?_
    intro t ht i
    refine Fin.cases ?_ (fun j => ht j) i
    exact hs

/-- For every cofinal ultrafilter `U` on `FIN` and every `k : ℕ`, the set of unmeshed `k`-block
sequences belongs to `finTensorPow U k`. -/
theorem blockSubsequenceFINk_mem_finTensorPow {U : Ultrafilter FinNonemptyNat}
    (hU : IsCofinalFinUltrafilter U) :
    ∀ k : ℕ,
      {t : Fin k → FinNonemptyNat |
        (fun i => (t i).1) ∈ blockSubsequenceFINk k Set.univ} ∈ finTensorPow U k
  | 0 => by
    rw [mem_finTensorPow_zero_iff]
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1 => by
    rw [mem_finTensorPow_succ_iff]
    refine U.mem_of_superset U.univ_mem ?_
    intro s _
    have h1 := blockSubsequenceFINk_mem_finTensorPow hU k
    have h2 := all_gt_mem_finTensorPow hU (s.1.max' s.2) k
    refine (finTensorPow U k).mem_of_superset (Filter.inter_mem h1 h2) ?_
    intro t ⟨ht_block, ht_gt⟩
    refine ⟨fun i => ⟨Set.mem_univ _, ((Fin.cons s t : Fin (k + 1) → FinNonemptyNat) i).2⟩, ?_⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        intro a ha b hb
        exact lt_of_le_of_lt (Finset.le_max' s.1 a ha) (ht_gt j' b hb)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' =>
        exact ht_block.2 i' j' (Fin.succ_lt_succ_iff.1 hij)

/-! ### Section 3: Complete Milliken–Taylor Theorem and Corollaries -/

private def finStar (U : Ultrafilter FinNonemptyNat) (X : Set FinNonemptyNat) :
    Set FinNonemptyNat :=
  {s ∈ X | {t : FinNonemptyNat | finUnion s t ∈ X} ∈ U}

private theorem finStar_mem {U : Ultrafilter FinNonemptyNat} (hU : finUnionConv U U = U)
    {X : Set FinNonemptyNat} (hX : X ∈ U) : finStar U X ∈ U := by
  have hconv : {s : FinNonemptyNat | {t : FinNonemptyNat | finUnion s t ∈ X} ∈ U} ∈ U := by
    have hX' : X ∈ finUnionConv U U := by rwa [hU]
    exact mem_finUnionConv_iff.1 hX'
  exact Filter.inter_mem hX hconv

private theorem finStar_shift_mem {U : Ultrafilter FinNonemptyNat} (hU : finUnionConv U U = U)
    {X : Set FinNonemptyNat} {s : FinNonemptyNat} (hs : s ∈ finStar U X) :
    {t : FinNonemptyNat | finUnion s t ∈ finStar U X} ∈ U := by
  have hY : {t : FinNonemptyNat | finUnion s t ∈ X} ∈ U := hs.2
  have hY_conv :
      {t : FinNonemptyNat | {r : FinNonemptyNat | finUnion s (finUnion t r) ∈ X} ∈ U} ∈ U := by
    have hY' : {t : FinNonemptyNat | finUnion s t ∈ X} ∈ finUnionConv U U := by rwa [hU]
    exact mem_finUnionConv_iff.1 hY'
  refine U.mem_of_superset (Filter.inter_mem hY hY_conv) ?_
  intro t ⟨ht1, ht2⟩
  refine ⟨ht1, ?_⟩
  refine U.mem_of_superset ht2 ?_
  intro r hr
  simpa only [mem_ofPred_eq, finUnion_assoc] using hr

private def listTensorPow (U : Ultrafilter FinNonemptyNat) :
    ℕ → Ultrafilter (List FinNonemptyNat)
  | 0 => pure []
  | m + 1 => U.bind fun s => (listTensorPow U m).map (s :: ·)

private theorem mem_listTensorPow_zero_iff {U : Ultrafilter FinNonemptyNat}
    {A : Set (List FinNonemptyNat)} :
    A ∈ listTensorPow U 0 ↔ [] ∈ A :=
  Iff.rfl

private theorem mem_listTensorPow_succ_iff {U : Ultrafilter FinNonemptyNat} {m : ℕ}
    {A : Set (List FinNonemptyNat)} :
    A ∈ listTensorPow U (m + 1) ↔
      {s : FinNonemptyNat |
        {v : List FinNonemptyNat | s :: v ∈ A} ∈ listTensorPow U m} ∈ U :=
  Iff.rfl

private theorem map_ofFn_finTensorPow (U : Ultrafilter FinNonemptyNat) :
    ∀ k : ℕ, (finTensorPow U k).map List.ofFn = listTensorPow U k
  | 0 => by
    ext A
    simp only [Ultrafilter.mem_map, mem_finTensorPow_zero_iff, mem_listTensorPow_zero_iff,
      mem_preimage, List.ofFn_zero]
  | k + 1 => by
    ext A
    rw [Ultrafilter.mem_map, mem_finTensorPow_succ_iff, mem_listTensorPow_succ_iff]
    have hEq :
        ∀ s : FinNonemptyNat,
          ({t : Fin k → FinNonemptyNat | Fin.cons s t ∈ List.ofFn ⁻¹' A} ∈ finTensorPow U k) ↔
          ({v : List FinNonemptyNat | s :: v ∈ A} ∈ listTensorPow U k) := by
      intro s
      rw [← map_ofFn_finTensorPow U k, Ultrafilter.mem_map]
      have hset :
          {t : Fin k → FinNonemptyNat | Fin.cons s t ∈ List.ofFn ⁻¹' A} =
          List.ofFn ⁻¹' {v : List FinNonemptyNat | s :: v ∈ A} := by
        ext t
        simp only [mem_ofPred_eq, mem_preimage, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hset]
    simp only [hEq]

private def shiftSet (A : Set (List FinNonemptyNat)) (u : List FinNonemptyNat) :
    Set (List FinNonemptyNat) :=
  {v | u ++ v ∈ A}

private def headSet (U : Ultrafilter FinNonemptyNat) (k : ℕ) (A : Set (List FinNonemptyNat))
    (u : List FinNonemptyNat) : Set FinNonemptyNat :=
  {s | shiftSet A (u ++ [s]) ∈ listTensorPow U (k - u.length - 1)}

private theorem headSet_mem_of_shiftSet_mem {U : Ultrafilter FinNonemptyNat} {k : ℕ}
    {A : Set (List FinNonemptyNat)} {u : List FinNonemptyNat} (huk : u.length < k)
    (hshift : shiftSet A u ∈ listTensorPow U (k - u.length)) :
    headSet U k A u ∈ U := by
  have hk_eq : k - u.length = (k - u.length - 1) + 1 := by omega
  rw [hk_eq, mem_listTensorPow_succ_iff] at hshift
  refine U.mem_of_superset hshift ?_
  intro s hs
  change {v : List FinNonemptyNat | s :: v ∈ shiftSet A u} ∈ listTensorPow U (k - u.length - 1)
    at hs
  have hset : {v : List FinNonemptyNat | s :: v ∈ shiftSet A u} = shiftSet A (u ++ [s]) := by
    ext v
    simp [shiftSet]
  rwa [hset] at hs

private def blockUnionOfPrefix (blocks : List FinNonemptyNat) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun i => if h : i < blocks.length then (blocks[i]'h).1 else ∅

private theorem blockUnionOfPrefix_nonempty {blocks : List FinNonemptyNat} {S : Finset ℕ}
    (hSne : S.Nonempty) (hSlt : ∀ i ∈ S, i < blocks.length) :
    (blockUnionOfPrefix blocks S).Nonempty := by
  obtain ⟨i, hiS⟩ := hSne
  have hi : i < blocks.length := hSlt i hiS
  obtain ⟨a, ha⟩ := (blocks[i]'hi).2
  refine ⟨a, Finset.mem_biUnion.2 ⟨i, hiS, ?_⟩⟩
  simpa [hi] using ha

private theorem blockUnionOfPrefix_append_of_lt {blocks : List FinNonemptyNat}
    {x : FinNonemptyNat} {S : Finset ℕ} (hSlt : ∀ i ∈ S, i < blocks.length) :
    blockUnionOfPrefix (blocks ++ [x]) S = blockUnionOfPrefix blocks S := by
  refine Finset.biUnion_congr rfl fun i hiS => ?_
  have hi : i < blocks.length := hSlt i hiS
  split_ifs with h1
  · exact congrArg Subtype.val (List.getElem_append_left hi)
  · exfalso; apply h1; simp; omega

private theorem blockUnionOfPrefix_append_singleton (blocks : List FinNonemptyNat)
    (x : FinNonemptyNat) :
    blockUnionOfPrefix (blocks ++ [x]) {blocks.length} = x.1 := by
  simp [blockUnionOfPrefix]

private theorem blockUnionOfPrefix_append_insert {blocks : List FinNonemptyNat}
    {x : FinNonemptyNat} {S : Finset ℕ} (hmem : blocks.length ∈ S)
    (hSlt : ∀ i ∈ S, i < (blocks ++ [x]).length) :
    blockUnionOfPrefix (blocks ++ [x]) S =
      blockUnionOfPrefix blocks (S.erase blocks.length) ∪ x.1 := by
  have hS_eq : S = insert blocks.length (S.erase blocks.length) :=
    (Finset.insert_erase hmem).symm
  have herase_lt : ∀ i ∈ S.erase blocks.length, i < blocks.length := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have hine : i ≠ blocks.length := (Finset.mem_erase.1 hi).1
    have hilt := hSlt i hiS
    simp at hilt
    omega
  conv_lhs => rw [hS_eq]
  rw [blockUnionOfPrefix, Finset.biUnion_insert]
  have hhead :
      (if h : blocks.length < (blocks ++ [x]).length then
        ((blocks ++ [x])[blocks.length]'h).1 else ∅) = x.1 := by
    simp
  rw [hhead, Finset.union_comm]
  congr 1
  exact blockUnionOfPrefix_append_of_lt herase_lt

private def stageTuples (k : ℕ) (blocks : List FinNonemptyNat) : Set (List FinNonemptyNat) :=
  {u | ∃ F : List (Finset ℕ),
    F.length ≤ k ∧
    (∀ S ∈ F, S.Nonempty ∧ ∀ i ∈ S, i < blocks.length) ∧
    F.Pairwise BlockLt ∧
    u.map Subtype.val = F.map (blockUnionOfPrefix blocks)}

private theorem finite_lists_bounded_length {α : Type*} {P : Set α} (hP : P.Finite) :
    ∀ k : ℕ, {L : List α | L.length ≤ k ∧ ∀ x ∈ L, x ∈ P}.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset ?_
    intro L hL
    cases L with
    | nil => rfl
    | cons _ _ => simp at hL
  | k + 1 => by
    have hsub :
        {L : List α | L.length ≤ k + 1 ∧ ∀ x ∈ L, x ∈ P} ⊆
          {[]} ∪
            (fun p : α × List α => p.1 :: p.2) ''
              (P ×ˢ {L : List α | L.length ≤ k ∧ ∀ x ∈ L, x ∈ P}) := by
      intro L hL
      cases L with
      | nil => exact Or.inl rfl
      | cons a L' =>
        refine Or.inr ⟨(a, L'), ⟨?_, ?_, ?_⟩, rfl⟩
        · exact hL.2 a (List.mem_cons_self ..)
        · exact Nat.le_of_succ_le_succ hL.1
        · exact fun x hx => hL.2 x (List.mem_cons_of_mem a hx)
    exact ((Set.finite_singleton []).union
      ((hP.prod (finite_lists_bounded_length hP k)).image _)).subset hsub

private theorem stageTuples_finite (k : ℕ) (blocks : List FinNonemptyNat) :
    (stageTuples k blocks).Finite := by
  let P : Set (Finset ℕ) := ((Finset.range blocks.length).powerset : Finset (Finset ℕ))
  have hP : P.Finite := Finset.finite_toSet _
  have hL_fin := finite_lists_bounded_length hP k
  let Q : Set (List (Finset ℕ)) :=
    (fun F => F.map (blockUnionOfPrefix blocks)) ''
      {L : List (Finset ℕ) | L.length ≤ k ∧ ∀ S ∈ L, S ∈ P}
  have hQ : Q.Finite := hL_fin.image _
  have hinj : Function.Injective (List.map (Subtype.val : FinNonemptyNat → Finset ℕ)) :=
    List.map_injective_iff.2 Subtype.val_injective
  refine (hQ.preimage hinj.injOn).subset ?_
  rintro u ⟨F, hlen, hF, _, hu⟩
  refine ⟨F, ⟨hlen, fun S hS => ?_⟩, hu.symm⟩
  simp only [P, Finset.mem_coe, Finset.mem_powerset]
  intro i hiS
  exact Finset.mem_range.2 ((hF S hS).2 i hiS)

private theorem stageTuples_nil (k : ℕ) (blocks : List FinNonemptyNat) :
    [] ∈ stageTuples k blocks :=
  ⟨[], Nat.zero_le k, fun _ h => absurd h (List.not_mem_nil), List.Pairwise.nil, rfl⟩

private theorem stageTuples_nil_blocks (k : ℕ) {u : List FinNonemptyNat}
    (hu : u ∈ stageTuples k []) : u = [] := by
  rcases hu with ⟨F, _, hF, _, hmap⟩
  cases F with
  | nil =>
    cases u with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons S F' =>
    obtain ⟨i, hiS⟩ := (hF S (List.mem_cons_self ..)).1
    have hlt := (hF S (List.mem_cons_self ..)).2 i hiS
    simp at hlt

private theorem stageTuples_append_cases {k : ℕ} {blocks : List FinNonemptyNat}
    {x : FinNonemptyNat} {u : List FinNonemptyNat}
    (hu : u ∈ stageTuples k (blocks ++ [x])) :
    u ∈ stageTuples k blocks ∨
    (∃ v ∈ stageTuples k blocks, v.length < k ∧ u = v ++ [x]) ∨
    (∃ v s, v ++ [s] ∈ stageTuples k blocks ∧ u = v ++ [finUnion s x]) := by
  rcases hu with ⟨F, hlen, hF, hpair, hmap⟩
  rcases List.eq_nil_or_concat F with rfl | ⟨F', S, rfl⟩
  · have hu_nil : u = [] := by
      cases u with
      | nil => rfl
      | cons _ _ => simp at hmap
    subst hu_nil
    exact Or.inl (stageTuples_nil k blocks)
  · rw [List.concat_eq_append] at hlen hF hpair hmap
    rcases List.eq_nil_or_concat u with rfl | ⟨v, s', rfl⟩
    · have := congrArg List.length hmap
      simp at this
    rw [List.concat_eq_append] at hmap ⊢
    have hmap_split :
        v.map Subtype.val = F'.map (blockUnionOfPrefix (blocks ++ [x])) ∧
        s'.1 = blockUnionOfPrefix (blocks ++ [x]) S := by
      simp only [List.map_append, List.map_singleton] at hmap
      have hlen_eq :
          (v.map Subtype.val).length = (F'.map (blockUnionOfPrefix (blocks ++ [x]))).length := by
        have := congrArg List.length hmap
        simp at this
        simpa using this
      have := List.append_inj hmap hlen_eq
      exact ⟨this.1, List.singleton_injective this.2⟩
    have hF'_mem : ∀ T ∈ F', T.Nonempty ∧ ∀ i ∈ T, i < blocks.length := by
      intro T hT
      have hT_in : T ∈ F' ++ [S] := List.mem_append_left _ hT
      refine ⟨(hF T hT_in).1, fun i hiT => ?_⟩
      have hpair' := List.pairwise_append.1 hpair
      have hTS : BlockLt T S := hpair'.2.2 T hT S (List.mem_singleton_self S)
      obtain ⟨j, hjS⟩ := (hF S (List.mem_append_right _ (List.mem_singleton_self S))).1
      have hij : i < j := hTS i hiT j hjS
      have hjlt : j < (blocks ++ [x]).length :=
        (hF S (List.mem_append_right _ (List.mem_singleton_self S))).2 j hjS
      simp at hjlt
      omega
    have hF'_pair : F'.Pairwise BlockLt := (List.pairwise_append.1 hpair).1
    have hv_map : v.map Subtype.val = F'.map (blockUnionOfPrefix blocks) := by
      rw [hmap_split.1]
      refine List.map_congr_left fun T hT => ?_
      exact blockUnionOfPrefix_append_of_lt (hF'_mem T hT).2
    have hS_all := hF S (List.mem_append_right _ (List.mem_singleton_self S))
    have hpair_F'S : ∀ T ∈ F', BlockLt T S := fun T hT =>
      (List.pairwise_append.1 hpair).2.2 T hT S (List.mem_singleton_self S)
    by_cases hmem : blocks.length ∈ S
    · by_cases hsingle : S = {blocks.length}
      · right; left
        have hv_in : v ∈ stageTuples k blocks :=
          ⟨F', by simp at hlen; omega, hF'_mem, hF'_pair, hv_map⟩
        have hv_len : v.length < k := by
          have := congrArg List.length hv_map
          simp at this hlen
          omega
        have hs'_eq : s' = x := by
          apply Subtype.ext
          rw [hmap_split.2, hsingle, blockUnionOfPrefix_append_singleton]
        exact ⟨v, hv_in, hv_len, by simp [hs'_eq]⟩
      · right; right
        let S' := S.erase blocks.length
        have hS'_ne : S'.Nonempty := by
          rcases S'.eq_empty_or_nonempty with hemp | hne
          · exfalso
            apply hsingle
            ext i
            simp only [Finset.mem_singleton]
            constructor
            · intro hi
              by_contra hine
              have : i ∈ S' := Finset.mem_erase.2 ⟨hine, hi⟩
              simp [hemp] at this
            · rintro rfl; exact hmem
          · exact hne
        have hS'_lt : ∀ i ∈ S', i < blocks.length := by
          intro i hi
          have hiS := Finset.mem_of_mem_erase hi
          have hine := (Finset.mem_erase.1 hi).1
          have hilt := hS_all.2 i hiS
          simp at hilt
          omega
        let s : FinNonemptyNat := ⟨blockUnionOfPrefix blocks S',
          blockUnionOfPrefix_nonempty hS'_ne hS'_lt⟩
        have hvs_in : v ++ [s] ∈ stageTuples k blocks := by
          refine ⟨F' ++ [S'], by simp at hlen ⊢; omega, ?_, ?_, ?_⟩
          · intro T hT
            rcases List.mem_append.1 hT with hT' | hT'
            · exact hF'_mem T hT'
            · rw [List.mem_singleton.1 hT']
              exact ⟨hS'_ne, hS'_lt⟩
          · rw [List.pairwise_append]
            refine ⟨hF'_pair, List.pairwise_singleton _ _, fun T hT U hU => ?_⟩
            rw [List.mem_singleton.1 hU]
            exact (hpair_F'S T hT).subset_right (Finset.erase_subset _ _)
          · simp only [List.map_append, List.map_singleton, hv_map, s]
        have hs'_eq : s' = finUnion s x := by
          apply Subtype.ext
          rw [hmap_split.2, blockUnionOfPrefix_append_insert hmem hS_all.2]
          rfl
        exact ⟨v, s, hvs_in, by simp [hs'_eq]⟩
    · left
      have hS_lt : ∀ i ∈ S, i < blocks.length := by
        intro i hi
        have hilt := hS_all.2 i hi
        simp at hilt
        have hine : i ≠ blocks.length := fun heq => hmem (heq ▸ hi)
        omega
      refine ⟨F' ++ [S], by simp at hlen ⊢; omega, ?_, hpair, ?_⟩
      · intro T hT
        rcases List.mem_append.1 hT with hT' | hT'
        · exact hF'_mem T hT'
        · rw [List.mem_singleton.1 hT']
          exact ⟨hS_all.1, hS_lt⟩
      · simp only [List.map_append, List.map_singleton]
        rw [hv_map, hmap_split.2, blockUnionOfPrefix_append_of_lt hS_lt]

private structure GoodPrefix (U : Ultrafilter FinNonemptyNat) (k : ℕ)
    (A : Set (List FinNonemptyNat)) where
  blocks : List FinNonemptyNat
  ordered : blocks.Pairwise fun x y => BlockLt x.1 y.1
  good_shift : ∀ u ∈ stageTuples k blocks, shiftSet A u ∈ listTensorPow U (k - u.length)
  good_star : ∀ v s, v ++ [s] ∈ stageTuples k blocks → s ∈ finStar U (headSet U k A v)

private def emptyGoodPrefix {U : Ultrafilter FinNonemptyNat} {k : ℕ}
    {A : Set (List FinNonemptyNat)} (hA : A ∈ listTensorPow U k) : GoodPrefix U k A where
  blocks := []
  ordered := List.Pairwise.nil
  good_shift := fun u hu => by
    rw [stageTuples_nil_blocks k hu]
    simpa [shiftSet] using hA
  good_star := fun v s h => by
    have := stageTuples_nil_blocks k h
    simp at this

private theorem exists_goodExtension {U : Ultrafilter FinNonemptyNat}
    (hU_cof : IsCofinalFinUltrafilter U) (hU_idem : finUnionConv U U = U)
    {k : ℕ} {A : Set (List FinNonemptyNat)} (P : GoodPrefix U k A) :
    ∃ x : FinNonemptyNat,
      (∀ y ∈ P.blocks, BlockLt y.1 x.1) ∧
      (∀ u ∈ stageTuples k P.blocks, u.length < k → x ∈ finStar U (headSet U k A u)) ∧
      (∀ v s, v ++ [s] ∈ stageTuples k P.blocks → finUnion s x ∈ finStar U (headSet U k A v)) := by
  have h1 : (⋂ y ∈ ({y | y ∈ P.blocks} : Set FinNonemptyNat),
      {x : FinNonemptyNat | BlockLt y.1 x.1}) ∈ U := by
    refine (Filter.biInter_mem (List.finite_toSet P.blocks)).2 fun y _ => ?_
    exact hU_cof.blockLt_mem y.1
  have h2 : (⋂ u ∈ {u ∈ stageTuples k P.blocks | u.length < k},
      finStar U (headSet U k A u)) ∈ U := by
    have hfin : ({u ∈ stageTuples k P.blocks | u.length < k}).Finite :=
      (stageTuples_finite k P.blocks).subset fun _ h => h.1
    refine (Filter.biInter_mem hfin).2 fun u ⟨hu, hlen⟩ => ?_
    exact finStar_mem hU_idem (headSet_mem_of_shiftSet_mem hlen (P.good_shift u hu))
  have h3 : (⋂ u ∈ stageTuples k P.blocks,
      {x : FinNonemptyNat |
        ∀ v s, u = v ++ [s] → finUnion s x ∈ finStar U (headSet U k A v)}) ∈ U := by
    refine (Filter.biInter_mem (stageTuples_finite k P.blocks)).2 fun u hu => ?_
    rcases List.eq_nil_or_concat u with rfl | ⟨v₀, s₀, rfl⟩
    · have hEq :
          {x : FinNonemptyNat |
            ∀ v s, ([] : List FinNonemptyNat) = v ++ [s] →
              finUnion s x ∈ finStar U (headSet U k A v)} = Set.univ := by
        ext x; simp
      rw [hEq]
      exact U.univ_mem
    · simp only [List.concat_eq_append] at hu ⊢
      have hs₀ : s₀ ∈ finStar U (headSet U k A v₀) := P.good_star v₀ s₀ hu
      refine U.mem_of_superset (finStar_shift_mem hU_idem hs₀) ?_
      intro x hx v s heq
      have hlen_eq : v₀.length = v.length := by
        have := congrArg List.length heq
        simp at this
        omega
      obtain ⟨rfl, hs_eq⟩ := List.append_inj heq hlen_eq
      rw [← List.singleton_injective hs_eq]
      exact hx
  have hAll : (⋂ y ∈ ({y | y ∈ P.blocks} : Set FinNonemptyNat),
        {x : FinNonemptyNat | BlockLt y.1 x.1}) ∩
      ((⋂ u ∈ {u ∈ stageTuples k P.blocks | u.length < k},
        finStar U (headSet U k A u)) ∩
      (⋂ u ∈ stageTuples k P.blocks,
        {x : FinNonemptyNat |
          ∀ v s, u = v ++ [s] → finUnion s x ∈ finStar U (headSet U k A v)})) ∈ U :=
    Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨x, hx1, hx2, hx3⟩ := U.nonempty_of_mem hAll
  refine ⟨x, ?_, ?_, ?_⟩
  · intro y hy
    exact mem_iInter₂.1 hx1 y hy
  · intro u hu hlen
    exact mem_iInter₂.1 hx2 u ⟨hu, hlen⟩
  · intro v s hvs
    exact (mem_iInter₂.1 hx3 (v ++ [s]) hvs) v s rfl

private def extendGoodPrefix {U : Ultrafilter FinNonemptyNat}
    (hU_cof : IsCofinalFinUltrafilter U) (hU_idem : finUnionConv U U = U)
    {k : ℕ} {A : Set (List FinNonemptyNat)} (P : GoodPrefix U k A) : GoodPrefix U k A :=
  let x := Classical.choose (exists_goodExtension hU_cof hU_idem P)
  let hx := Classical.choose_spec (exists_goodExtension hU_cof hU_idem P)
  { blocks := P.blocks ++ [x]
    ordered := by
      rw [List.pairwise_append]
      exact ⟨P.ordered, List.pairwise_singleton _ _, fun y hy z hz => by
        rw [List.mem_singleton.1 hz]; exact hx.1 y hy⟩
    good_shift := fun u hu => by
      rcases stageTuples_append_cases hu with hu' | ⟨v, hv, hlen, rfl⟩ | ⟨v, s, hvs, rfl⟩
      · exact P.good_shift u hu'
      · have hmem : x ∈ headSet U k A v := (hx.2.1 v hv hlen).1
        simpa [headSet, List.length_append, Nat.sub_sub] using hmem
      · have hmem : finUnion s x ∈ headSet U k A v := (hx.2.2 v s hvs).1
        simpa [headSet, List.length_append, Nat.sub_sub] using hmem
    good_star := fun v s hvs => by
      rcases stageTuples_append_cases hvs with hvs' | ⟨v', hv', hlen, heq⟩ | ⟨v', s', hv's', heq⟩
      · exact P.good_star v s hvs'
      · have hlen_eq : v.length = v'.length := by
          have := congrArg List.length heq; simp at this; omega
        obtain ⟨rfl, hs_eq⟩ := List.append_inj heq hlen_eq
        rw [List.singleton_injective hs_eq]
        exact hx.2.1 v hv' hlen
      · have hlen_eq : v.length = v'.length := by
          have := congrArg List.length heq; simp at this; omega
        obtain ⟨rfl, hs_eq⟩ := List.append_inj heq hlen_eq
        rw [List.singleton_injective hs_eq]
        exact hx.2.2 v s' hv's' }

private theorem exists_blockSequence_of_mem_listTensorPow {U : Ultrafilter FinNonemptyNat}
    (hU_cof : IsCofinalFinUltrafilter U) (hU_idem : finUnionConv U U = U)
    {k : ℕ} {A : Set (List FinNonemptyNat)} (hA : A ∈ listTensorPow U k) :
    ∃ b : ℕ → Finset ℕ, IsBlockSequence b ∧
      ∀ (t : Fin k → Finset ℕ) (ht : t ∈ blockSubsequenceFINk k (finiteUnions b)),
        List.ofFn (fun i : Fin k => (⟨t i, (ht.1 i).2⟩ : FinNonemptyNat)) ∈ A := by
  let seq : ℕ → GoodPrefix U k A :=
    Nat.rec (emptyGoodPrefix hA) (fun _ P => extendGoodPrefix hU_cof hU_idem P)
  have hlen : ∀ n, (seq n).blocks.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change ((extendGoodPrefix hU_cof hU_idem (seq m)).blocks).length = m + 1
      simp [extendGoodPrefix, ih]
  have hprefix : ∀ m n (hmn : m ≤ n) (i : ℕ) (him : i < (seq m).blocks.length),
      (seq n).blocks[i]'(lt_of_lt_of_le him (by rw [hlen m, hlen n]; exact hmn)) =
        (seq m).blocks[i]'him := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      intro i him
      rfl
    | succ r ih =>
      rcases Nat.le_succ_iff.1 hmn with hmr | rfl
      · intro i him
        have hir : i < (seq r).blocks.length :=
          lt_of_lt_of_le him (by rw [hlen m, hlen r]; exact hmr)
        have hstep :
            (seq (r + 1)).blocks[i]'(lt_of_lt_of_le him (by rw [hlen m, hlen (r + 1)]; omega)) =
            (seq r).blocks[i]'hir := by
          change ((seq r).blocks ++ [_])[i]'_ = (seq r).blocks[i]'hir
          exact List.getElem_append_left hir
        rw [hstep, ih hmr i him]
      · intro i him; rfl
  let bFn : ℕ → FinNonemptyNat :=
    fun n => (seq (n + 1)).blocks[n]'(by have := hlen (n + 1); omega)
  let b : ℕ → Finset ℕ := fun n => (bFn n).1
  have hb_get : ∀ (N i : ℕ) (hi : i < (seq N).blocks.length), (seq N).blocks[i]'hi = bFn i := by
    intro N i hi
    have hN : (seq N).blocks.length = N := hlen N
    have hiN : i + 1 ≤ N := by omega
    exact hprefix (i + 1) N hiN i (by have := hlen (i + 1); omega)
  have hb_seq : IsBlockSequence b := by
    refine ⟨fun n => (bFn n).2, fun m n hmn => ?_⟩
    have hpair := (seq (n + 1)).ordered
    have hln : (seq (n + 1)).blocks.length = n + 1 := hlen (n + 1)
    have hm_lt : m < (seq (n + 1)).blocks.length := by omega
    have hn_lt : n < (seq (n + 1)).blocks.length := by omega
    have hlt := List.pairwise_iff_getElem.1 hpair m n hm_lt hn_lt hmn
    rw [hb_get (n + 1) m hm_lt, hb_get (n + 1) n hn_lt] at hlt
    exact hlt
  refine ⟨b, hb_seq, fun t ht => ?_⟩
  have ht' := mem_blockSubsequenceFINk_iff.1 ht
  have hF_exists : ∀ i : Fin k, ∃ F : Finset ℕ, F.Nonempty ∧ F.biUnion b = t i :=
    fun i => (ht'.1 i).1
  choose F hF_ne hF_eq using hF_exists
  have hF_lt : ∀ i j : Fin k, i < j → BlockLt (F i) (F j) := by
    intro i j hij p hp q hq
    obtain ⟨x, hx⟩ := hb_seq.1 p
    obtain ⟨y, hy⟩ := hb_seq.1 q
    have hx_ti : x ∈ t i := by
      rw [← hF_eq i]; exact Finset.mem_biUnion.2 ⟨p, hp, hx⟩
    have hy_tj : y ∈ t j := by
      rw [← hF_eq j]; exact Finset.mem_biUnion.2 ⟨q, hq, hy⟩
    have hxy : x < y := ht'.2 i j hij x hx_ti y hy_tj
    by_contra hge
    rcases eq_or_lt_of_le (Nat.not_lt.1 hge) with heq | hqp
    · subst heq
      have hx_tj : x ∈ t j := by
        rw [← hF_eq j]; exact Finset.mem_biUnion.2 ⟨q, hq, hx⟩
      exact lt_irrefl x (ht'.2 i j hij x hx_ti x hx_tj)
    · have hyx : y < x := hb_seq.2 q p hqp y hy x hx
      omega
  let N : ℕ := (Finset.univ.biUnion F).sup id + 1
  have hF_bound : ∀ i : Fin k, ∀ p ∈ F i, p < N := by
    intro i p hp
    have hle : p ≤ (Finset.univ.biUnion F).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hp⟩)
    omega
  let u : List FinNonemptyNat := List.ofFn fun i : Fin k => ⟨t i, (ht'.1 i).2⟩
  have hu_in : u ∈ stageTuples k (seq N).blocks := by
    refine ⟨List.ofFn F, by simp, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_ofFn.1 hS with ⟨i, rfl⟩
      refine ⟨hF_ne i, fun p hp => ?_⟩
      rw [hlen N]
      exact hF_bound i p hp
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hF_lt ⟨i, hi⟩ ⟨j, hj⟩ hij
    · simp only [u, List.map_ofFn]
      congr 1
      funext i
      change t i = blockUnionOfPrefix (seq N).blocks (F i)
      rw [← hF_eq i]
      refine (Finset.biUnion_congr rfl fun p hp => ?_).symm
      have hp_lt : p < (seq N).blocks.length := by rw [hlen N]; exact hF_bound i p hp
      simp [hp_lt, hb_get N p hp_lt, b]
  have hshift := (seq N).good_shift u hu_in
  have hu_len : u.length = k := List.length_ofFn
  rw [hu_len, Nat.sub_self, mem_listTensorPow_zero_iff] at hshift
  simpa [shiftSet] using hshift

/-- **Milliken–Taylor Theorem (finite-unions form)**: for every `k : ℕ`, every finite palette `α`,
and every coloring `c : (Fin k → Finset ℕ) → α`, there exist a color `col : α` and an infinite
block sequence `b : ℕ → Finset ℕ` such that every unmeshed `k`-tuple of finite unions from `b` has
color `col`. -/
theorem millikenTaylor_finiteUnions_monochromatic (k : ℕ) {α : Type*} [Finite α]
    (c : (Fin k → Finset ℕ) → α) :
    ∃ (col : α) (b : ℕ → Finset ℕ),
      IsBlockSequence b ∧ ∀ t ∈ blockSubsequenceFINk k (finiteUnions b), c t = col := by
  obtain ⟨U, hU_cof, hU_idem⟩ := exists_cofinal_idempotent_finUnionConv
  have hcov :
      (⋃ col ∈ (Set.univ : Set α),
        {t : Fin k → FinNonemptyNat | c (fun i => (t i).1) = col}) ∈ finTensorPow U k := by
    have hEq :
        (⋃ col ∈ (Set.univ : Set α),
          {t : Fin k → FinNonemptyNat | c (fun i => (t i).1) = col}) = Set.univ := by
      ext t
      simp
    rw [hEq]
    exact (finTensorPow U k).univ_mem
  obtain ⟨col, _, hM⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 hcov
  let A : Set (List FinNonemptyNat) :=
    List.ofFn '' {t : Fin k → FinNonemptyNat | c (fun i => (t i).1) = col}
  have hA : A ∈ listTensorPow U k := by
    rw [← map_ofFn_finTensorPow U k, Ultrafilter.mem_map]
    refine (finTensorPow U k).mem_of_superset hM ?_
    intro t ht
    exact ⟨t, ht, rfl⟩
  obtain ⟨b, hb_seq, hb_mono⟩ :=
    exists_blockSequence_of_mem_listTensorPow hU_cof hU_idem hA
  refine ⟨col, b, hb_seq, fun t ht => ?_⟩
  obtain ⟨t', ht'_col, hofFn⟩ := hb_mono t ht
  have ht_eq : t' = fun i : Fin k => ⟨t i, (ht.1 i).2⟩ := List.ofFn_injective hofFn
  rw [ht_eq] at ht'_col
  exact ht'_col

private theorem sum_pow_two_range (n : ℕ) :
    (∑ m ∈ Finset.range n, 2 ^ m) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem sum_pow_two_lt_of_blockLt {s t : Finset ℕ} (ht : t.Nonempty) (h : BlockLt s t) :
    ∑ m ∈ s, 2 ^ m < ∑ m ∈ t, 2 ^ m := by
  let r := t.min' ht
  have hs_sub : s ⊆ Finset.range r := by
    intro m hm
    exact Finset.mem_range.2 (h m hm r (Finset.min'_mem t ht))
  have h1 : ∑ m ∈ s, 2 ^ m ≤ ∑ m ∈ Finset.range r, 2 ^ m :=
    Finset.sum_le_sum_of_subset hs_sub
  have h2 : ∑ m ∈ Finset.range r, 2 ^ m < 2 ^ r := by
    have := sum_pow_two_range r
    omega
  have h3 : 2 ^ r ≤ ∑ m ∈ t, 2 ^ m :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.min'_mem t ht)
  omega

/-- **Milliken–Taylor Theorem (finite-sum tuple form)**: for every `k : ℕ`, every finite palette
`α`, and every coloring `c : (Fin k → ℕ) → α`, there exist a color `col : α` and a strictly
increasing positive sequence `x : ℕ → ℕ` such that every unmeshed `k`-tuple of nonempty finite
sums from `x` has color `col`. -/
theorem millikenTaylor_finiteSumTuple_monochromatic (k : ℕ) {α : Type*} [Finite α]
    (c : (Fin k → ℕ) → α) :
    ∃ (col : α) (x : ℕ → ℕ),
      StrictMono x ∧ (∀ n, 0 < x n) ∧
      ∀ F : Fin k → Finset ℕ,
        (∀ i, (F i).Nonempty) →
        (∀ i j : Fin k, i < j → BlockLt (F i) (F j)) →
        c (fun i => ∑ n ∈ F i, x n) = col := by
  let c' : (Fin k → Finset ℕ) → α := fun t => c (fun i => ∑ m ∈ t i, 2 ^ m)
  obtain ⟨col, b, hb_seq, hb_mono⟩ := millikenTaylor_finiteUnions_monochromatic k c'
  let x : ℕ → ℕ := fun n => ∑ m ∈ b n, 2 ^ m
  have hx_strict : StrictMono x := fun p q hpq =>
    sum_pow_two_lt_of_blockLt (hb_seq.1 q) (hb_seq.2 p q hpq)
  have hx_pos : ∀ n, 0 < x n := by
    intro n
    obtain ⟨m, hm⟩ := hb_seq.1 n
    have hle : 2 ^ m ≤ ∑ r ∈ b n, 2 ^ r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    exact lt_of_lt_of_le (Nat.two_pow_pos m) hle
  refine ⟨col, x, hx_strict, hx_pos, fun F hF_ne hF_lt => ?_⟩
  have ht_mem : (fun i => (F i).biUnion b) ∈ blockSubsequenceFINk k (finiteUnions b) :=
    biUnion_mem_blockSubsequenceFINk hb_seq hF_ne hF_lt
  have hcol := hb_mono (fun i => (F i).biUnion b) ht_mem
  have hsum : ∀ i : Fin k, ∑ m ∈ (F i).biUnion b, 2 ^ m = ∑ n ∈ F i, x n := by
    intro i
    exact Finset.sum_biUnion fun p _ q _ hpq => hb_seq.pairwise_disjoint hpq
  simpa [c', hsum] using hcol

/-- **Infinite Ramsey's Theorem** deduced from the Milliken–Taylor theorem: for every `k : ℕ`,
every finite palette `α`, and every coloring `c : (Fin k → ℕ) → α`, there exist a color `col : α`
and a strictly increasing sequence `a : ℕ → ℕ` such that every strictly increasing `k`-tuple with
values in `Set.range a` receives color `col`. -/
theorem infiniteRamsey_of_millikenTaylor (k : ℕ) {α : Type*} [Finite α]
    (c : (Fin k → ℕ) → α) :
    ∃ (col : α) (a : ℕ → ℕ),
      StrictMono a ∧
      ∀ t : Fin k → ℕ, StrictMono t → (∀ i, t i ∈ Set.range a) → c t = col := by
  obtain ⟨col, a, ha_strict, _, ha_mono⟩ := millikenTaylor_finiteSumTuple_monochromatic k c
  refine ⟨col, a, ha_strict, fun t ht_strict ht_range => ?_⟩
  choose g hg using ht_range
  have hg_strict : StrictMono g := by
    intro i j hij
    exact ha_strict.lt_iff_lt.1 (by rw [hg i, hg j]; exact ht_strict hij)
  have hF_ne : ∀ i : Fin k, ({g i} : Finset ℕ).Nonempty :=
    fun i => Finset.singleton_nonempty (g i)
  have hF_lt : ∀ i j : Fin k, i < j → BlockLt ({g i} : Finset ℕ) {g j} :=
    fun i j hij => blockLt_singleton_iff.2 (hg_strict hij)
  have hcol := ha_mono (fun i => {g i}) hF_ne hF_lt
  have hfun : (fun i => ∑ n ∈ ({g i} : Finset ℕ), a n) = t := by
    funext i
    simp [hg i]
  rwa [hfun] at hcol

/-- **Hindman's Finite-Unions Theorem** (`k = 1` specialization of Milliken–Taylor): for every
finite coloring of `Finset ℕ`, there exists an infinite block sequence whose finite unions are
monochromatic. -/
theorem hindman_finiteUnions_of_millikenTaylor {α : Type*} [Finite α] (c : Finset ℕ → α) :
    ∃ (col : α) (b : ℕ → Finset ℕ),
      IsBlockSequence b ∧ ∀ s ∈ finiteUnions b, c s = col := by
  obtain ⟨col, b, hb_seq, hb_mono⟩ :=
    millikenTaylor_finiteUnions_monochromatic 1 (fun t => c (t 0))
  refine ⟨col, b, hb_seq, fun s hs => ?_⟩
  have ht_mem : (fun _ : Fin 1 => s) ∈ blockSubsequenceFINk 1 (finiteUnions b) := by
    refine ⟨fun _ => ⟨hs, finiteUnions_nonempty_of_isBlockSequence hb_seq hs⟩, ?_⟩
    intro i j hij
    omega
  exact hb_mono (fun _ => s) ht_mem

/-- **Hindman's Finite-Sums Theorem** (`k = 1` specialization of Milliken–Taylor): for every finite
coloring of `ℕ`, there exists a strictly increasing positive sequence whose nonempty finite sums
are monochromatic. -/
theorem hindman_finiteSums_of_millikenTaylor {α : Type*} [Finite α] (c : ℕ → α) :
    ∃ (col : α) (x : ℕ → ℕ),
      StrictMono x ∧ (∀ n, 0 < x n) ∧
      ∀ F : Finset ℕ, F.Nonempty → c (∑ n ∈ F, x n) = col := by
  obtain ⟨col, x, hx_strict, hx_pos, hx_mono⟩ :=
    millikenTaylor_finiteSumTuple_monochromatic 1 (fun t => c (t 0))
  refine ⟨col, x, hx_strict, hx_pos, fun F hF => ?_⟩
  exact hx_mono (fun _ => F) (fun _ => hF) (fun i j hij => by omega)

/-! ### Section 4: Folkman–Rado–Sanders Finite-Sum Ramsey Theorem and Compactness Bound -/

/-- **Folkman–Rado–Sanders Finite-Sum Ramsey Theorem**: for every `m : ℕ`, every finite palette
`α`, and every coloring `c : ℕ → α`, there exist a color `col : α` and a strictly increasing
positive `m`-tuple `x : Fin m → ℕ` such that all nonempty subset sums `∑ i ∈ s, x i` receive color
`col`. -/
theorem folkmanRadoSanders_finiteSum_ramsey (m : ℕ) {α : Type*} [Finite α] (c : ℕ → α) :
    ∃ (col : α) (x : Fin m → ℕ),
      StrictMono x ∧ (∀ i, 0 < x i) ∧
      ∀ s : Finset (Fin m), s.Nonempty → c (∑ i ∈ s, x i) = col := by
  obtain ⟨col, y, hy_strict, hy_pos, hy_mono⟩ := hindman_finiteSums_of_millikenTaylor c
  refine ⟨col, fun i => y i.1, fun i j hij => hy_strict hij, fun i => hy_pos i.1, fun s hs => ?_⟩
  have hsum : ∑ i ∈ s, y i.1 = ∑ n ∈ s.image Fin.val, y n := by
    rw [Finset.sum_image fun a _ b _ hab => Fin.ext hab]
  rw [hsum]
  exact hy_mono (s.image Fin.val) (hs.image Fin.val)

/-- **Folkman–Rado–Sanders Theorem (finite-bound version via Tychonoff compactness)**: for every
`m : ℕ` and positive number of colors `r : ℕ`, there exists a uniform threshold `N : ℕ` such that
every `r`-coloring `c : ℕ → Fin r` admits a monochromatic finite-sum `m`-tuple `x : Fin m → ℕ`
with `∑ i, x i < N`. -/
theorem folkmanRadoSanders_finiteBound (m r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ c : ℕ → Fin r,
      ∃ (col : Fin r) (x : Fin m → ℕ),
        StrictMono x ∧ (∀ i, 0 < x i) ∧ (∑ i, x i < N) ∧
        ∀ s : Finset (Fin m), s.Nonempty → c (∑ i ∈ s, x i) = col := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let _ : TopologicalSpace (Fin r) := ⊥
  have _ : DiscreteTopology (Fin r) := ⟨rfl⟩
  let U : ℕ → Set (ℕ → Fin r) := fun N =>
    {c | ∃ (col : Fin r) (x : Fin m → ℕ),
      StrictMono x ∧ (∀ i, 0 < x i) ∧ (∑ i, x i < N) ∧
      ∀ s : Finset (Fin m), s.Nonempty → c (∑ i ∈ s, x i) = col}
  have hU_open : ∀ N : ℕ, IsOpen (U N) := by
    intro N
    have hU_eq :
        U N =
          ⋃ (col : Fin r),
            ⋃ (x : Fin m → ℕ),
              ⋃ (_ : StrictMono x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i < N),
                ⋂ s ∈ (Finset.univ.filter (fun s : Finset (Fin m) => s.Nonempty)),
                  {c : ℕ → Fin r | c (∑ i ∈ s, x i) = col} := by
      ext c
      simp only [U, mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨col, x, h1, h2, h3, h4⟩
        exact ⟨col, x, ⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨col, x, ⟨h1, h2, h3⟩, h4⟩
        exact ⟨col, x, h1, h2, h3, h4⟩
    rw [hU_eq]
    refine isOpen_iUnion fun col => isOpen_iUnion fun x => isOpen_iUnion fun _ => ?_
    refine isOpen_biInter_finset fun s _ => ?_
    have hcont : Continuous fun c : ℕ → Fin r => c (∑ i ∈ s, x i) :=
      continuous_apply (∑ i ∈ s, x i)
    exact (isOpen_discrete ({col} : Set (Fin r))).preimage hcont
  have hcover : (Set.univ : Set (ℕ → Fin r)) ⊆ ⋃ N : ℕ, U N := by
    intro c _
    obtain ⟨col, x, h1, h2, h3⟩ := folkmanRadoSanders_finiteSum_ramsey m c
    exact mem_iUnion.2 ⟨(∑ i, x i) + 1, col, x, h1, h2, Nat.lt_succ_self _, h3⟩
  have hcomp : IsCompact (Set.univ : Set (ℕ → Fin r)) := by
    have huniv : (Set.univ : Set (ℕ → Fin r)) = Set.pi Set.univ fun _ : ℕ => Set.univ := by
      ext; simp
    rw [huniv]
    exact isCompact_univ_pi fun _ => Set.finite_univ.isCompact
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hU_open hcover
  refine ⟨t.sup id, fun c => ?_⟩
  obtain ⟨N, hNt, col, x, h1, h2, h3, h4⟩ := mem_iUnion₂.1 (ht (mem_univ c))
  have hNle : N ≤ t.sup id := Finset.le_sup (f := id) hNt
  exact ⟨col, x, h1, h2, lt_of_lt_of_le h3 hNle, h4⟩

end PaperLib.SetTheory.Ramsey

end

end
